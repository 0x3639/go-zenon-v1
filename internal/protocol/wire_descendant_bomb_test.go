package protocol_test

import (
	"bytes"
	"errors"
	"runtime"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/codec/rlp"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
)

// descendantBombBlock returns the RLP of an otherwise valid AccountBlock whose
// DescendantBlocks list holds n empty lists (0xc0), each a malformed block.
func descendantBombBlock(t *testing.T, n int) []byte {
	t.Helper()
	enc, err := (&nom.AccountBlock{Version: 1, ChainIdentifier: 3}).EncodeRLP()
	if err != nil {
		t.Fatalf("EncodeRLP: %v", err)
	}
	inner, _, err := rlp.SplitList(enc)
	if err != nil {
		t.Fatalf("SplitList: %v", err)
	}
	rem := inner
	for i := 0; i < 12; i++ {
		if _, _, rem, err = rlp.Split(rem); err != nil {
			t.Fatalf("Split field %d: %v", i, err)
		}
	}
	head := inner[:len(inner)-len(rem)]
	_, _, tail, err := rlp.Split(rem)
	if err != nil {
		t.Fatalf("Split descendant list: %v", err)
	}
	body := append([]byte(nil), head...)
	body = rlp.AppendList(body, bytes.Repeat([]byte{0xc0}, n))
	body = append(body, tail...)
	return rlp.AppendList(nil, body)
}

// TestWireRejectsDescendantBombWithBoundedAllocation covers #32 / LUP-166 at
// the peer entry points that decode AccountBlocks: TxMsg (gossip), and
// NewBlockMsg / BlocksMsg (DetailedMomentum). A message just under the 10 MiB
// cap made of empty child lists made the pre-#32 decoder allocate about
// 3.6 GiB before rejecting it. Not parallel: it measures heap allocation.
func TestWireRejectsDescendantBombWithBoundedAllocation(t *testing.T) {
	momEnc, err := (&nom.Momentum{Version: 1, ChainIdentifier: 3, Height: 2}).EncodeRLP()
	if err != nil {
		t.Fatalf("Momentum.EncodeRLP: %v", err)
	}
	// Leave room for the momentum and the three enclosing list headers.
	n := protocol.MaxMessageSize - len(momEnc) - 1024
	bomb := descendantBombBlock(t, n)
	detailed := rlp.AppendList(nil, append(append([]byte(nil), momEnc...), rlp.AppendList(nil, bomb)...))

	cases := []struct {
		name    string
		payload []byte
		decode  func([]byte) error
	}{
		{"TxMsg", rlp.AppendList(nil, bomb), func(b []byte) error {
			_, err := protocol.DecodeTxMsg(b)
			return err
		}},
		{"NewBlockMsg", detailed, func(b []byte) error {
			_, err := protocol.DecodeNewBlockMsg(b)
			return err
		}},
		{"BlocksMsg", rlp.AppendList(nil, detailed), func(b []byte) error {
			_, err := protocol.DecodeBlocksMsg(b)
			return err
		}},
	}
	for _, tc := range cases {
		if len(tc.payload) > protocol.MaxMessageSize {
			t.Fatalf("%s: payload %d bytes exceeds MaxMessageSize", tc.name, len(tc.payload))
		}
		runtime.GC()
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		err := tc.decode(tc.payload)
		runtime.ReadMemStats(&after)

		if !errors.Is(err, protocol.ErrInvalidWirePayload) {
			t.Fatalf("%s: err = %v, want ErrInvalidWirePayload", tc.name, err)
		}
		const limit = 1 << 20
		if alloc := after.TotalAlloc - before.TotalAlloc; alloc > limit {
			t.Fatalf("%s: decoding %d-byte payload allocated %d bytes, want <= %d", tc.name, len(tc.payload), alloc, limit)
		}
	}
}
