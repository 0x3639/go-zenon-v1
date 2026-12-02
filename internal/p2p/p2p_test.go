package p2p

import (
	"bytes"
	"encoding/hex"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestDefaultSeedersAll12ValidOnCurve(t *testing.T) {
	t.Parallel()
	if len(DefaultSeeders) != 12 {
		t.Fatalf("expected 12 mainnet DefaultSeeders, got %d", len(DefaultSeeders))
	}
	parsed, err := ParseDefaultSeeders()
	if err != nil {
		t.Fatalf("ParseDefaultSeeders failed: %v", err)
	}
	seen := make(map[NodeID]struct{}, 12)
	for i, e := range parsed {
		if e.TCP != DefaultListenPort || e.UDP != DefaultListenPort {
			t.Fatalf("seeder %d ports = (%d, %d), want (%d, %d)", i, e.TCP, e.UDP, DefaultListenPort, DefaultListenPort)
		}
		if e.String() != DefaultSeeders[i] {
			t.Fatalf("seeder %d round-trip mismatch:\n got:  %s\n want: %s", i, e.String(), DefaultSeeders[i])
		}
		if _, dup := seen[e.ID]; dup {
			t.Fatalf("duplicate NodeID in DefaultSeeders at index %d", i)
		}
		seen[e.ID] = struct{}{}
	}
}

func TestParseEnodePR353EdgeCases(t *testing.T) {
	t.Parallel()
	validKey, err := GeneratePrivateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer validKey.Zeroize()
	validID := validKey.NodeID().Hex()

	// Valid IPv4 with default discport
	e, err := ParseEnode("enode://" + validID + "@192.0.2.10:35995")
	if err != nil {
		t.Fatalf("valid IPv4 enode rejected: %v", err)
	}
	if e.ID != validKey.NodeID() || e.IP.String() != "192.0.2.10" || e.TCP != 35995 || e.UDP != 35995 {
		t.Fatalf("unexpected parsed enode: %+v", e)
	}

	// Valid IPv6 with explicit discport
	e6, err := ParseEnode("enode://" + validID + "@[2001:db8::1]:35995?discport=30301")
	if err != nil {
		t.Fatalf("valid IPv6 enode rejected: %v", err)
	}
	if e6.IP.String() != "2001:db8::1" || e6.TCP != 35995 || e6.UDP != 30301 {
		t.Fatalf("unexpected parsed IPv6 enode: %+v", e6)
	}
	if !strings.Contains(e6.String(), "?discport=30301") {
		t.Fatalf("expected ?discport=30301 in String(), got %s", e6.String())
	}

	// Off-curve 64-byte NodeID (all 0x01 bytes is not on y^2 = x^3 + 7 mod p)
	offCurve := strings.Repeat("01", 64)
	if _, err := ParseNodeID(offCurve); err == nil {
		t.Fatalf("expected off-curve NodeID to be rejected")
	}

	// Relaxed canonical enode compatibility cases (P6-14): 0x-prefixed ID, empty/duplicate discport,
	// unknown query keys, path, and fragment all parse while preserving PR #353 curve/IP/port checks.
	compatCases := []struct {
		name    string
		raw     string
		wantUDP uint16
	}{
		{"0x-prefixed id", "enode://0x" + validID + "@192.0.2.10:35995", 35995},
		{"0X-prefixed id", "enode://0X" + validID + "@192.0.2.10:35995", 35995},
		{"empty discport defaults to tcp", "enode://" + validID + "@127.0.0.1:35995?discport=", 35995},
		{"duplicate discport uses first", "enode://" + validID + "@127.0.0.1:35995?discport=30301&discport=30302", 30301},
		{"unknown query key ignored", "enode://" + validID + "@127.0.0.1:35995?foo=1", 35995},
		{"path ignored", "enode://" + validID + "@127.0.0.1:35995/extra", 35995},
		{"fragment ignored", "enode://" + validID + "@127.0.0.1:35995#frag", 35995},
	}
	for _, tc := range compatCases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := ParseEnode(tc.raw)
			if err != nil {
				t.Fatalf("ParseEnode(%q) unexpected error: %v", tc.raw, err)
			}
			if got.ID != validKey.NodeID() || got.TCP != 35995 || got.UDP != tc.wantUDP {
				t.Fatalf("ParseEnode(%q) = %+v, want UDP=%d", tc.raw, got, tc.wantUDP)
			}
		})
	}

	badCases := []struct {
		name string
		raw  string
	}{
		{"malformed URL triggers url.Parse before scheme", "://bad\x7furl"},
		{"control char in URL", "enode://" + validID + "@127.0.0.1:35995\n"},
		{"wrong scheme", "http://" + validID + "@127.0.0.1:35995"},
		{"missing user", "enode://127.0.0.1:35995"},
		{"password present", "enode://" + validID + ":secret@127.0.0.1:35995"},
		{"short id", "enode://abcd@127.0.0.1:35995"},
		{"off-curve id", "enode://" + offCurve + "@127.0.0.1:35995"},
		{"zero id", "enode://" + strings.Repeat("00", 64) + "@127.0.0.1:35995"},
		{"DNS hostname rejected", "enode://" + validID + "@seed.zenon.network:35995"},
		{"IPv6 zone rejected", "enode://" + validID + "@[fe80::1%25en0]:35995"},
		{"missing port", "enode://" + validID + "@127.0.0.1"},
		{"port overflow uint16", "enode://" + validID + "@127.0.0.1:70000"},
		{"discport overflow", "enode://" + validID + "@127.0.0.1:35995?discport=70000"},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseEnode(tc.raw); err == nil {
				t.Fatalf("ParseEnode(%q) succeeded, expected error", tc.raw)
			} else if !errors.Is(err, ErrInvalidEnode) {
				t.Fatalf("ParseEnode(%q) error = %v, want wrapped ErrInvalidEnode", tc.raw, err)
			}
		})
	}
}

func TestPrivateKeyPersistenceAndZeroize(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	keyPath := filepath.Join(dir, NetworkPrivateKeyFilename)

	k1, err := LoadOrGeneratePrivateKey(keyPath)
	if err != nil {
		t.Fatalf("LoadOrGeneratePrivateKey (create): %v", err)
	}
	info, err := os.Stat(keyPath)
	if err != nil {
		t.Fatalf("stat key file: %v", err)
	}
	if mode := info.Mode().Perm(); mode != 0o600 {
		t.Fatalf("key file mode = %04o, want 0600", mode)
	}
	rawFile, err := os.ReadFile(keyPath)
	if err != nil {
		t.Fatalf("read key file: %v", err)
	}
	if len(rawFile) != 64 {
		t.Fatalf("key file len = %d, want 64 ASCII hex chars", len(rawFile))
	}

	k2, err := LoadOrGeneratePrivateKey(keyPath)
	if err != nil {
		t.Fatalf("LoadOrGeneratePrivateKey (reload): %v", err)
	}
	defer k2.Zeroize()
	if k1.NodeID() != k2.NodeID() || k1.Bytes() != k2.Bytes() {
		t.Fatalf("reloaded key differs from generated key")
	}

	k1.Zeroize()
	var zero32 [32]byte
	if k1.Bytes() != zero32 {
		t.Fatalf("Zeroize did not scrub scalar bytes")
	}

	// Corrupt file must NOT be silently overwritten
	badPath := filepath.Join(dir, "corrupt-key")
	if err := os.WriteFile(badPath, []byte("not-hex"), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := LoadOrGeneratePrivateKey(badPath); err == nil {
		t.Fatalf("expected corrupt key file to return error")
	}
}

func TestDiscReasonAndHandshakeRLP(t *testing.T) {
	t.Parallel()
	if DiscSubprotocolError != 0x0c || uint8(DiscSubprotocolError) != 12 {
		t.Fatalf("DiscSubprotocolError = 0x%02x (%d), want 0x0c (12)", uint8(DiscSubprotocolError), uint8(DiscSubprotocolError))
	}

	for r := DiscRequested; r <= DiscSubprotocolError; r++ {
		enc := EncodeDiscReason(r)
		dec, err := DecodeDiscReason(enc)
		if err != nil {
			t.Fatalf("DecodeDiscReason(%v): %v", r, err)
		}
		if dec != r {
			t.Fatalf("round-trip DiscReason = %v, want %v", dec, r)
		}
	}

	k, err := GeneratePrivateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer k.Zeroize()

	hs := ProtoHandshake{
		Version:    BaseProtocolVersion,
		Name:       DefaultNodeName,
		Caps:       []Cap{{Name: "eth", Version: 61}},
		ListenPort: DefaultListenPort,
		ID:         k.NodeID(),
	}
	enc := EncodeProtoHandshake(hs)
	dec, err := DecodeProtoHandshake(enc)
	if err != nil {
		t.Fatalf("DecodeProtoHandshake: %v", err)
	}
	if dec.Version != hs.Version || dec.Name != hs.Name || dec.ListenPort != hs.ListenPort || dec.ID != hs.ID {
		t.Fatalf("decoded handshake mismatch: got %+v, want %+v", dec, hs)
	}
	if len(dec.Caps) != 1 || dec.Caps[0] != hs.Caps[0] {
		t.Fatalf("decoded caps mismatch: got %+v, want %+v", dec.Caps, hs.Caps)
	}

	// Verify NodeID JSON/text marshaling
	txt, err := hs.ID.MarshalText()
	if err != nil {
		t.Fatal(err)
	}
	var id2 NodeID
	if err := id2.UnmarshalText(txt); err != nil {
		t.Fatal(err)
	}
	if id2 != hs.ID {
		t.Fatalf("NodeID text round-trip mismatch")
	}
	if _, err := hex.DecodeString(id2.Hex()); err != nil {
		t.Fatalf("NodeID.Hex invalid: %v", err)
	}
}

func TestMsgPipeRoundTripAndClose(t *testing.T) {
	t.Parallel()
	a, b := MsgPipe()
	defer a.Close()

	want := []byte{0xc2, 0x01, 0x02}
	errCh := make(chan error, 1)
	go func() {
		errCh <- Send(a, 0x10, want)
	}()

	got, err := b.ReadMsg()
	if err != nil {
		t.Fatalf("b.ReadMsg: %v", err)
	}
	if err := <-errCh; err != nil {
		t.Fatalf("Send: %v", err)
	}
	if got.Code != 0x10 || got.Size != uint32(len(want)) || !bytes.Equal(got.Payload, want) {
		t.Fatalf("unexpected msg: %+v", got)
	}

	_ = a.Close()
	if _, err := b.ReadMsg(); !errors.Is(err, ErrPipeClosed) {
		t.Fatalf("ReadMsg after close = %v, want ErrPipeClosed", err)
	}
}
