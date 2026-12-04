package rpc_test

import (
	"context"
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/rpc"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
)

// LUP-191 / #54: embedded.pillar.getPillarEpochHistory must do a bounded
// amount of work per page, stop when the request context is canceled, and
// return exactly what go-zenon's PillarApi.GetPillarEpochHistory returns
// (count = lastEpoch+1, one entry per epoch newest first, zero-filled epochs,
// int64 page anchor).

// pehRecord is one stored [0x05] || le_u64(epoch) || name record.
type pehRecord struct {
	giveBlock    uint8
	giveDelegate uint8
	produced     int32
	expected     int32
	weight       uint64
}

// pehFixture is the in-memory model of the pillar contract's epoch history,
// used both to seed genesis storage and to drive the go-zenon reference.
type pehFixture struct {
	lastEpoch *int64 // nil: no lastEpochUpdate stored (go-zenon reads -1)
	records   map[uint64]map[string]pehRecord
}

func (f *pehFixture) add(epoch uint64, name string, r pehRecord) {
	if f.records == nil {
		f.records = make(map[uint64]map[string]pehRecord)
	}
	if f.records[epoch] == nil {
		f.records[epoch] = make(map[string]pehRecord)
	}
	f.records[epoch][name] = r
}

func (f *pehFixture) patch(t *testing.T) *storage.Patch {
	t.Helper()
	p := storage.NewPatch()
	for epoch, byName := range f.records {
		for name, r := range byName {
			raw, err := pillar.ABI().PackVariable("pillarEpochHistory",
				r.giveBlock, r.giveDelegate, r.produced, r.expected, common.FromUint64(r.weight))
			if err != nil {
				t.Fatalf("pack pillarEpochHistory: %v", err)
			}
			p.Put(contractStorageKey(types.PillarContract, pillar.PillarEpochHistoryKey(epoch, name)), raw)
		}
	}
	if f.lastEpoch != nil {
		raw, err := abi_common.CommonABI().PackVariable("lastEpochUpdate", *f.lastEpoch)
		if err != nil {
			t.Fatalf("pack lastEpochUpdate: %v", err)
		}
		k := abi_common.LastEpochUpdateKey()
		p.Put(contractStorageKey(types.PillarContract, k[:]), raw)
	}
	return p
}

// goZenonPillarEpochHistoryMarshal mirrors go-zenon's
// definition.PillarEpochHistoryMarshal field order and JSON tags.
type goZenonPillarEpochHistoryMarshal struct {
	Name                         string `json:"name"`
	Epoch                        uint64 `json:"epoch"`
	GiveBlockRewardPercentage    uint8  `json:"giveBlockRewardPercentage"`
	GiveDelegateRewardPercentage uint8  `json:"giveDelegateRewardPercentage"`
	ProducedBlockNum             int32  `json:"producedBlockNum"`
	ExpectedBlockNum             int32  `json:"expectedBlockNum"`
	Weight                       string `json:"weight"`
}

// goZenonPillarEpochHistoryList mirrors go-zenon's embedded.PillarEpochHistoryList.
type goZenonPillarEpochHistoryList struct {
	Count int64                               `json:"count"`
	List  []*goZenonPillarEpochHistoryMarshal `json:"list"`
}

// goZenonGetPillarEpochHistory is a line-by-line port of go-zenon dev
// PillarApi.GetPillarEpochHistory (rpc/api/embedded/pillar.go) after its
// parameter checks, over the fixture model. GetPillarEpochHistoryList(epoch)
// is modelled as every record of that epoch in name byte order (storage-key
// order), and the first record whose name matches wins.
func goZenonGetPillarEpochHistory(f *pehFixture, pillarName string, pageIndex, pageSize uint32) *goZenonPillarEpochHistoryList {
	lastEpoch := int64(-1)
	if f.lastEpoch != nil {
		lastEpoch = *f.lastEpoch
	}
	epoch := lastEpoch - int64(pageIndex)*int64(pageSize)
	result := &goZenonPillarEpochHistoryList{
		Count: lastEpoch + 1,
		List:  make([]*goZenonPillarEpochHistoryMarshal, 0, pageSize),
	}
	for i := 0; i < int(pageSize); i += 1 {
		if epoch < 0 {
			break
		}
		names := make([]string, 0, len(f.records[uint64(epoch)]))
		for n := range f.records[uint64(epoch)] {
			names = append(names, n)
		}
		slices.Sort(names)
		found := false
		for _, n := range names {
			if n == pillarName {
				r := f.records[uint64(epoch)][n]
				result.List = append(result.List, &goZenonPillarEpochHistoryMarshal{
					Name:                         n,
					Epoch:                        uint64(epoch),
					GiveBlockRewardPercentage:    r.giveBlock,
					GiveDelegateRewardPercentage: r.giveDelegate,
					ProducedBlockNum:             r.produced,
					ExpectedBlockNum:             r.expected,
					Weight:                       fmt.Sprint(r.weight),
				})
				found = true
				break
			}
		}
		if !found {
			result.List = append(result.List, &goZenonPillarEpochHistoryMarshal{
				Name:   pillarName,
				Epoch:  uint64(epoch),
				Weight: "0",
			})
		}
		epoch -= 1
	}
	return result
}

func pehRec(epoch uint64) pehRecord {
	return pehRecord{
		giveBlock:    uint8(epoch + 1),
		giveDelegate: uint8(epoch + 50),
		produced:     int32(epoch*10 + 1),
		expected:     int32(epoch*10 + 2),
		weight:       epoch*1_000_000 + 7,
	}
}

// newSparsePEHFixture builds a 10-epoch history (lastEpoch 9) where "Late"
// registered in epoch 4 and skipped epochs 6 and 8, alongside names that share
// a key prefix with it, a pillar present in every epoch, 40 filler pillars and
// a stray record beyond lastEpoch.
func newSparsePEHFixture() *pehFixture {
	last := int64(9)
	f := &pehFixture{lastEpoch: &last}
	for _, e := range []uint64{4, 5, 7, 9} {
		f.add(e, "Late", pehRec(e))
	}
	// Same-prefix names in the epochs Late skipped: a point lookup for "Late"
	// must not pick them up.
	f.add(6, "LateX", pehRec(100))
	f.add(8, "LateX", pehRec(101))
	f.add(3, "Lat", pehRec(102))
	for e := uint64(0); e <= 9; e++ {
		f.add(e, "Full", pehRec(200+e))
		for i := 0; i < 40; i++ {
			f.add(e, fmt.Sprintf("Filler%02d", i), pehRec(300+e))
		}
	}
	// A record past lastEpoch is never reachable through go-zenon's walk.
	f.add(12, "Late", pehRec(12))
	return f
}

type pehEnv struct {
	d     *rpc.Dispatcher
	close func()
}

func newPEHEnv(t *testing.T, f *pehFixture) *pehEnv {
	t.Helper()
	env := newRPCTestEnv(t, nil, f.patch(t))
	srv := rpc.NewServer(rpc.DefaultConfig(), env.backend)
	return &pehEnv{d: srv.Dispatcher(), close: env.close}
}

func pehRequest(name string, pageIndex, pageSize uint64) []byte {
	nameJSON, _ := json.Marshal(name)
	return []byte(fmt.Sprintf(`{"jsonrpc":"2.0","id":1,"method":"embedded.pillar.getPillarEpochHistory","params":[%s,%d,%d]}`, nameJSON, pageIndex, pageSize))
}

func callPEH(t *testing.T, d *rpc.Dispatcher, ctx context.Context, name string, pageIndex, pageSize uint64) (json.RawMessage, *rpc.RPCError) {
	t.Helper()
	raw, ok := d.HandlePayload(ctx, pehRequest(name, pageIndex, pageSize))
	if !ok {
		t.Fatalf("getPillarEpochHistory(%q,%d,%d): no response", name, pageIndex, pageSize)
	}
	var env struct {
		Result json.RawMessage `json:"result"`
		Error  *rpc.RPCError   `json:"error"`
	}
	if err := json.Unmarshal(raw, &env); err != nil {
		t.Fatalf("unmarshal %s: %v", raw, err)
	}
	return env.Result, env.Error
}

// lookupRecorder installs the per-epoch lookup hook and records every epoch
// looked up. Tests in this package do not run in parallel, so every lookup
// seen comes from the test that installed the recorder.
type lookupRecorder struct {
	mu     sync.Mutex
	epochs []uint64
	onCall func(n int)
}

func recordLookups(t *testing.T) *lookupRecorder {
	t.Helper()
	r := &lookupRecorder{}
	restore := rpc.SetPillarEpochHistoryLookupHook(func(_ string, epoch uint64) {
		r.mu.Lock()
		r.epochs = append(r.epochs, epoch)
		count, cb := len(r.epochs), r.onCall
		r.mu.Unlock()
		if cb != nil {
			cb(count)
		}
	})
	t.Cleanup(restore)
	return r
}

func (r *lookupRecorder) take() []uint64 {
	r.mu.Lock()
	defer r.mu.Unlock()
	out := r.epochs
	r.epochs = nil
	return out
}

func epochRange(hi, lo int) []uint64 {
	var out []uint64
	for e := hi; e >= lo; e-- {
		out = append(out, uint64(e))
	}
	return out
}

func decodePEH(t *testing.T, raw json.RawMessage) goZenonPillarEpochHistoryList {
	t.Helper()
	var out goZenonPillarEpochHistoryList
	if err := json.Unmarshal(raw, &out); err != nil {
		t.Fatalf("decode %s: %v", raw, err)
	}
	return out
}

// TestPillarEpochHistoryGoZenonParityGrid compares the handler byte-for-byte
// with the go-zenon reference over a grid of names and page parameters on a
// sparse history.
func TestPillarEpochHistoryGoZenonParityGrid(t *testing.T) {
	f := newSparsePEHFixture()
	e := newPEHEnv(t, f)
	defer e.close()

	names := []string{"Late", "LateX", "Lat", "Full", "Filler07", "Unknown", "", strings.Repeat("n", 40)}
	pageIndexes := []uint64{0, 1, 2, 3, 4, 9, 10, 11, 1 << 22, 1<<32 - 1}
	pageSizes := []uint64{0, 1, 3, 4, 7, 10, 11, 1024}
	for _, name := range names {
		for _, pIdx := range pageIndexes {
			for _, pSize := range pageSizes {
				got, rpcErr := callPEH(t, e.d, context.Background(), name, pIdx, pSize)
				if rpcErr != nil {
					t.Fatalf("(%q,%d,%d): unexpected error %v", name, pIdx, pSize, rpcErr)
				}
				want, err := json.Marshal(goZenonGetPillarEpochHistory(f, name, uint32(pIdx), uint32(pSize)))
				if err != nil {
					t.Fatal(err)
				}
				if string(got) != string(want) {
					t.Fatalf("(%q,%d,%d) diverges from go-zenon:\n got  %s\n want %s", name, pIdx, pSize, got, want)
				}
			}
		}
	}
}

// TestPillarEpochHistorySparseGolden pins hand-checked results for a pillar
// registered after epoch 0 with gaps, independently of the reference port.
func TestPillarEpochHistorySparseGolden(t *testing.T) {
	f := newSparsePEHFixture()
	e := newPEHEnv(t, f)
	defer e.close()

	type want struct {
		epochs []uint64
		real   []uint64 // epochs that carry Late's stored record
	}
	cases := []struct {
		pIdx, pSize uint64
		want        want
	}{
		{0, 10, want{epochRange(9, 0), []uint64{9, 7, 5, 4}}},
		{0, 1024, want{epochRange(9, 0), []uint64{9, 7, 5, 4}}},
		{1, 4, want{epochRange(5, 2), []uint64{5, 4}}},
		{2, 4, want{epochRange(1, 0), nil}}, // partial last page
		{3, 4, want{nil, nil}},              // past epoch 0
		{0, 0, want{nil, nil}},
		{1 << 22, 1024, want{nil, nil}},   // go-zenon master wraps this to page 0
		{1<<32 - 1, 1024, want{nil, nil}}, // largest anchor
	}
	for _, tc := range cases {
		raw, rpcErr := callPEH(t, e.d, context.Background(), "Late", tc.pIdx, tc.pSize)
		if rpcErr != nil {
			t.Fatalf("(Late,%d,%d): %v", tc.pIdx, tc.pSize, rpcErr)
		}
		if len(tc.want.epochs) == 0 && !strings.HasSuffix(string(raw), `"list":[]}`) {
			t.Fatalf("(Late,%d,%d) = %s, want an empty list, not null", tc.pIdx, tc.pSize, raw)
		}
		got := decodePEH(t, raw)
		if got.Count != 10 {
			t.Fatalf("(Late,%d,%d) count = %d, want lastEpoch+1 = 10", tc.pIdx, tc.pSize, got.Count)
		}
		var gotEpochs []uint64
		for _, item := range got.List {
			gotEpochs = append(gotEpochs, item.Epoch)
			if item.Name != "Late" {
				t.Fatalf("(Late,%d,%d) entry name = %q", tc.pIdx, tc.pSize, item.Name)
			}
			r, isReal := pehRecord{}, slices.Contains(tc.want.real, item.Epoch)
			if isReal {
				r = pehRec(item.Epoch)
			}
			wantItem := goZenonPillarEpochHistoryMarshal{
				Name:                         "Late",
				Epoch:                        item.Epoch,
				GiveBlockRewardPercentage:    r.giveBlock,
				GiveDelegateRewardPercentage: r.giveDelegate,
				ProducedBlockNum:             r.produced,
				ExpectedBlockNum:             r.expected,
				Weight:                       fmt.Sprint(r.weight),
			}
			if *item != wantItem {
				t.Fatalf("(Late,%d,%d) epoch %d = %+v, want %+v", tc.pIdx, tc.pSize, item.Epoch, *item, wantItem)
			}
		}
		if !slices.Equal(gotEpochs, tc.want.epochs) {
			t.Fatalf("(Late,%d,%d) epochs = %v, want %v", tc.pIdx, tc.pSize, gotEpochs, tc.want.epochs)
		}
	}

	// An unknown pillar gets zero entries under the requested name.
	raw, rpcErr := callPEH(t, e.d, context.Background(), "Nobody", 0, 3)
	if rpcErr != nil {
		t.Fatal(rpcErr)
	}
	const zero = `"giveBlockRewardPercentage":0,"giveDelegateRewardPercentage":0,"producedBlockNum":0,"expectedBlockNum":0,"weight":"0"}`
	wantRaw := `{"count":10,"list":[` +
		`{"name":"Nobody","epoch":9,` + zero + `,` +
		`{"name":"Nobody","epoch":8,` + zero + `,` +
		`{"name":"Nobody","epoch":7,` + zero + `]}`
	if string(raw) != wantRaw {
		t.Fatalf("unknown pillar = %s, want %s", raw, wantRaw)
	}
}

// TestPillarEpochHistoryLastEpochEdges covers the contract before its first
// epoch update (go-zenon reads lastEpoch -1) and right after epoch 0.
func TestPillarEpochHistoryLastEpochEdges(t *testing.T) {
	t.Run("no lastEpochUpdate", func(t *testing.T) {
		f := &pehFixture{}
		// Records exist, but go-zenon never reads them without an epoch update.
		f.add(0, "Alpha", pehRec(0))
		f.add(3, "Alpha", pehRec(3))
		e := newPEHEnv(t, f)
		defer e.close()
		rec := recordLookups(t)
		for _, pIdx := range []uint64{0, 1, 1<<32 - 1} {
			for _, pSize := range []uint64{0, 1, 1024} {
				raw, rpcErr := callPEH(t, e.d, context.Background(), "Alpha", pIdx, pSize)
				if rpcErr != nil || string(raw) != `{"count":0,"list":[]}` {
					t.Fatalf("(Alpha,%d,%d) = (%s, %v), want {\"count\":0,\"list\":[]}", pIdx, pSize, raw, rpcErr)
				}
			}
		}
		if got := rec.take(); len(got) != 0 {
			t.Fatalf("lookups without lastEpochUpdate = %v, want none", got)
		}
	})

	t.Run("lastEpoch 0", func(t *testing.T) {
		zeroEpoch := int64(0)
		f := &pehFixture{lastEpoch: &zeroEpoch}
		f.add(0, "Alpha", pehRec(0))
		f.add(1, "Alpha", pehRec(1)) // beyond lastEpoch
		e := newPEHEnv(t, f)
		defer e.close()
		for _, tc := range []struct {
			pIdx, pSize uint64
			wantLen     int
		}{
			{0, 1, 1}, {0, 1024, 1}, {1, 1, 0}, {1, 1024, 0}, {0, 0, 0}, {1<<32 - 1, 1024, 0},
		} {
			raw, rpcErr := callPEH(t, e.d, context.Background(), "Alpha", tc.pIdx, tc.pSize)
			if rpcErr != nil {
				t.Fatal(rpcErr)
			}
			want, _ := json.Marshal(goZenonGetPillarEpochHistory(f, "Alpha", uint32(tc.pIdx), uint32(tc.pSize)))
			if string(raw) != string(want) {
				t.Fatalf("(Alpha,%d,%d) = %s, want %s", tc.pIdx, tc.pSize, raw, want)
			}
			got := decodePEH(t, raw)
			if got.Count != 1 || len(got.List) != tc.wantLen {
				t.Fatalf("(Alpha,%d,%d) = %s, want count 1 and %d entries", tc.pIdx, tc.pSize, raw, tc.wantLen)
			}
			if tc.wantLen == 1 && (got.List[0].Epoch != 0 || got.List[0].ProducedBlockNum != pehRec(0).produced) {
				t.Fatalf("(Alpha,%d,%d) = %s, want the epoch-0 record", tc.pIdx, tc.pSize, raw)
			}
		}
	})
}

// TestPillarEpochHistoryParamValidation checks the bounds and go-zenon dev's
// check order (pageSize before name length).
func TestPillarEpochHistoryParamValidation(t *testing.T) {
	f := newSparsePEHFixture()
	e := newPEHEnv(t, f)
	defer e.close()
	rec := recordLookups(t)

	cases := []struct {
		label   string
		name    string
		pSize   uint64
		wantMsg string
	}{
		{"pageSize 1025", "Late", 1025, "pageSize 1025 exceeds max 1024"},
		{"name 41 bytes", strings.Repeat("a", 41), 10, "pillar name exceeds 40 bytes"},
		{"both invalid: pageSize wins", strings.Repeat("a", 41), 1025, "pageSize 1025 exceeds max 1024"},
	}
	for _, tc := range cases {
		_, rpcErr := callPEH(t, e.d, context.Background(), tc.name, 0, tc.pSize)
		if rpcErr == nil || rpcErr.Code != rpc.ErrCodeDefault || rpcErr.Message != tc.wantMsg {
			t.Fatalf("%s: got %v, want -32000 %q", tc.label, rpcErr, tc.wantMsg)
		}
	}
	if got := rec.take(); len(got) != 0 {
		t.Fatalf("rejected requests performed lookups: %v", got)
	}

	// 40 bytes is the longest accepted name.
	if raw, rpcErr := callPEH(t, e.d, context.Background(), strings.Repeat("a", 40), 0, 2); rpcErr != nil || decodePEH(t, raw).Count != 10 {
		t.Fatalf("40-byte name = (%s, %v)", raw, rpcErr)
	}
}

// TestPillarEpochHistoryBoundedLookups checks that a page costs exactly one
// lookup per returned epoch, no matter how many records are stored.
func TestPillarEpochHistoryBoundedLookups(t *testing.T) {
	f := newSparsePEHFixture()
	// 1,000 more epochs of history for 40 pillars past what the walk reaches.
	last := int64(1009)
	f.lastEpoch = &last
	for ep := uint64(10); ep <= 1009; ep++ {
		for i := 0; i < 40; i++ {
			f.add(ep, fmt.Sprintf("Filler%02d", i), pehRec(ep))
		}
	}
	e := newPEHEnv(t, f)
	defer e.close()
	rec := recordLookups(t)

	cases := []struct {
		pIdx, pSize uint64
		want        []uint64
	}{
		{0, 3, epochRange(1009, 1007)},
		{335, 3, epochRange(4, 2)},
		{336, 3, epochRange(1, 0)},
		{337, 3, nil},
		{0, 1024, epochRange(1009, 0)},
		{1, 1024, nil},
		{1 << 22, 1024, nil},
		{1<<32 - 1, 1024, nil},
		{0, 0, nil},
	}
	for _, tc := range cases {
		raw, rpcErr := callPEH(t, e.d, context.Background(), "Late", tc.pIdx, tc.pSize)
		if rpcErr != nil {
			t.Fatalf("(Late,%d,%d): %v", tc.pIdx, tc.pSize, rpcErr)
		}
		got := rec.take()
		if !slices.Equal(got, tc.want) {
			t.Fatalf("(Late,%d,%d) looked up epochs %v, want %v", tc.pIdx, tc.pSize, got, tc.want)
		}
		if n := len(decodePEH(t, raw).List); n != len(tc.want) {
			t.Fatalf("(Late,%d,%d) returned %d entries for %d lookups", tc.pIdx, tc.pSize, n, len(tc.want))
		}
	}
}

// TestPillarEpochHistoryCancellation checks that a canceled or expired request
// context stops the per-epoch walk.
func TestPillarEpochHistoryCancellation(t *testing.T) {
	f := newSparsePEHFixture()
	e := newPEHEnv(t, f)
	defer e.close()
	rec := recordLookups(t)

	t.Run("canceled before the call", func(t *testing.T) {
		ctx, cancel := context.WithCancel(context.Background())
		cancel()
		_, rpcErr := callPEH(t, e.d, ctx, "Late", 0, 1024)
		if rpcErr == nil || rpcErr.Code != rpc.ErrCodeDefault || rpcErr.Message != context.Canceled.Error() {
			t.Fatalf("got %v, want -32000 %q", rpcErr, context.Canceled)
		}
		if got := rec.take(); len(got) != 0 {
			t.Fatalf("canceled request looked up epochs %v, want none", got)
		}
	})

	t.Run("deadline already passed", func(t *testing.T) {
		ctx, cancel := context.WithDeadline(context.Background(), time.Now().Add(-time.Second))
		defer cancel()
		_, rpcErr := callPEH(t, e.d, ctx, "Late", 0, 1024)
		if rpcErr == nil || rpcErr.Code != rpc.ErrCodeDefault || rpcErr.Message != context.DeadlineExceeded.Error() {
			t.Fatalf("got %v, want -32000 %q", rpcErr, context.DeadlineExceeded)
		}
		if got := rec.take(); len(got) != 0 {
			t.Fatalf("expired request looked up epochs %v, want none", got)
		}
	})

	t.Run("canceled mid-page", func(t *testing.T) {
		ctx, cancel := context.WithCancel(context.Background())
		defer cancel()
		rec.mu.Lock()
		rec.onCall = func(n int) {
			if n == 3 {
				cancel()
			}
		}
		rec.mu.Unlock()
		defer func() {
			rec.mu.Lock()
			rec.onCall = nil
			rec.mu.Unlock()
		}()
		_, rpcErr := callPEH(t, e.d, ctx, "Late", 0, 1024)
		if rpcErr == nil || rpcErr.Message != context.Canceled.Error() {
			t.Fatalf("got %v, want %q", rpcErr, context.Canceled)
		}
		// Cancel lands during the third lookup; the walk stops before the fourth.
		if got := rec.take(); !slices.Equal(got, epochRange(9, 7)) {
			t.Fatalf("looked up epochs %v, want %v", got, epochRange(9, 7))
		}
	})

	t.Run("live context unaffected", func(t *testing.T) {
		raw, rpcErr := callPEH(t, e.d, context.Background(), "Late", 0, 1024)
		if rpcErr != nil || len(decodePEH(t, raw).List) != 10 {
			t.Fatalf("got (%s, %v), want 10 entries", raw, rpcErr)
		}
		rec.take()
	})
}
