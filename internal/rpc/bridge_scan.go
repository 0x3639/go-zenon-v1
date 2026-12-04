package rpc

import (
	"bytes"
	"cmp"
	"context"
	"slices"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
)

// Bounded, cancellable embedded.bridge list scans (LUP-194).
//
// Every scan here streams the bridge storage prefix once, polls the request
// context before each entry, and retains at most one page worth of results
// (or, for the lists whose response order is not storage order, the
// pageIndex*pageSize+pageSize smallest entries under the response order)
// instead of materializing the whole history before paginating. Counts,
// page contents and page order are identical to building the full sorted
// list and applying paginateSlice to it.

// bridgeListDecodeHook is an optional test-only callback invoked once per
// wrap or unwrap request ABI decode performed by the embedded.bridge list
// scans, with the storage prefix of the entry (bridge.PrefixWrapRequest or
// bridge.PrefixUnwrapRequest) and its id (wrap request id, or unwrap source
// transaction hash).
var bridgeListDecodeHook atomic.Pointer[func(prefix byte, id types.Hash)]

func decodeWrapForList(id types.Hash, value []byte) (*bridge.WrapTokenRequest, error) {
	if hook := bridgeListDecodeHook.Load(); hook != nil {
		(*hook)(bridge.PrefixWrapRequest, id)
	}
	return bridge.DecodeWrapTokenRequest(id, value)
}

func decodeUnwrapForList(txHash types.Hash, logIndex uint32, value []byte) (*bridge.UnwrapTokenRequest, error) {
	if hook := bridgeListDecodeHook.Load(); hook != nil {
		(*hook)(bridge.PrefixUnwrapRequest, txHash)
	}
	return bridge.DecodeUnwrapTokenRequest(txHash, logIndex, value)
}

// pageWindow is the [start, end) range of list positions paginateSlice
// returns for page pageIndex of size pageSize, computed before the list
// length is known. Positions at or past the end of the list never occur, so
// the clamping paginateSlice applies is implied, and a pageSize of 0 yields
// an empty window. The uint64 product of two uint32 values cannot wrap.
type pageWindow struct{ start, end uint64 }

func newPageWindow(pageIndex, pageSize uint32) pageWindow {
	start := uint64(pageIndex) * uint64(pageSize)
	return pageWindow{start: start, end: start + uint64(pageSize)}
}

func (w pageWindow) contains(position int) bool {
	p := uint64(position)
	return p >= w.start && p < w.end
}

func (w pageWindow) empty() bool { return w.end <= w.start }

// containsBytes returns a raw-value prefilter passing only the packed values
// that contain needle. The bridge ABI decoder copies string fields
// (string(output[begin:begin+length])) and address fields
// (output[index+12:index+32]) verbatim out of one contiguous region of the
// packed value, so a value that does not contain needle can never decode to
// a request whose such field equals needle: skipping it undecoded cannot
// change which requests match. needle must be non-empty.
func containsBytes(needle []byte) func([]byte) bool {
	return func(value []byte) bool {
		return bytes.Contains(value, needle)
	}
}

// pageSelector keeps, out of a stream of items, only the ones that can land
// on the window of the stream fully sorted by cmp: the window.end smallest
// under cmp, held in a max-heap. cmp must be a strict total order over the
// stream (no two streamed items compare equal), so the retained set and its
// sorted order equal sorting every item and then paginating.
type pageSelector[T any] struct {
	window pageWindow
	cmp    func(a, b T) int
	heap   []T // max-heap under cmp: heap[0] is the largest retained item
	count  int
}

func newPageSelector[T any](window pageWindow, cmp func(a, b T) int) *pageSelector[T] {
	return &pageSelector[T]{window: window, cmp: cmp}
}

func (s *pageSelector[T]) offer(x T) {
	s.count++
	if s.window.empty() {
		return
	}
	if uint64(len(s.heap)) < s.window.end {
		s.heap = append(s.heap, x)
		s.siftUp(len(s.heap) - 1)
		return
	}
	if s.cmp(x, s.heap[0]) < 0 {
		s.heap[0] = x
		s.siftDown(0)
	}
}

func (s *pageSelector[T]) siftUp(i int) {
	for i > 0 {
		parent := (i - 1) / 2
		if s.cmp(s.heap[i], s.heap[parent]) <= 0 {
			return
		}
		s.heap[i], s.heap[parent] = s.heap[parent], s.heap[i]
		i = parent
	}
}

func (s *pageSelector[T]) siftDown(i int) {
	n := len(s.heap)
	for {
		largest := i
		if l := 2*i + 1; l < n && s.cmp(s.heap[l], s.heap[largest]) > 0 {
			largest = l
		}
		if r := 2*i + 2; r < n && s.cmp(s.heap[r], s.heap[largest]) > 0 {
			largest = r
		}
		if largest == i {
			return
		}
		s.heap[i], s.heap[largest] = s.heap[largest], s.heap[i]
		i = largest
	}
}

// page returns the retained items on the window in cmp order. It consumes
// the selector.
func (s *pageSelector[T]) page() []T {
	slices.SortFunc(s.heap, s.cmp)
	if uint64(len(s.heap)) <= s.window.start {
		return []T{}
	}
	out := make([]T, len(s.heap)-int(s.window.start))
	copy(out, s.heap[s.window.start:])
	s.heap = nil
	return out
}

// scanWrapRequestPage walks the wrap requests in storage key order — the
// order bridge.ListWrapTokenRequests returns, newest creation height first —
// and returns the ones on page pageIndex of size pageSize among those match
// accepts, plus how many match accepts.
//
// A nil match accepts every request: then only the requests on the page are
// ABI-decoded and the rest are counted by key. Otherwise every request is
// decoded to test it, except that entries a non-nil candidate rejects are
// skipped undecoded; candidate must pass every value whose request match
// accepts. A request that is decoded and fails to decode fails the scan, as
// it fails bridge.ListWrapTokenRequests.
func scanWrapRequestPage(
	ctx context.Context,
	vctx abi_common.VmContext,
	candidate func([]byte) bool,
	match func(*bridge.WrapTokenRequest) bool,
	pageIndex, pageSize uint32,
) ([]rpcWrapTokenRequest, int, error) {
	window := newPageWindow(pageIndex, pageSize)
	page := []rpcWrapTokenRequest{}
	count := 0
	err := bridge.ScanWrapTokenRequests(ctx, vctx, func(id types.Hash, value []byte) error {
		if candidate != nil && !candidate(value) {
			return nil
		}
		onPage := window.contains(count)
		if match == nil && !onPage {
			count++
			return nil
		}
		req, err := decodeWrapForList(id, value)
		if err != nil {
			return err
		}
		if match != nil && !match(req) {
			return nil
		}
		if onPage {
			page = append(page, toRPCWrapRequest(req))
		}
		count++
		return nil
	})
	if err != nil {
		return nil, 0, err
	}
	return page, count, nil
}

// unsignedWrapEntry is a decoded unsigned wrap request and its position in
// storage key order.
type unsignedWrapEntry struct {
	req *bridge.WrapTokenRequest
	seq int
}

// compareUnsignedWrapEntries is the embedded.bridge.getAllUnsignedWrapTokenRequests
// response order (spec/08 §3.2, OLDEST-FIRST): ascending CreationMomentumHeight,
// then ascending id. Comparing the raw id bytes equals comparing their
// fixed-width lowercase hex strings. The storage position breaks the
// remaining (corrupt-state only) ties so the order is total.
func compareUnsignedWrapEntries(a, b unsignedWrapEntry) int {
	if c := cmp.Compare(a.req.CreationMomentumHeight, b.req.CreationMomentumHeight); c != 0 {
		return c
	}
	if c := bytes.Compare(a.req.Id[:], b.req.Id[:]); c != 0 {
		return c
	}
	return cmp.Compare(a.seq, b.seq)
}

// scanUnsignedWrapRequestPage returns page pageIndex of size pageSize of the
// wrap requests with an empty signature, oldest first, plus their count. The
// signature is only known after decoding, so every request is decoded (and
// any request failing to decode fails the scan, as before), but only the
// requests that can land on the page are retained.
func scanUnsignedWrapRequestPage(ctx context.Context, vctx abi_common.VmContext, pageIndex, pageSize uint32) ([]rpcWrapTokenRequest, int, error) {
	sel := newPageSelector(newPageWindow(pageIndex, pageSize), compareUnsignedWrapEntries)
	seq := 0
	err := bridge.ScanWrapTokenRequests(ctx, vctx, func(id types.Hash, value []byte) error {
		req, err := decodeWrapForList(id, value)
		if err != nil {
			return err
		}
		pos := seq
		seq++
		if req.Signature != "" {
			return nil
		}
		sel.offer(unsignedWrapEntry{req: req, seq: pos})
		return nil
	})
	if err != nil {
		return nil, 0, err
	}
	entries := sel.page()
	page := make([]rpcWrapTokenRequest, 0, len(entries))
	for _, e := range entries {
		page = append(page, toRPCWrapRequest(e.req))
	}
	return page, sel.count, nil
}

// unwrapListEntry is a decoded unwrap request and its position in storage
// key order.
type unwrapListEntry struct {
	req *bridge.UnwrapTokenRequest
	seq int
}

// compareUnwrapListEntries is the embedded.bridge.getAllUnwrapTokenRequests*
// response order: descending RegistrationMomentumHeight, then ascending
// transaction hash, then ascending log index. Comparing the raw hash bytes
// equals comparing their fixed-width lowercase hex strings. The storage
// position breaks the remaining (corrupt-state only) ties so the order is
// total.
func compareUnwrapListEntries(a, b unwrapListEntry) int {
	if c := cmp.Compare(b.req.RegistrationMomentumHeight, a.req.RegistrationMomentumHeight); c != 0 {
		return c
	}
	if c := bytes.Compare(a.req.TransactionHash[:], b.req.TransactionHash[:]); c != 0 {
		return c
	}
	if c := cmp.Compare(a.req.LogIndex, b.req.LogIndex); c != 0 {
		return c
	}
	return cmp.Compare(a.seq, b.seq)
}

// scanUnwrapRequestPage returns page pageIndex of size pageSize of the unwrap
// requests match accepts (every request for a nil match), newest
// registration first, plus how many match accepts. Entries that fail to
// decode are skipped and not counted. Ordering by registration height needs
// every matching request decoded, but only the requests that can land on the
// page are retained; entries a non-nil candidate rejects are skipped
// undecoded, and candidate must pass every value whose request match accepts.
func scanUnwrapRequestPage(
	ctx context.Context,
	vctx abi_common.VmContext,
	candidate func([]byte) bool,
	match func(*bridge.UnwrapTokenRequest) bool,
	pageIndex, pageSize uint32,
) ([]rpcUnwrapTokenRequest, int, error) {
	sel := newPageSelector(newPageWindow(pageIndex, pageSize), compareUnwrapListEntries)
	seq := 0
	err := bridge.ScanUnwrapTokenRequests(ctx, vctx, func(txHash types.Hash, logIndex uint32, value []byte) error {
		pos := seq
		seq++
		if candidate != nil && !candidate(value) {
			return nil
		}
		req, err := decodeUnwrapForList(txHash, logIndex, value)
		if err != nil {
			return nil
		}
		if match != nil && !match(req) {
			return nil
		}
		sel.offer(unwrapListEntry{req: req, seq: pos})
		return nil
	})
	if err != nil {
		return nil, 0, err
	}
	entries := sel.page()
	page := make([]rpcUnwrapTokenRequest, 0, len(entries))
	for _, e := range entries {
		page = append(page, toRPCUnwrapRequest(e.req))
	}
	return page, sel.count, nil
}
