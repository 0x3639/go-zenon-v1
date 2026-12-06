package protocol

import (
	"context"
	"errors"
	"sync"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/codec/rlp"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Outbound TxMsg coalescing parameters for sustained 100–200+ TPS bursts.
//
// Individual RPC admissions and inbound gossip arrive 1-by-1; without batching,
// a 100–200 TPS burst queues 100–200 separate TxMsg frames/sec per peer and can
// hit BroadcastQueueMaxMsgs (1,024) on a briefly stalled peer even while using
// <3% of BroadcastQueueMaxBytes (16 MiB), disconnecting healthy peers with
// DiscUselessPeer. Coalescing outbound blocks over a short 25ms window (flushing
// immediately at 64 blocks or 512 KiB) collapses 1,200-block bursts into ~19
// frames and pre-encodes each block's RLP once across all connected peers.
const (
	// DefaultTxBroadcastFlushWindow bounds how long a partial outbound TxMsg
	// batch waits to coalesce additional transactions before flushing.
	DefaultTxBroadcastFlushWindow = 25 * time.Millisecond

	// TxBroadcastMaxBatchBlocks triggers an immediate outbound flush once this
	// many blocks are queued and caps each coalesced TxMsg frame.
	TxBroadcastMaxBatchBlocks = 64

	// TxBroadcastMaxBatchBytes triggers an immediate outbound flush once the
	// estimated RLP byte size reaches 512 KiB and caps multi-block TxMsg frames.
	TxBroadcastMaxBatchBytes = 512 * 1024

	// TxBroadcastMaxPendingBlocks bounds the coalescer buffer; excess bursts
	// flush inline so memory stays bounded without dropping transactions.
	TxBroadcastMaxPendingBlocks = 16_384

	// estimatedEmptyBlockRLPBytes approximates a zero-data AccountBlock's RLP
	// size for cheap byte-threshold accounting before encoding.
	estimatedEmptyBlockRLPBytes = 400
)

type encodedTxItem struct {
	hash types.Hash
	raw  []byte
}

// txBroadcaster coalesces outbound TxMsg blocks across a bounded flush window.
// mu is a leaf lock and is NEVER held across peerSetMu, BroadcastQueue, or
// AccountPool calls.
type txBroadcaster struct {
	mu           sync.Mutex
	pending      []*nom.AccountBlock
	pendingSeen  map[types.Hash]struct{}
	pendingBytes int
	wake         chan struct{}
}

func newTxBroadcaster() *txBroadcaster {
	return &txBroadcaster{
		pendingSeen: make(map[types.Hash]struct{}, TxBroadcastMaxBatchBlocks),
		wake:        make(chan struct{}, 1),
	}
}

func estimateBlockWireBytes(blk *nom.AccountBlock) int {
	if blk == nil {
		return 0
	}
	return estimatedEmptyBlockRLPBytes + len(blk.Data)
}

func (tb *txBroadcaster) enqueue(blocks []*nom.AccountBlock) (overflowChunk []*nom.AccountBlock) {
	tb.mu.Lock()
	for _, blk := range blocks {
		if blk == nil {
			continue
		}
		if blk.Hash != types.ZeroHash {
			if _, dup := tb.pendingSeen[blk.Hash]; dup {
				continue
			}
			tb.pendingSeen[blk.Hash] = struct{}{}
		}
		tb.pending = append(tb.pending, blk)
		tb.pendingBytes += estimateBlockWireBytes(blk)
	}
	if len(tb.pending) > TxBroadcastMaxPendingBlocks {
		overflowChunk = tb.popChunkLocked()
	}
	hasPending := len(tb.pending) > 0
	tb.mu.Unlock()

	if hasPending {
		select {
		case tb.wake <- struct{}{}:
		default:
		}
	}
	return overflowChunk
}

func (tb *txBroadcaster) readyToFlushNow() (hasPending bool, flushNow bool) {
	tb.mu.Lock()
	hasPending = len(tb.pending) > 0
	flushNow = len(tb.pending) >= TxBroadcastMaxBatchBlocks || tb.pendingBytes >= TxBroadcastMaxBatchBytes
	tb.mu.Unlock()
	return hasPending, flushNow
}

func (tb *txBroadcaster) popChunk() []*nom.AccountBlock {
	tb.mu.Lock()
	chunk := tb.popChunkLocked()
	tb.mu.Unlock()
	return chunk
}

func (tb *txBroadcaster) popChunkLocked() []*nom.AccountBlock {
	n := len(tb.pending)
	if n == 0 {
		return nil
	}
	take := 0
	chunkBytes := 0
	for take < n && take < TxBroadcastMaxBatchBlocks {
		est := estimateBlockWireBytes(tb.pending[take])
		if take > 0 && chunkBytes+est > TxBroadcastMaxBatchBytes {
			break
		}
		chunkBytes += est
		take++
	}
	chunk := make([]*nom.AccountBlock, take)
	copy(chunk, tb.pending[:take])
	for i := 0; i < take; i++ {
		if blk := tb.pending[i]; blk != nil && blk.Hash != types.ZeroHash {
			delete(tb.pendingSeen, blk.Hash)
		}
		tb.pending[i] = nil
	}
	rem := n - take
	if rem == 0 {
		tb.pending = tb.pending[:0]
		tb.pendingBytes = 0
	} else {
		copy(tb.pending, tb.pending[take:])
		clear(tb.pending[rem:])
		tb.pending = tb.pending[:rem]
		tb.pendingBytes -= chunkBytes
		if tb.pendingBytes < 0 {
			tb.pendingBytes = 0
		}
	}
	return chunk
}

func (tb *txBroadcaster) clear() {
	tb.mu.Lock()
	clear(tb.pending)
	tb.pending = tb.pending[:0]
	clear(tb.pendingSeen)
	tb.pendingBytes = 0
	tb.mu.Unlock()
}

func (pm *ProtocolManager) runTxBroadcaster(ctx context.Context) {
	flushWindow := pm.txFlushWindow
	if flushWindow <= 0 {
		flushWindow = DefaultTxBroadcastFlushWindow
	}
	timer := time.NewTimer(flushWindow)
	if !timer.Stop() {
		select {
		case <-timer.C:
		default:
		}
	}
	defer timer.Stop()

	for {
		hasPending, flushNow := pm.txBatch.readyToFlushNow()
		if !hasPending {
			select {
			case <-ctx.Done():
				return
			case <-pm.txBatch.wake:
				continue
			}
		}
		if flushNow {
			if chunk := pm.txBatch.popChunk(); len(chunk) > 0 {
				pm.broadcastTxsNow(chunk)
			}
			continue
		}

		timer.Reset(flushWindow)
		waitDone := false
		for !waitDone {
			select {
			case <-ctx.Done():
				return
			case <-timer.C:
				if chunk := pm.txBatch.popChunk(); len(chunk) > 0 {
					pm.broadcastTxsNow(chunk)
				}
				waitDone = true
			case <-pm.txBatch.wake:
				_, ready := pm.txBatch.readyToFlushNow()
				if ready {
					if !timer.Stop() {
						select {
						case <-timer.C:
						default:
						}
					}
					if chunk := pm.txBatch.popChunk(); len(chunk) > 0 {
						pm.broadcastTxsNow(chunk)
					}
					waitDone = true
				}
			}
		}
	}
}

// broadcastTxsNow encodes blocks' RLP once and enqueues per-peer filtered,
// frame-bounded TxMsg (0x12) payloads into every connected peer's BroadcastQueue,
// disconnecting any peer hitting ErrTxQueueOverflow with DiscUselessPeer.
func (pm *ProtocolManager) broadcastTxsNow(blocks []*nom.AccountBlock) {
	if len(blocks) == 0 {
		return
	}
	peers := pm.snapshotPeers()
	if len(peers) == 0 {
		return
	}

	encoded := make([]encodedTxItem, 0, len(blocks))
	var seen map[types.Hash]struct{}
	if len(blocks) > 1 {
		seen = make(map[types.Hash]struct{}, len(blocks))
	}
	for _, blk := range blocks {
		if blk == nil {
			continue
		}
		if seen != nil && blk.Hash != types.ZeroHash {
			if _, dup := seen[blk.Hash]; dup {
				continue
			}
			seen[blk.Hash] = struct{}{}
		}
		raw, err := blk.EncodeRLP()
		if err != nil || len(raw)+9 > MaxMessageSize {
			continue
		}
		encoded = append(encoded, encodedTxItem{hash: blk.Hash, raw: raw})
	}
	if len(encoded) == 0 {
		return
	}

	// Fast path for single-block broadcasts: assemble the RLP list payload once
	// and reuse it across all peers that do not yet know the hash.
	if len(encoded) == 1 {
		item := encoded[0]
		payload := rlp.AppendList(nil, item.raw)
		if len(payload) > MaxMessageSize {
			return
		}
		hashes := []types.Hash{item.hash}
		for _, p := range peers {
			if p.queue.KnownTxs().Has(item.hash) {
				continue
			}
			if err := p.queue.EnqueueTx(hashes, payload); errors.Is(err, ErrTxQueueOverflow) {
				p.Disconnect(p2p.DiscUselessPeer)
			}
		}
		return
	}

	// Multi-block batch: filter per peer and split into bounded RLP list frames.
	const maxListHeaderBytes = 9
	for _, p := range peers {
		known := p.queue.KnownTxs()
		var body []byte
		var hashes []types.Hash

		flushPeer := func() bool {
			if len(hashes) == 0 {
				return true
			}
			payload := rlp.AppendList(nil, body)
			body = body[:0]
			if len(payload) <= MaxMessageSize {
				if err := p.queue.EnqueueTx(hashes, payload); errors.Is(err, ErrTxQueueOverflow) {
					p.Disconnect(p2p.DiscUselessPeer)
					return false
				}
			}
			hashes = hashes[:0]
			return true
		}

		for _, item := range encoded {
			if known.Has(item.hash) {
				continue
			}
			if len(hashes) > 0 && (len(hashes) >= TxBroadcastMaxBatchBlocks ||
				len(body)+len(item.raw)+maxListHeaderBytes > TxBroadcastMaxBatchBytes ||
				len(body)+len(item.raw)+maxListHeaderBytes > MaxMessageSize) {
				if !flushPeer() {
					break
				}
			}
			body = append(body, item.raw...)
			hashes = append(hashes, item.hash)
		}
		_ = flushPeer()
	}
}
