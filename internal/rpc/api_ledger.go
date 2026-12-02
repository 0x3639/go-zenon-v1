package rpc

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"slices"
	"strings"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/token"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// formatPublishTxError converts a publishRawTransaction admission error into
// an *RPCError, enriching stale-acknowledgement refusals with the offending
// enforced spork ID (P7-22).
func formatPublishTxError(b *Backend, blk *nom.AccountBlock, err error) *RPCError {
	rpcErr := toRPCError(err)
	if rpcErr == nil {
		return nil
	}
	if !errors.Is(err, vmerr.ErrABMAStale) && !errors.Is(err, chain.ErrABMAStale) {
		return rpcErr
	}
	if b == nil || b.MomentumPool == nil || blk == nil {
		return rpcErr
	}
	ms, rel := b.MomentumPool.GetFrontierMomentumStore()
	if ms == nil {
		return rpcErr
	}
	defer rel()

	enforced, eErr := ms.EnforcedSporks()
	if eErr != nil || len(enforced) == 0 {
		return rpcErr
	}
	maH := blk.MomentumAcknowledged.Height
	var offending types.Hash
	var maxEnf uint64
	for _, rec := range enforced {
		if maH <= 1 || maH < rec.EnforcementHeight {
			if offending == types.ZeroHash || rec.EnforcementHeight > maxEnf {
				offending = rec.ID
				maxEnf = rec.EnforcementHeight
			}
		}
	}
	if offending == types.ZeroHash {
		if spIdx := b.MomentumPool.SporkIndex(); spIdx != nil {
			for _, rec := range enforced {
				if !spIdx.IsSporkActiveAt(maH, rec.ID) {
					offending = rec.ID
					break
				}
			}
		}
	}
	if offending == types.ZeroHash {
		offending = enforced[0].ID
	}
	if offending != types.ZeroHash && !strings.Contains(rpcErr.Message, offending.String()) {
		return &RPCError{
			Code:    rpcErr.Code,
			Message: fmt.Sprintf("%s (spork %s)", rpcErr.Message, offending.String()),
		}
	}
	return rpcErr
}

func requireMomentumStore(b *Backend) (*chain.MomentumStore, func(), error) {
	if b == nil || b.MomentumPool == nil {
		return nil, func() {}, &RPCError{Code: ErrCodeDefault, Message: "momentum pool unavailable"}
	}
	ms, rel := b.MomentumPool.GetFrontierMomentumStore()
	if ms == nil {
		return nil, func() {}, &RPCError{Code: ErrCodeDefault, Message: "momentum pool closed"}
	}
	return ms, rel, nil
}

func registerLedgerAPI(d *Dispatcher, b *Backend, subs *SubscriptionManager) {
	d.RegisterModule("ledger")

	// 1. ledger.string([]) -> "LedgerApi"
	d.RegisterMethod("ledger.string", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		return "LedgerApi", nil
	})

	// 2. ledger.publishRawTransaction([block: AccountBlock]) -> null
	//    Enforces: non-null, !IsEmbeddedAddress, known ZTS, <=77 digits, <=10,000 depth.
	d.RegisterMethod("ledger.publishRawTransaction", func(ctx context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		blk, err := ParseIncomingAccountBlockJSON(params[0])
		if err != nil {
			return nil, err
		}
		if types.IsEmbeddedAddress(blk.Address) {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "cannot publish embedded contract account block directly"}
		}

		// Require known ZTS when TokenStandard != ZeroTokenStandard.
		if blk.TokenStandard != types.ZeroTokenStandard {
			ms, rel, err := requireMomentumStore(b)
			if err != nil {
				return nil, err
			}
			vctx, vErr := newRPCVmContext(ms, types.TokenContract, b.params(), b.Consensus)
			var known bool
			if vErr == nil {
				if ti, tErr := token.GetTokenInfo(vctx, blk.TokenStandard); tErr == nil && ti != nil {
					known = true
				}
			}
			rel()
			if !known {
				return nil, &RPCError{Code: ErrCodeDefault, Message: fmt.Sprintf("unknown token standard %s", blk.TokenStandard)}
			}
		}

		if b.SubmitTx != nil {
			if err := b.SubmitTx(ctx, blk); err != nil {
				return nil, formatPublishTxError(b, blk, err)
			}
			return nil, nil
		}

		if b.Supervisor == nil || b.AccountPool == nil || b.MomentumPool == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "transaction submission unavailable"}
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		vctx := verifier.NewPoolContext(b.MomentumPool, b.AccountPool, b.params())
		tx, err := b.Supervisor.ApplyBlock(vctx, blk, supervisor.ApplyOptions{
			StrictPoW:            true,
			ContractReceiveRules: true,
			External:             true,
			MomentumStore:        ms,
			StoreLoader:          b.MomentumPool.GetMomentumStoreAt,
		})
		if err != nil {
			return nil, formatPublishTxError(b, blk, err)
		}
		isDP := false
		pF, pW := pow.MinResourcePrice, pow.MinResourcePrice
		if frontier, fErr := ms.Frontier(); fErr == nil && frontier != nil {
			isDP = b.MomentumPool.SporkIndex().IsSporkActiveAt(frontier.Height, types.DynamicPlasmaSpork)
			pF, pW = pow.ActivePrices(frontier.Version, frontier.NextFusionPrice, frontier.NextWorkPrice)
		}
		if err := b.AccountPool.AddAccountBlockTransaction(tx, isDP, pF, pW); err != nil {
			return nil, formatPublishTxError(b, blk, err)
		}
		return nil, nil
	})

	// 3. ledger.getUnconfirmedBlocksByAddress([address, pageIndex, pageSize])
	d.RegisterMethod("ledger.getUnconfirmedBlocksByAddress", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 3, 3)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		pageIndex, pageSize, err := decodePageParams(params, 1, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		var all []*nom.AccountBlock
		if b.AccountPool != nil {
			all = b.AccountPool.GetUncommittedAccountBlocksByAddress(addr)
		}
		paged, _ := paginateSlice(all, pageIndex, pageSize)
		list := make([]*RPCAccountBlock, 0, len(paged))
		for _, blk := range paged {
			list = append(list, ToRPCAccountBlock(blk, ms, b.params(), true))
		}
		return RPCAccountBlockList{
			List:  list,
			Count: len(all),
			More:  false,
		}, nil
	})

	// 4. ledger.getFrontierAccountBlock([address]) -> AccountBlock | null (includes uncommitted!)
	d.RegisterMethod("ledger.getFrontierAccountBlock", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		var blk *nom.AccountBlock
		if b.AccountPool != nil {
			as, asRel := b.AccountPool.GetFrontierAccountStore(addr)
			if as != nil {
				blk, err = as.Frontier()
				asRel()
				if err != nil {
					return nil, err
				}
			}
		} else {
			blk, err = ms.GetAccountStore(addr).Frontier()
			if err != nil {
				return nil, err
			}
		}
		if blk == nil {
			return nil, nil
		}
		return ToRPCAccountBlock(blk, ms, b.params(), true), nil
	})

	// 5. ledger.getAccountBlockByHash([blockHash]) -> AccountBlock | null (committed only!)
	d.RegisterMethod("ledger.getAccountBlockByHash", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		h, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		blk, err := ms.GetAccountBlockByHash(h)
		if err != nil {
			return nil, err
		}
		if blk == nil {
			return nil, nil
		}
		return ToRPCAccountBlock(blk, ms, b.params(), true), nil
	})

	// 6. ledger.getAccountBlocksByHeight([address, height, count]) -> ascending, height>=1, count<=1024
	d.RegisterMethod("ledger.getAccountBlocksByHeight", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 3, 3)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		height, err := decodeArg[uint64](params, 1)
		if err != nil {
			return nil, err
		}
		count, err := decodeArg[uint64](params, 2)
		if err != nil {
			return nil, err
		}
		if height < 1 {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "height must be >= 1"}
		}
		if count > MaxPageSize {
			return nil, &RPCError{Code: ErrCodeDefault, Message: fmt.Sprintf("count %d exceeds max %d", count, MaxPageSize)}
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		as := ms.GetAccountStore(addr)
		id, err := as.Identifier()
		if err != nil {
			return nil, err
		}
		blocks, err := as.MoreByHeight(height, count)
		if err != nil {
			return nil, err
		}
		list := make([]*RPCAccountBlock, 0, len(blocks))
		for _, blk := range blocks {
			list = append(list, ToRPCAccountBlock(blk, ms, b.params(), true))
		}
		return RPCAccountBlockList{
			List:  list,
			Count: int(id.Height),
			More:  false,
		}, nil
	})

	// 7. ledger.getAccountBlocksByPage([address, pageIndex, pageSize]) -> newest-first, pageSize<=1024
	d.RegisterMethod("ledger.getAccountBlocksByPage", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 3, 3)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		pageIndex, pageSize, err := decodePageParams(params, 1, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		as := ms.GetAccountStore(addr)
		id, err := as.Identifier()
		if err != nil {
			return nil, err
		}
		totalH := id.Height
		if totalH == 0 || pageSize == 0 {
			return RPCAccountBlockList{List: []*RPCAccountBlock{}, Count: int(totalH), More: false}, nil
		}
		offset := uint64(pageIndex) * uint64(pageSize)
		if offset >= totalH {
			return RPCAccountBlockList{List: []*RPCAccountBlock{}, Count: int(totalH), More: false}, nil
		}
		top := totalH - offset
		var low uint64 = 1
		if top > uint64(pageSize) {
			low = top - uint64(pageSize) + 1
		}
		blocks, err := as.MoreByHeight(low, top-low+1)
		if err != nil {
			return nil, err
		}
		// Reverse ascending range [low..top] into newest-first [top..low].
		slices.Reverse(blocks)
		list := make([]*RPCAccountBlock, 0, len(blocks))
		for _, blk := range blocks {
			list = append(list, ToRPCAccountBlock(blk, ms, b.params(), true))
		}
		more := low > 1
		return RPCAccountBlockList{
			List:  list,
			Count: int(totalH),
			More:  more,
		}, nil
	})

	// 8. ledger.getAccountInfoByAddress([address]) -> confirmed + uncommitted frontier
	d.RegisterMethod("ledger.getAccountInfoByAddress", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		var as *chain.AccountStore
		asRel := func() {}
		if b.AccountPool != nil {
			as, asRel = b.AccountPool.GetFrontierAccountStore(addr)
		}
		if as == nil {
			as = ms.GetAccountStore(addr)
		}
		defer asRel()

		id, err := as.Identifier()
		if err != nil {
			return nil, err
		}
		balMap, err := as.GetBalanceMap()
		if err != nil {
			return nil, err
		}
		tokCtx, err := newRPCVmContext(ms, types.TokenContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		infoMap := make(map[string]*RPCBalanceInfoEntry, len(balMap))
		for zts, bal := range balMap {
			var rpcTok *RPCToken
			if ti, tErr := token.GetTokenInfo(tokCtx, zts); tErr == nil && ti != nil {
				rpcTok = toRPCToken(ti)
			}
			infoMap[zts.String()] = &RPCBalanceInfoEntry{
				Token:   rpcTok,
				Balance: AmountJSON(bal),
			}
		}
		return RPCAccountInfo{
			Address:       addr.String(),
			AccountHeight: id.Height,
			BalanceInfo:   infoMap,
		}, nil
	})

	// 9. ledger.getUnreceivedBlocksByAddress([address, pageIndex, pageSize])
	//    Caps: pageSize <= 50, pageIndex*pageSize < 10,000!
	//    P7-03: excludes send hashes already received by uncommitted AccountPool blocks.
	d.RegisterMethod("ledger.getUnreceivedBlocksByAddress", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 3, 3)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		pageIndex, pageSize, err := decodePageParams(params, 1, MaxUnreceivedPageSize)
		if err != nil {
			return nil, err
		}
		if uint64(pageIndex)*uint64(pageSize) >= MaxUnreceivedOffset {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "pageIndex * pageSize must be < 10000"}
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		mbox := ms.GetAccountMailbox(addr)

		// Collect FromBlockHash of any uncommitted receive blocks for addr in AccountPool.
		var uncommittedReceived map[types.Hash]struct{}
		if b.AccountPool != nil {
			if uncommitted := b.AccountPool.GetUncommittedAccountBlocksByAddress(addr); len(uncommitted) > 0 {
				addRecv := func(h types.Hash) {
					if h == types.ZeroHash {
						return
					}
					if uncommittedReceived == nil {
						uncommittedReceived = make(map[types.Hash]struct{}, len(uncommitted))
					}
					uncommittedReceived[h] = struct{}{}
				}
				for _, u := range uncommitted {
					if u == nil {
						continue
					}
					addRecv(u.FromBlockHash)
					for _, d := range u.DescendantBlocks {
						if d != nil {
							addRecv(d.FromBlockHash)
						}
					}
				}
			}
		}

		// Count how many uncommitted receive hashes are still pending in mbox.
		var excludedCount uint64
		for h := range uncommittedReceived {
			pending, pErr := mbox.IsPending(h)
			if pErr != nil {
				return nil, pErr
			}
			if pending {
				excludedCount++
			}
		}

		var hashes []types.Hash
		var total uint64
		if excludedCount == 0 {
			hashes, total, err = mbox.GetPendingHashes(pageIndex, pageSize)
			if err != nil {
				return nil, err
			}
		} else {
			offset := uint64(pageIndex) * uint64(pageSize)
			if pageSize == 0 {
				_, rawTotal, pErr := mbox.GetPendingHashes(0, 0)
				if pErr != nil {
					return nil, pErr
				}
				if rawTotal > excludedCount {
					total = rawTotal - excludedCount
				}
			} else {
				needRaw := offset + uint64(pageSize) + excludedCount
				if needRaw > math.MaxUint32 {
					needRaw = math.MaxUint32
				}
				rawHashes, rawTotal, pErr := mbox.GetPendingHashes(0, uint32(needRaw))
				if pErr != nil {
					return nil, pErr
				}
				if rawTotal > excludedCount {
					total = rawTotal - excludedCount
				}
				var seen uint64
				end := offset + uint64(pageSize)
				hashes = make([]types.Hash, 0, min(int(pageSize), len(rawHashes)))
				for _, h := range rawHashes {
					if _, skip := uncommittedReceived[h]; skip {
						continue
					}
					if seen >= offset && seen < end {
						hashes = append(hashes, h)
					}
					seen++
					if seen >= end {
						break
					}
				}
			}
		}

		list := make([]*RPCAccountBlock, 0, len(hashes))
		for _, h := range hashes {
			blk, bErr := ms.GetAccountBlockByHash(h)
			if bErr == nil && blk != nil {
				list = append(list, ToRPCAccountBlock(blk, ms, b.params(), false))
			}
		}
		more := pageSize > 0 && (uint64(pageIndex)+1)*uint64(pageSize) < total
		return RPCAccountBlockList{
			List:  list,
			Count: int(total),
			More:  more,
		}, nil
	})

	// 10. ledger.getFrontierMomentum([]) -> canonical head
	d.RegisterMethod("ledger.getFrontierMomentum", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		m, err := ms.Frontier()
		if err != nil {
			return nil, err
		}
		return ToRPCMomentum(m), nil
	})

	// 11. ledger.getMomentumBeforeTime([timestamp: int64]) -> strictly < timestamp | null
	d.RegisterMethod("ledger.getMomentumBeforeTime", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		ts, err := decodeArg[int64](params, 0)
		if err != nil {
			return nil, err
		}
		// Guard <= 0 and Go time.Unix(ts, 0) int64 internal-epoch wraparound
		// (e.g. ts == math.MaxInt64 wraps below Unix epoch -> null, P7-19).
		if ts <= 0 || time.Unix(ts, 0).Before(time.Unix(0, 0)) {
			return nil, nil
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		m, err := ms.GetMomentumBeforeTime(uint64(ts))
		if err != nil {
			return nil, err
		}
		if m == nil || int64(m.TimestampUnix) >= ts {
			return nil, nil
		}
		return ToRPCMomentum(m), nil
	})

	// 12. ledger.getMomentumByHash([hash]) -> canonical only | null
	d.RegisterMethod("ledger.getMomentumByHash", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		h, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		m, err := ms.ByHash(h)
		if err != nil {
			return nil, err
		}
		if m == nil {
			return nil, nil
		}
		return ToRPCMomentum(m), nil
	})

	// 13. ledger.getMomentumsByHeight([height, count]) -> height>=1, count<=1024, ascending
	d.RegisterMethod("ledger.getMomentumsByHeight", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		height, err := decodeArg[uint64](params, 0)
		if err != nil {
			return nil, err
		}
		count, err := decodeArg[uint64](params, 1)
		if err != nil {
			return nil, err
		}
		if height < 1 {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "height must be >= 1"}
		}
		if count > MaxPageSize {
			return nil, &RPCError{Code: ErrCodeDefault, Message: fmt.Sprintf("count %d exceeds max %d", count, MaxPageSize)}
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		frontier, err := ms.Identifier()
		if err != nil {
			return nil, err
		}
		list := make([]*RPCMomentum, 0, min(count, 64))
		for i := uint64(0); i < count && height+i <= frontier.Height; i++ {
			m, err := ms.ByHeight(height + i)
			if err != nil {
				return nil, err
			}
			if m == nil {
				break
			}
			list = append(list, ToRPCMomentum(m))
		}
		return RPCMomentumList{
			List:  list,
			Count: int(frontier.Height),
		}, nil
	})

	// 14. ledger.getMomentumsByPage([pageIndex, pageSize]) -> newest-first, pageSize<=1024
	d.RegisterMethod("ledger.getMomentumsByPage", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		pageIndex, pageSize, err := decodePageParams(params, 0, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		frontier, err := ms.Identifier()
		if err != nil {
			return nil, err
		}
		totalH := frontier.Height
		if totalH == 0 || pageSize == 0 {
			return RPCMomentumList{List: []*RPCMomentum{}, Count: int(totalH)}, nil
		}
		offset := uint64(pageIndex) * uint64(pageSize)
		if offset >= totalH {
			return RPCMomentumList{List: []*RPCMomentum{}, Count: int(totalH)}, nil
		}
		top := totalH - offset
		list := make([]*RPCMomentum, 0, pageSize)
		for i := uint64(0); i < uint64(pageSize) && top > i; i++ {
			m, err := ms.ByHeight(top - i)
			if err != nil {
				return nil, err
			}
			if m == nil {
				break
			}
			list = append(list, ToRPCMomentum(m))
		}
		return RPCMomentumList{
			List:  list,
			Count: int(totalH),
		}, nil
	})

	// 15. ledger.getDetailedMomentumsByHeight([height, count])
	//     height>=1, count<=1024, 10,000,000 B cap with `more?: true` (omitempty when false!).
	d.RegisterMethod("ledger.getDetailedMomentumsByHeight", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		height, err := decodeArg[uint64](params, 0)
		if err != nil {
			return nil, err
		}
		count, err := decodeArg[uint64](params, 1)
		if err != nil {
			return nil, err
		}
		if height < 1 {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "height must be >= 1"}
		}
		if count > MaxPageSize {
			return nil, &RPCError{Code: ErrCodeDefault, Message: fmt.Sprintf("count %d exceeds max %d", count, MaxPageSize)}
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		frontier, err := ms.Identifier()
		if err != nil {
			return nil, err
		}
		list := make([]*RPCDetailedMomentum, 0, min(count, 64))
		usedBytes := 64 // envelope overhead
		more := false

		for i := uint64(0); i < count && height+i <= frontier.Height; i++ {
			m, err := ms.ByHeight(height + i)
			if err != nil {
				return nil, err
			}
			if m == nil {
				break
			}
			rawBlocks, err := protocol.LoadMomentumAccountBlocks(ms, m)
			if err != nil {
				return nil, err
			}
			rpcBlocks := make([]*RPCAccountBlock, 0, len(rawBlocks))
			for _, blk := range rawBlocks {
				rpcBlocks = append(rpcBlocks, ToRPCAccountBlock(blk, ms, b.params(), false))
			}
			dm := &RPCDetailedMomentum{
				Blocks:   rpcBlocks,
				Momentum: ToRPCMomentum(m),
			}
			enc, err := json.Marshal(dm)
			if err != nil {
				return nil, err
			}
			if usedBytes+len(enc)+1 > MaxDetailedMomentumResponseBytes {
				if len(list) == 0 {
					return nil, &RPCError{
						Code:    ErrCodeDefault,
						Message: "detailed momentum exceeds the response size limit",
					}
				}
				more = true
				break
			}
			list = append(list, dm)
			usedBytes += len(enc) + 1
		}
		return RPCDetailedMomentumList{
			List:  list,
			Count: int(frontier.Height),
			More:  more,
		}, nil
	})

	// 16. ledger.subscribe([stream, ...args]) -> WS ONLY (-32000 on HTTP; -32601 on unknown stream!)
	d.RegisterMethod("ledger.subscribe", func(ctx context.Context, raw json.RawMessage) (any, error) {
		wc, ok := wsConnFromContext(ctx)
		if !ok {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "notifications not supported on HTTP"}
		}
		if subs == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "subscriptions unavailable"}
		}
		params, err := decodeParams(raw, 1, 2)
		if err != nil {
			return nil, err
		}
		stream, err := decodeArg[string](params, 0)
		if err != nil {
			return nil, err
		}
		var addr types.Address
		switch stream {
		case SubStreamMomentums, SubStreamAllAccountBlocks:
			if len(params) != 1 {
				return nil, &RPCError{Code: ErrCodeInvalidParams, Message: "too many arguments, want at most 1"}
			}
		case SubStreamAccountBlocksByAddr, SubStreamUnreceivedBlocksAddr:
			if len(params) != 2 {
				return nil, &RPCError{Code: ErrCodeInvalidParams, Message: "too few arguments, want at least 2"}
			}
			addr, err = decodeAddressArg(params, 1)
			if err != nil {
				return nil, err
			}
		default:
			return nil, &RPCError{Code: ErrCodeMethodNotFound, Message: fmt.Sprintf("the subscription %s does not exist/is not available", stream)}
		}
		return subs.Subscribe(wc.id, stream, addr, wc.enqueueSub)
	})

	// 17. ledger.unsubscribe([id]) -> WS ONLY (-32000 on HTTP; -32000 if unknown!)
	d.RegisterMethod("ledger.unsubscribe", func(ctx context.Context, raw json.RawMessage) (any, error) {
		wc, ok := wsConnFromContext(ctx)
		if !ok {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "notifications not supported on HTTP"}
		}
		if subs == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "subscriptions unavailable"}
		}
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		id, err := decodeArg[string](params, 0)
		if err != nil {
			return nil, err
		}
		if !subs.Unsubscribe(wc.id, id) {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "subscription not found"}
		}
		return true, nil
	})
}
