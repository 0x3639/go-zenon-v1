package rpc

import (
	"context"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"slices"
	"strings"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/accelerator"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/htlc"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/liquidity"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/ptlc"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/swap"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func registerEmbeddedExtAPIs(d *Dispatcher, b *Backend, enabled map[string]bool) {
	if enabled["embedded.swap"] {
		registerEmbeddedSwapAPI(d, b)
	}
	if enabled["embedded.accelerator"] {
		registerEmbeddedAcceleratorAPI(d, b)
	}
	if enabled["embedded.htlc"] {
		registerEmbeddedHTLCAPI(d, b)
	}
	if enabled["embedded.ptlc"] {
		registerEmbeddedPTLCAPI(d, b)
	}
	if enabled["embedded.bridge"] {
		registerEmbeddedBridgeAPI(d, b)
	}
	if enabled["embedded.liquidity"] {
		registerEmbeddedLiquidityAPI(d, b)
	}
}

// -----------------------------------------------------------------------------
// 10. embedded.swap (3 Methods — decayed getAssetsByKeyIdHash!)
// -----------------------------------------------------------------------------

type rpcSwapAssetByKey struct {
	KeyIDHash string     `json:"keyIdHash"`
	Znn       AmountJSON `json:"znn"`
	Qsr       AmountJSON `json:"qsr"`
}

type rpcSwapAssetAmounts struct {
	Znn AmountJSON `json:"znn"`
	Qsr AmountJSON `json:"qsr"`
}

type rpcLegacyPillarEntry struct {
	KeyIDHash  string `json:"keyIdHash"`
	NumPillars int    `json:"numPillars"`
}

func registerEmbeddedSwapAPI(d *Dispatcher, b *Backend) {
	d.RegisterModule("embedded.swap")

	d.RegisterMethod("embedded.swap.getAssetsByKeyIdHash", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		keyIDHash, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.SwapContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		entry, err := swap.GetSwapEntry(vctx, keyIDHash)
		if errors.Is(err, vmerr.ErrDataNonExistent) || (err == nil && entry == nil) {
			return rpcSwapAssetByKey{
				KeyIDHash: keyIDHash.String(),
				Znn:       AmountJSON(common.ZeroUint256()),
				Qsr:       AmountJSON(common.ZeroUint256()),
			}, nil
		}
		if err != nil {
			return nil, err
		}
		var curEpoch uint64
		if f := vctx.FrontierMomentum(); f != nil {
			et := abi_common.NewEpochTickerFromParams(b.params())
			curEpoch = et.ToTickUnix(int64(f.TimestampUnix))
		}
		znnOut, qsrOut := swap.ApplyDecay(curEpoch, entry.Znn, entry.Qsr, b.params())
		return rpcSwapAssetByKey{
			KeyIDHash: keyIDHash.String(),
			Znn:       AmountJSON(znnOut),
			Qsr:       AmountJSON(qsrOut),
		}, nil
	})

	d.RegisterMethod("embedded.swap.getAssets", func(ctx context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.SwapContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		it, err := vctx.NewStorageIter(nil)
		if err != nil {
			return nil, err
		}
		defer it.Close()

		var curEpoch uint64
		if f := vctx.FrontierMomentum(); f != nil {
			et := abi_common.NewEpochTickerFromParams(b.params())
			curEpoch = et.ToTickUnix(int64(f.TimestampUnix))
		}
		out := make(map[string]rpcSwapAssetAmounts)
		for it.First(); it.Valid(); it.Next() {
			if ctx != nil && ctx.Err() != nil {
				return nil, ctx.Err()
			}
			// P7-08: AccountStore.NewStorageIter already strips [0x03]||addr||[0x04];
			// SwapEntry keys are bare 32-byte keyIdHash values (which may legitimately
			// begin with 0x04), so NEVER strip any leading byte from it.Key()!
			sub := it.Key()
			if len(sub) != types.HashSize {
				continue
			}
			var keyIDHash types.Hash
			copy(keyIDHash[:], sub)
			var se swap.SwapEntry
			if err := swap.ABI().UnpackVariable(&se, "swapEntry", it.Value()); err != nil {
				continue
			}
			znnOut, qsrOut := swap.ApplyDecay(curEpoch, se.Znn, se.Qsr, b.params())
			out[keyIDHash.String()] = rpcSwapAssetAmounts{
				Znn: AmountJSON(znnOut),
				Qsr: AmountJSON(qsrOut),
			}
		}
		if err := it.Error(); err != nil {
			return nil, err
		}
		return out, nil
	})

	d.RegisterMethod("embedded.swap.getLegacyPillars", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.PillarContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		it, err := vctx.NewStorageIter([]byte{pillar.PrefixLegacyPillarEntry})
		if err != nil {
			return nil, err
		}
		defer it.Close()

		out := make([]rpcLegacyPillarEntry, 0)
		for it.First(); it.Valid(); it.Next() {
			key := it.Key()
			if len(key) < types.HashSize {
				continue
			}
			var kh types.Hash
			copy(kh[:], key[len(key)-types.HashSize:])
			var lpe pillar.LegacyPillarEntry
			if err := pillar.ABI().UnpackVariable(&lpe, "LegacyPillarEntry", it.Value()); err != nil {
				continue
			}
			out = append(out, rpcLegacyPillarEntry{
				KeyIDHash:  kh.String(),
				NumPillars: int(lpe.PillarCount),
			})
		}
		if err := it.Error(); err != nil {
			return nil, err
		}
		return out, nil
	})
}

// -----------------------------------------------------------------------------
// 11. embedded.accelerator (5 Methods — "projectID" casing, -32000 on missing!)
// -----------------------------------------------------------------------------

type rpcVoteBreakdown struct {
	ID    string `json:"id"`
	Total uint32 `json:"total"`
	Yes   uint32 `json:"yes"`
	No    uint32 `json:"no"`
}

// rpcPhase enforces spec/08 §3.1–§3.2 exact casing override: "projectID" (capital ID!).
type rpcPhase struct {
	ID                string     `json:"id"`
	ProjectID         string     `json:"projectID"`
	Name              string     `json:"name"`
	Description       string     `json:"description"`
	URL               string     `json:"url"`
	ZnnFundsNeeded    AmountJSON `json:"znnFundsNeeded"`
	QsrFundsNeeded    AmountJSON `json:"qsrFundsNeeded"`
	CreationTimestamp int64      `json:"creationTimestamp"`
	AcceptedTimestamp int64      `json:"acceptedTimestamp"`
	Status            uint8      `json:"status"`
}

type rpcPhaseWithVotes struct {
	Phase rpcPhase         `json:"phase"`
	Votes rpcVoteBreakdown `json:"votes"`
}

type rpcProject struct {
	ID                  string              `json:"id"`
	Owner               string              `json:"owner"`
	Name                string              `json:"name"`
	Description         string              `json:"description"`
	URL                 string              `json:"url"`
	ZnnFundsNeeded      AmountJSON          `json:"znnFundsNeeded"`
	QsrFundsNeeded      AmountJSON          `json:"qsrFundsNeeded"`
	CreationTimestamp   int64               `json:"creationTimestamp"`
	LastUpdateTimestamp int64               `json:"lastUpdateTimestamp"`
	Status              uint8               `json:"status"`
	PhaseIDs            []string            `json:"phaseIds"`
	Votes               rpcVoteBreakdown    `json:"votes"`
	Phases              []rpcPhaseWithVotes `json:"phases"`
}

type rpcProjectList struct {
	Count int          `json:"count"`
	List  []rpcProject `json:"list"`
}

type rpcPillarVote struct {
	ID   string `json:"id"`
	Name string `json:"name"`
	Vote uint8  `json:"vote"`
}

func toRPCPhase(ph *accelerator.Phase) rpcPhase {
	return rpcPhase{
		ID:                ph.Id.String(),
		ProjectID:         ph.ProjectId.String(),
		Name:              ph.Name,
		Description:       ph.Description,
		URL:               ph.Url,
		ZnnFundsNeeded:    AmountJSON(ph.ZnnFundsNeeded),
		QsrFundsNeeded:    AmountJSON(ph.QsrFundsNeeded),
		CreationTimestamp: ph.CreationTimestamp,
		AcceptedTimestamp: ph.AcceptedTimestamp,
		Status:            ph.Status,
	}
}

func computeVoteBreakdown(vctx abi_common.VmContext, id types.Hash) (rpcVoteBreakdown, error) {
	prefix := abi_common.PillarVotePrefix(id)
	it, err := vctx.NewStorageIter(prefix[:])
	if err != nil {
		return rpcVoteBreakdown{}, err
	}
	defer it.Close()

	vb := rpcVoteBreakdown{ID: id.String()}
	for it.First(); it.Valid(); it.Next() {
		var pv abi_common.PillarVote
		if err := abi_common.CommonABI().UnpackVariable(&pv, "pillarVote", it.Value()); err != nil {
			continue
		}
		vb.Total++
		switch pv.Vote {
		case accelerator.VoteYes:
			vb.Yes++
		case accelerator.VoteNo:
			vb.No++
		}
	}
	if err := it.Error(); err != nil {
		return rpcVoteBreakdown{}, err
	}
	return vb, nil
}

func toRPCProject(vctx abi_common.VmContext, p *accelerator.Project) (rpcProject, error) {
	vb, err := computeVoteBreakdown(vctx, p.Id)
	if err != nil {
		return rpcProject{}, err
	}
	phaseIDs := make([]string, len(p.PhaseIds))
	phases := make([]rpcPhaseWithVotes, 0, len(p.PhaseIds))
	for i, pid := range p.PhaseIds {
		phaseIDs[i] = pid.String()
		if ph, pErr := accelerator.GetPhase(vctx, pid); pErr == nil && ph != nil {
			pvb, vbErr := computeVoteBreakdown(vctx, pid)
			if vbErr != nil {
				return rpcProject{}, vbErr
			}
			phases = append(phases, rpcPhaseWithVotes{
				Phase: toRPCPhase(ph),
				Votes: pvb,
			})
		}
	}
	return rpcProject{
		ID:                  p.Id.String(),
		Owner:               p.Owner.String(),
		Name:                p.Name,
		Description:         p.Description,
		URL:                 p.Url,
		ZnnFundsNeeded:      AmountJSON(p.ZnnFundsNeeded),
		QsrFundsNeeded:      AmountJSON(p.QsrFundsNeeded),
		CreationTimestamp:   p.CreationTimestamp,
		LastUpdateTimestamp: p.LastUpdateTimestamp,
		Status:              p.Status,
		PhaseIDs:            phaseIDs,
		Votes:               vb,
		Phases:              phases,
	}, nil
}

func registerEmbeddedAcceleratorAPI(d *Dispatcher, b *Backend) {
	d.RegisterModule("embedded.accelerator")

	d.RegisterMethod("embedded.accelerator.getAll", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 0, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.AcceleratorContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		projects, err := accelerator.ListProjects(vctx)
		if err != nil {
			return nil, err
		}
		all := make([]rpcProject, 0, len(projects))
		for _, p := range projects {
			rp, err := toRPCProject(vctx, p)
			if err != nil {
				return nil, err
			}
			all = append(all, rp)
		}
		slices.SortFunc(all, func(a, b rpcProject) int {
			if a.LastUpdateTimestamp != b.LastUpdateTimestamp {
				if a.LastUpdateTimestamp > b.LastUpdateTimestamp {
					return -1
				}
				return 1
			}
			return strings.Compare(a.ID, b.ID)
		})
		page, _ := paginateSlice(all, pIdx, pSize)
		return rpcProjectList{Count: len(all), List: page}, nil
	})

	d.RegisterMethod("embedded.accelerator.getProjectById", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		id, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.AcceleratorContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		proj, err := accelerator.GetProject(vctx, id)
		if err != nil {
			return nil, toRPCError(err)
		}
		if proj == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "project not found"}
		}
		return toRPCProject(vctx, proj)
	})

	d.RegisterMethod("embedded.accelerator.getPhaseById", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		id, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.AcceleratorContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		ph, err := accelerator.GetPhase(vctx, id)
		if err != nil {
			return nil, toRPCError(err)
		}
		if ph == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "phase not found"}
		}
		vb, err := computeVoteBreakdown(vctx, id)
		if err != nil {
			return nil, err
		}
		return rpcPhaseWithVotes{
			Phase: toRPCPhase(ph),
			Votes: vb,
		}, nil
	})

	d.RegisterMethod("embedded.accelerator.getVoteBreakdown", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		id, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.AcceleratorContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		return computeVoteBreakdown(vctx, id)
	})

	d.RegisterMethod("embedded.accelerator.getPillarVotes", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		name, err := decodeArg[string](params, 0)
		if err != nil {
			return nil, err
		}
		if len(name) > MaxPillarNameLen {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "pillar name exceeds 40 bytes"}
		}
		rawHashes, err := decodeArg[[]json.RawMessage](params, 1)
		if err != nil {
			return nil, err
		}
		if len(rawHashes) > MaxPillarVoteHashes {
			return nil, &RPCError{Code: ErrCodeDefault, Message: fmt.Sprintf("hashes count %d exceeds max %d", len(rawHashes), MaxPillarVoteHashes)}
		}
		hashes := make([]types.Hash, len(rawHashes))
		for i, rh := range rawHashes {
			if isJSONNull(rh) {
				hashes[i] = types.ZeroHash
				continue
			}
			var hs string
			if err := json.Unmarshal(rh, &hs); err != nil {
				return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 1: %s", sanitizeJSONErr(err))}
			}
			h, err := types.HexToHash(hs)
			if err != nil {
				return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 1: invalid hash at index %d: %v", i, err)}
			}
			hashes[i] = h
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.AcceleratorContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		out := make([]*rpcPillarVote, len(hashes))
		for i, id := range hashes {
			pv, err := abi_common.GetPillarVote(vctx, id, name)
			if errors.Is(err, vmerr.ErrDataNonExistent) {
				continue
			}
			if err != nil {
				return nil, err
			}
			if pv != nil {
				out[i] = &rpcPillarVote{
					ID:   pv.Id.String(),
					Name: pv.Name,
					Vote: pv.Vote,
				}
			}
		}
		return out, nil
	})
}

// -----------------------------------------------------------------------------
// 12. embedded.htlc (2 Methods — -32000 if absent, default true proxy status!)
// -----------------------------------------------------------------------------

type rpcHTLCInfo struct {
	ID             string     `json:"id"`
	TimeLocked     string     `json:"timeLocked"`
	HashLocked     string     `json:"hashLocked"`
	TokenStandard  string     `json:"tokenStandard"`
	Amount         AmountJSON `json:"amount"`
	ExpirationTime int64      `json:"expirationTime"`
	HashType       uint8      `json:"hashType"`
	KeyMaxSize     uint8      `json:"keyMaxSize"`
	HashLock       B64Bytes   `json:"hashLock"`
}

func registerEmbeddedHTLCAPI(d *Dispatcher, b *Backend) {
	d.RegisterModule("embedded.htlc")

	d.RegisterMethod("embedded.htlc.getById", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		id, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.HtlcContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		info, err := htlc.GetHtlcInfo(vctx, id)
		if err != nil {
			return nil, toRPCError(err)
		}
		if info == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "htlc entry not found"}
		}
		return rpcHTLCInfo{
			ID:             info.Id.String(),
			TimeLocked:     info.TimeLocked.String(),
			HashLocked:     info.HashLocked.String(),
			TokenStandard:  info.TokenStandard.String(),
			Amount:         AmountJSON(info.Amount),
			ExpirationTime: info.ExpirationTime,
			HashType:       info.HashType,
			KeyMaxSize:     info.KeyMaxSize,
			HashLock:       B64Bytes(info.HashLock),
		}, nil
	})

	d.RegisterMethod("embedded.htlc.getProxyUnlockStatus", func(_ context.Context, raw json.RawMessage) (any, error) {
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
		vctx, err := newRPCVmContext(ms, types.HtlcContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		return htlc.GetProxyUnlockStatus(vctx, addr)
	})
}

// -----------------------------------------------------------------------------
// 13. embedded.ptlc (2 Methods — -32000 if absent!)
// -----------------------------------------------------------------------------

type rpcPTLCInfo struct {
	ID             string     `json:"id"`
	TimeLocked     string     `json:"timeLocked"`
	TokenStandard  string     `json:"tokenStandard"`
	Amount         AmountJSON `json:"amount"`
	ExpirationTime int64      `json:"expirationTime"`
	PointType      uint8      `json:"pointType"`
	PointLock      B64Bytes   `json:"pointLock"`
	Destination    string     `json:"destination"`
}

type rpcPTLCReclaimLock struct {
	ID        string   `json:"id"`
	PointType uint8    `json:"pointType"`
	PointLock B64Bytes `json:"pointLock"`
}

func registerEmbeddedPTLCAPI(d *Dispatcher, b *Backend) {
	d.RegisterModule("embedded.ptlc")

	d.RegisterMethod("embedded.ptlc.getById", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		id, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.PtlcContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		info, err := ptlc.GetPtlcInfo(vctx, id)
		if err != nil {
			return nil, toRPCError(err)
		}
		if info == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "ptlc entry not found"}
		}
		return rpcPTLCInfo{
			ID:             info.Id.String(),
			TimeLocked:     info.TimeLocked.String(),
			TokenStandard:  info.TokenStandard.String(),
			Amount:         AmountJSON(info.Amount),
			ExpirationTime: info.ExpirationTime,
			PointType:      info.PointType,
			PointLock:      B64Bytes(info.PointLock),
			Destination:    info.Destination.String(),
		}, nil
	})

	d.RegisterMethod("embedded.ptlc.getReclaimLockById", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		id, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.PtlcContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		rl, ok, err := ptlc.GetPtlcReclaimLock(vctx, id)
		if err != nil {
			return nil, toRPCError(err)
		}
		if !ok || rl == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "ptlc reclaim lock not found"}
		}
		return rpcPTLCReclaimLock{
			ID:        rl.Id.String(),
			PointType: rl.PointType,
			PointLock: B64Bytes(rl.PointLock),
		}, nil
	})
}

// -----------------------------------------------------------------------------
// Shared SecurityInfo & TimeChallengesInfo (PascalCase!) for Bridge & Liquidity
// -----------------------------------------------------------------------------

type rpcSecurityInfo struct {
	Guardians          []string `json:"guardians"`
	GuardiansVotes     []string `json:"guardiansVotes"`
	AdministratorDelay uint64   `json:"administratorDelay"`
	SoftDelay          uint64   `json:"softDelay"`
}

// RPCTimeChallengeList wraps PascalCase TimeChallengeInfo items in
// {"count": len, "list": [...]} for Bridge and Liquidity getTimeChallengesInfo (P7-10).
type RPCTimeChallengeList struct {
	Count int                    `json:"count"`
	List  []RPCTimeChallengeInfo `json:"list"`
}

func querySecurityInfo(b *Backend, contractAddr types.Address) (rpcSecurityInfo, error) {
	ms, rel, err := requireMomentumStore(b)
	if err != nil {
		return rpcSecurityInfo{}, err
	}
	defer rel()
	vctx, err := newRPCVmContext(ms, contractAddr, b.params(), b.Consensus)
	if err != nil {
		return rpcSecurityInfo{}, err
	}
	si, err := abi_common.GetSecurityInfo(vctx)
	if err != nil {
		return rpcSecurityInfo{}, err
	}
	guardians := make([]string, len(si.Guardians))
	for i, g := range si.Guardians {
		guardians[i] = g.String()
	}
	votes := make([]string, len(si.GuardiansVotes))
	for i, v := range si.GuardiansVotes {
		votes[i] = v.String()
	}
	return rpcSecurityInfo{
		Guardians:          guardians,
		GuardiansVotes:     votes,
		AdministratorDelay: si.AdministratorDelay,
		SoftDelay:          si.SoftDelay,
	}, nil
}

// queryTimeChallengesInfo returns {"count": len, "list": [...]} with PascalCase
// RPCTimeChallengeInfo entries (P7-10, spec/08 §3.1–§3.2)!
func queryTimeChallengesInfo(b *Backend, contractAddr types.Address) (RPCTimeChallengeList, error) {
	ms, rel, err := requireMomentumStore(b)
	if err != nil {
		return RPCTimeChallengeList{}, err
	}
	defer rel()
	vctx, err := newRPCVmContext(ms, contractAddr, b.params(), b.Consensus)
	if err != nil {
		return RPCTimeChallengeList{}, err
	}
	it, err := vctx.NewStorageIter([]byte{abi_common.PrefixTimeChallengeInfo})
	if err != nil {
		return RPCTimeChallengeList{}, err
	}
	defer it.Close()

	out := make([]RPCTimeChallengeInfo, 0)
	for it.First(); it.Valid(); it.Next() {
		var tc abi_common.TimeChallengeInfo
		if err := abi_common.CommonABI().UnpackVariable(&tc, "timeChallengeInfo", it.Value()); err != nil {
			continue
		}
		out = append(out, RPCTimeChallengeInfo{
			MethodName:           tc.MethodName,
			ParamsHash:           tc.ParamsHash.String(),
			ChallengeStartHeight: tc.ChallengeStartHeight,
		})
	}
	if err := it.Error(); err != nil {
		return RPCTimeChallengeList{}, err
	}
	return RPCTimeChallengeList{
		Count: len(out),
		List:  out,
	}, nil
}

// -----------------------------------------------------------------------------
// 14. embedded.bridge (15 Methods)
// -----------------------------------------------------------------------------

type rpcBridgeInfo struct {
	Administrator              string `json:"administrator"`
	CompressedTssECDSAPubKey   string `json:"compressedTssECDSAPubKey"`
	DecompressedTssECDSAPubKey string `json:"decompressedTssECDSAPubKey"`
	AllowKeyGen                bool   `json:"allowKeyGen"`
	Halted                     bool   `json:"halted"`
	UnhaltedAt                 uint64 `json:"unhaltedAt"`
	UnhaltDurationInMomentums  uint64 `json:"unhaltDurationInMomentums"`
	TssNonce                   uint64 `json:"tssNonce"`
	Metadata                   string `json:"metadata"`
}

type rpcOrchestratorInfo struct {
	WindowSize              uint64 `json:"windowSize"`
	KeyGenThreshold         uint32 `json:"keyGenThreshold"`
	ConfirmationsToFinality uint32 `json:"confirmationsToFinality"`
	EstimatedMomentumTime   uint32 `json:"estimatedMomentumTime"`
	AllowKeyGenHeight       uint64 `json:"allowKeyGenHeight"`
}

type rpcTokenPair struct {
	TokenStandard string     `json:"tokenStandard"`
	TokenAddress  string     `json:"tokenAddress"`
	Bridgeable    bool       `json:"bridgeable"`
	Redeemable    bool       `json:"redeemable"`
	Owned         bool       `json:"owned"`
	MinAmount     AmountJSON `json:"minAmount"`
	FeePercentage uint32     `json:"feePercentage"`
	RedeemDelay   uint32     `json:"redeemDelay"`
	Metadata      string     `json:"metadata"`
}

// rpcNetworkInfo keeps TokenPairs as nil (JSON null) when network is unknown (spec/08 §3.2)!
type rpcNetworkInfo struct {
	NetworkClass    uint32         `json:"networkClass"`
	ChainID         uint32         `json:"chainId"`
	Name            string         `json:"name"`
	ContractAddress string         `json:"contractAddress"`
	Metadata        string         `json:"metadata"`
	TokenPairs      []rpcTokenPair `json:"tokenPairs"`
}

type rpcNetworkInfoList struct {
	Count int              `json:"count"`
	List  []rpcNetworkInfo `json:"list"`
}

type rpcWrapTokenRequest struct {
	NetworkClass           uint32     `json:"networkClass"`
	ChainID                uint32     `json:"chainId"`
	ID                     string     `json:"id"`
	ToAddress              string     `json:"toAddress"`
	TokenStandard          string     `json:"tokenStandard"`
	TokenAddress           string     `json:"tokenAddress"`
	Amount                 AmountJSON `json:"amount"`
	Fee                    AmountJSON `json:"fee"`
	Signature              string     `json:"signature"`
	CreationMomentumHeight uint64     `json:"creationMomentumHeight"`
}

type rpcWrapTokenRequestList struct {
	Count int                   `json:"count"`
	List  []rpcWrapTokenRequest `json:"list"`
}

type rpcUnwrapTokenRequest struct {
	RegistrationMomentumHeight uint64     `json:"registrationMomentumHeight"`
	NetworkClass               uint32     `json:"networkClass"`
	ChainID                    uint32     `json:"chainId"`
	TransactionHash            string     `json:"transactionHash"`
	LogIndex                   uint32     `json:"logIndex"`
	ToAddress                  string     `json:"toAddress"`
	TokenAddress               string     `json:"tokenAddress"`
	TokenStandard              string     `json:"tokenStandard"`
	Amount                     AmountJSON `json:"amount"`
	Signature                  string     `json:"signature"`
	Redeemed                   uint8      `json:"redeemed"`
	Revoked                    uint8      `json:"revoked"`
}

type rpcUnwrapTokenRequestList struct {
	Count int                     `json:"count"`
	List  []rpcUnwrapTokenRequest `json:"list"`
}

type rpcFeeTokenPair struct {
	TokenStandard  string     `json:"tokenStandard"`
	AccumulatedFee AmountJSON `json:"accumulatedFee"`
}

func toRPCNetworkInfo(ni *bridge.NetworkInfo) rpcNetworkInfo {
	pairs := make([]rpcTokenPair, len(ni.TokenPairs))
	for i, tp := range ni.TokenPairs {
		pairs[i] = rpcTokenPair{
			TokenStandard: tp.TokenStandard.String(),
			TokenAddress:  tp.TokenAddress,
			Bridgeable:    tp.Bridgeable,
			Redeemable:    tp.Redeemable,
			Owned:         tp.Owned,
			MinAmount:     AmountJSON(tp.MinAmount),
			FeePercentage: tp.FeePercentage,
			RedeemDelay:   tp.RedeemDelay,
			Metadata:      tp.Metadata,
		}
	}
	return rpcNetworkInfo{
		NetworkClass:    ni.NetworkClass,
		ChainID:         ni.Id,
		Name:            ni.Name,
		ContractAddress: ni.ContractAddress,
		Metadata:        ni.Metadata,
		TokenPairs:      pairs,
	}
}

func toRPCWrapRequest(w *bridge.WrapTokenRequest) rpcWrapTokenRequest {
	return rpcWrapTokenRequest{
		NetworkClass:           w.NetworkClass,
		ChainID:                w.ChainId,
		ID:                     w.Id.String(),
		ToAddress:              w.ToAddress,
		TokenStandard:          w.TokenStandard.String(),
		TokenAddress:           w.TokenAddress,
		Amount:                 AmountJSON(w.Amount),
		Fee:                    AmountJSON(w.Fee),
		Signature:              w.Signature,
		CreationMomentumHeight: w.CreationMomentumHeight,
	}
}

func toRPCUnwrapRequest(u *bridge.UnwrapTokenRequest) rpcUnwrapTokenRequest {
	return rpcUnwrapTokenRequest{
		RegistrationMomentumHeight: u.RegistrationMomentumHeight,
		NetworkClass:               u.NetworkClass,
		ChainID:                    u.ChainId,
		TransactionHash:            u.TransactionHash.String(),
		LogIndex:                   u.LogIndex,
		ToAddress:                  u.ToAddress.String(),
		TokenAddress:               u.TokenAddress,
		TokenStandard:              u.TokenStandard.String(),
		Amount:                     AmountJSON(u.Amount),
		Signature:                  u.Signature,
		Redeemed:                   u.Redeemed,
		Revoked:                    u.Revoked,
	}
}

func listAllBridgeNetworks(vctx abi_common.VmContext) ([]rpcNetworkInfo, error) {
	it, err := vctx.NewStorageIter([]byte{bridge.PrefixNetworkInfo})
	if err != nil {
		return nil, err
	}
	defer it.Close()

	var all []rpcNetworkInfo
	for it.First(); it.Valid(); it.Next() {
		sub := it.Key()
		if len(sub) < 9 || sub[0] != bridge.PrefixNetworkInfo {
			continue
		}
		netClass := binary.BigEndian.Uint32(sub[1:5])
		chainID := binary.BigEndian.Uint32(sub[5:9])
		if ni, err := bridge.GetNetworkInfo(vctx, netClass, chainID); err == nil && ni != nil {
			all = append(all, toRPCNetworkInfo(ni))
		}
	}
	if err := it.Error(); err != nil {
		return nil, err
	}
	return all, nil
}

func listAllUnwrapRequests(vctx abi_common.VmContext) ([]rpcUnwrapTokenRequest, error) {
	it, err := vctx.NewStorageIter([]byte{bridge.PrefixUnwrapRequest})
	if err != nil {
		return nil, err
	}
	defer it.Close()

	var all []rpcUnwrapTokenRequest
	for it.First(); it.Valid(); it.Next() {
		sub := it.Key()
		if len(sub) < 1+types.HashSize+4 || sub[0] != bridge.PrefixUnwrapRequest {
			continue
		}
		val := it.Value()
		if len(val) == 0 {
			continue
		}
		var txHash types.Hash
		copy(txHash[:], sub[1:1+types.HashSize])
		logIdx := binary.BigEndian.Uint32(sub[1+types.HashSize : 1+types.HashSize+4])
		req := &bridge.UnwrapTokenRequest{
			TransactionHash: txHash,
			LogIndex:        logIdx,
		}
		if err := bridge.ABI().UnpackVariable(req, "unwrapRequest", val); err == nil {
			all = append(all, toRPCUnwrapRequest(req))
		}
	}
	if err := it.Error(); err != nil {
		return nil, err
	}
	// Newest registration height first.
	slices.SortFunc(all, func(a, b rpcUnwrapTokenRequest) int {
		if a.RegistrationMomentumHeight > b.RegistrationMomentumHeight {
			return -1
		}
		if a.RegistrationMomentumHeight < b.RegistrationMomentumHeight {
			return 1
		}
		if a.TransactionHash != b.TransactionHash {
			if a.TransactionHash < b.TransactionHash {
				return -1
			}
			return 1
		}
		if a.LogIndex < b.LogIndex {
			return -1
		}
		if a.LogIndex > b.LogIndex {
			return 1
		}
		return 0
	})
	return all, nil
}

func registerEmbeddedBridgeAPI(d *Dispatcher, b *Backend) {
	d.RegisterModule("embedded.bridge")

	// 1. embedded.bridge.getBridgeInfo([])
	d.RegisterMethod("embedded.bridge.getBridgeInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		bi, err := bridge.GetBridgeInfo(vctx)
		if err != nil {
			return nil, err
		}
		return rpcBridgeInfo{
			Administrator:              bi.Administrator.String(),
			CompressedTssECDSAPubKey:   bi.CompressedTssECDSAPubKey,
			DecompressedTssECDSAPubKey: bi.DecompressedTssECDSAPubKey,
			AllowKeyGen:                bi.AllowKeyGen,
			Halted:                     bi.Halted,
			UnhaltedAt:                 bi.UnhaltedAt,
			UnhaltDurationInMomentums:  bi.UnhaltDurationInMomentums,
			TssNonce:                   bi.TssNonce,
			Metadata:                   bi.Metadata,
		}, nil
	})

	// 2. embedded.bridge.getSecurityInfo([])
	d.RegisterMethod("embedded.bridge.getSecurityInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		return querySecurityInfo(b, types.BridgeContract)
	})

	// 3. embedded.bridge.getOrchestratorInfo([])
	d.RegisterMethod("embedded.bridge.getOrchestratorInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		oi, err := bridge.GetOrchestratorInfo(vctx)
		if err != nil {
			return nil, err
		}
		return rpcOrchestratorInfo{
			WindowSize:              oi.WindowSize,
			KeyGenThreshold:         oi.KeyGenThreshold,
			ConfirmationsToFinality: oi.ConfirmationsToFinality,
			EstimatedMomentumTime:   oi.EstimatedMomentumTime,
			AllowKeyGenHeight:       oi.AllowKeyGenHeight,
		}, nil
	})

	// 4. embedded.bridge.getTimeChallengesInfo([]) -> PascalCase!
	d.RegisterMethod("embedded.bridge.getTimeChallengesInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		return queryTimeChallengesInfo(b, types.BridgeContract)
	})

	// 5. embedded.bridge.getNetworkInfo([class, chainId]) -> tokenPairs: null if unknown!
	d.RegisterMethod("embedded.bridge.getNetworkInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		netClass, err := decodeArg[uint32](params, 0)
		if err != nil {
			return nil, err
		}
		chainID, err := decodeArg[uint32](params, 1)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		ni, err := bridge.GetNetworkInfo(vctx, netClass, chainID)
		if err != nil || ni == nil {
			// Spec/08 §3.2 & P7-31: absent network emits zero networkClass/chainId,
			// metadata "{}", and tokenPairs: null!
			return rpcNetworkInfo{
				NetworkClass: 0,
				ChainID:      0,
				Metadata:     "{}",
				TokenPairs:   nil,
			}, nil
		}
		return toRPCNetworkInfo(ni), nil
	})

	// 6. embedded.bridge.getAllNetworks([pIdx, pSize<=1024])
	d.RegisterMethod("embedded.bridge.getAllNetworks", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 0, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		all, err := listAllBridgeNetworks(vctx)
		if err != nil {
			return nil, err
		}
		page, _ := paginateSlice(all, pIdx, pSize)
		return rpcNetworkInfoList{Count: len(all), List: page}, nil
	})

	// 7. embedded.bridge.getWrapTokenRequestById([id])
	d.RegisterMethod("embedded.bridge.getWrapTokenRequestById", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		id, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		req, err := bridge.GetWrapTokenRequestById(vctx, id)
		if err != nil {
			return nil, toRPCError(err)
		}
		if req == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "wrap token request not found"}
		}
		return toRPCWrapRequest(req), nil
	})

	// 8. embedded.bridge.getAllWrapTokenRequests([pIdx, pSize])
	d.RegisterMethod("embedded.bridge.getAllWrapTokenRequests", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 0, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		reqs, err := bridge.ListWrapTokenRequests(vctx)
		if err != nil {
			return nil, err
		}
		all := make([]rpcWrapTokenRequest, 0, len(reqs))
		for _, r := range reqs {
			all = append(all, toRPCWrapRequest(r))
		}
		page, _ := paginateSlice(all, pIdx, pSize)
		return rpcWrapTokenRequestList{Count: len(all), List: page}, nil
	})

	// 9. embedded.bridge.getAllWrapTokenRequestsByToAddress([toAddr, pIdx, pSize])
	d.RegisterMethod("embedded.bridge.getAllWrapTokenRequestsByToAddress", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 3, 3)
		if err != nil {
			return nil, err
		}
		toAddr, err := decodeArg[string](params, 0)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 1, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		reqs, err := bridge.ListWrapTokenRequests(vctx)
		if err != nil {
			return nil, err
		}
		var filtered []rpcWrapTokenRequest
		for _, r := range reqs {
			if r.ToAddress == toAddr {
				filtered = append(filtered, toRPCWrapRequest(r))
			}
		}
		page, _ := paginateSlice(filtered, pIdx, pSize)
		return rpcWrapTokenRequestList{Count: len(filtered), List: page}, nil
	})

	// 10. embedded.bridge.getAllWrapTokenRequestsByToAddressNetworkClassAndChainId([toAddr, class, chainId, pIdx, pSize])
	d.RegisterMethod("embedded.bridge.getAllWrapTokenRequestsByToAddressNetworkClassAndChainId", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 5, 5)
		if err != nil {
			return nil, err
		}
		toAddr, err := decodeArg[string](params, 0)
		if err != nil {
			return nil, err
		}
		netClass, err := decodeArg[uint32](params, 1)
		if err != nil {
			return nil, err
		}
		chainID, err := decodeArg[uint32](params, 2)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 3, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		reqs, err := bridge.ListWrapTokenRequests(vctx)
		if err != nil {
			return nil, err
		}
		var filtered []rpcWrapTokenRequest
		for _, r := range reqs {
			if r.ToAddress == toAddr && r.NetworkClass == netClass && r.ChainId == chainID {
				filtered = append(filtered, toRPCWrapRequest(r))
			}
		}
		page, _ := paginateSlice(filtered, pIdx, pSize)
		return rpcWrapTokenRequestList{Count: len(filtered), List: page}, nil
	})

	// 11. embedded.bridge.getAllUnsignedWrapTokenRequests([pIdx, pSize]) -> OLDEST-FIRST (spec/08 §3.2)!
	d.RegisterMethod("embedded.bridge.getAllUnsignedWrapTokenRequests", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 0, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		reqs, err := bridge.ListWrapTokenRequests(vctx)
		if err != nil {
			return nil, err
		}
		var unsigned []rpcWrapTokenRequest
		for _, r := range reqs {
			if r.Signature == "" {
				unsigned = append(unsigned, toRPCWrapRequest(r))
			}
		}
		// Mandatory spec/08 §3.2 order: OLDEST-FIRST (ascending CreationMomentumHeight)!
		slices.SortFunc(unsigned, func(a, b rpcWrapTokenRequest) int {
			if a.CreationMomentumHeight < b.CreationMomentumHeight {
				return -1
			}
			if a.CreationMomentumHeight > b.CreationMomentumHeight {
				return 1
			}
			if a.ID < b.ID {
				return -1
			}
			if a.ID > b.ID {
				return 1
			}
			return 0
		})
		page, _ := paginateSlice(unsigned, pIdx, pSize)
		return rpcWrapTokenRequestList{Count: len(unsigned), List: page}, nil
	})

	// 12. embedded.bridge.getUnwrapTokenRequestByHashAndLog([txHash, logIdx])
	d.RegisterMethod("embedded.bridge.getUnwrapTokenRequestByHashAndLog", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		txHash, err := decodeHashArg(params, 0)
		if err != nil {
			return nil, err
		}
		logIdx, err := decodeArg[uint32](params, 1)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		req, err := bridge.GetUnwrapTokenRequest(vctx, txHash, logIdx)
		if err != nil {
			return nil, toRPCError(err)
		}
		if req == nil {
			return nil, &RPCError{Code: ErrCodeDefault, Message: "unwrap token request not found"}
		}
		return toRPCUnwrapRequest(req), nil
	})

	// 13. embedded.bridge.getAllUnwrapTokenRequests([pIdx, pSize])
	d.RegisterMethod("embedded.bridge.getAllUnwrapTokenRequests", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 2, 2)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 0, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		all, err := listAllUnwrapRequests(vctx)
		if err != nil {
			return nil, err
		}
		page, _ := paginateSlice(all, pIdx, pSize)
		return rpcUnwrapTokenRequestList{Count: len(all), List: page}, nil
	})

	// 14. embedded.bridge.getAllUnwrapTokenRequestsByToAddress([toAddr, pIdx, pSize])
	//     P7-32: non-address string ("", "nonsense") returns empty list {"count":0,"list":[]}.
	d.RegisterMethod("embedded.bridge.getAllUnwrapTokenRequestsByToAddress", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 3, 3)
		if err != nil {
			return nil, err
		}
		toAddrStr, err := decodeArg[string](params, 0)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 1, MaxPageSize)
		if err != nil {
			return nil, err
		}
		if toAddrStr == "" {
			return rpcUnwrapTokenRequestList{Count: 0, List: []rpcUnwrapTokenRequest{}}, nil
		}
		toAddr, parseErr := types.ParseAddress(toAddrStr)
		if parseErr != nil {
			return rpcUnwrapTokenRequestList{Count: 0, List: []rpcUnwrapTokenRequest{}}, nil
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		all, err := listAllUnwrapRequests(vctx)
		if err != nil {
			return nil, err
		}
		target := toAddr.String()
		var filtered []rpcUnwrapTokenRequest
		for _, r := range all {
			if r.ToAddress == target {
				filtered = append(filtered, r)
			}
		}
		page, _ := paginateSlice(filtered, pIdx, pSize)
		return rpcUnwrapTokenRequestList{Count: len(filtered), List: page}, nil
	})

	// 15. embedded.bridge.getFeeTokenPair([zts]) -> {"tokenStandard","accumulatedFee"}
	d.RegisterMethod("embedded.bridge.getFeeTokenPair", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		zts, err := decodeZTSArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.BridgeContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		ftp, err := bridge.GetFeeTokenPair(vctx, zts)
		if errors.Is(err, vmerr.ErrDataNonExistent) || (err == nil && ftp == nil) {
			return rpcFeeTokenPair{
				TokenStandard:  zts.String(),
				AccumulatedFee: AmountJSON(common.ZeroUint256()),
			}, nil
		}
		if err != nil {
			return nil, err
		}
		return rpcFeeTokenPair{
			TokenStandard:  ftp.TokenStandard.String(),
			AccumulatedFee: AmountJSON(ftp.AccumulatedFee),
		}, nil
	})
}

// -----------------------------------------------------------------------------
// 15. embedded.liquidity (6 Methods — empty tokenTuples: []!)
// -----------------------------------------------------------------------------

type rpcTokenTuple struct {
	TokenStandard string     `json:"tokenStandard"`
	ZnnPercentage uint32     `json:"znnPercentage"`
	QsrPercentage uint32     `json:"qsrPercentage"`
	MinAmount     AmountJSON `json:"minAmount"`
}

// rpcLiquidityInfo emits TokenTuples as [] (non-null empty array) when empty (P7-19).
type rpcLiquidityInfo struct {
	Administrator string          `json:"administrator"`
	IsHalted      bool            `json:"isHalted"`
	ZnnReward     AmountJSON      `json:"znnReward"`
	QsrReward     AmountJSON      `json:"qsrReward"`
	TokenTuples   []rpcTokenTuple `json:"tokenTuples"`
}

type rpcLiquidityStakeEntry struct {
	Amount              AmountJSON `json:"amount"`
	TokenStandard       string     `json:"tokenStandard"`
	WeightedAmount      AmountJSON `json:"weightedAmount"`
	StartTimestamp      int64      `json:"startTimestamp"`
	ExpirationTimestamp int64      `json:"expirationTimestamp"`
	Address             string     `json:"address"`
	ID                  string     `json:"id"`
}

type rpcLiquidityStakeEntryList struct {
	TotalAmount         AmountJSON               `json:"totalAmount"`
	TotalWeightedAmount AmountJSON               `json:"totalWeightedAmount"`
	Count               int                      `json:"count"`
	List                []rpcLiquidityStakeEntry `json:"list"`
}

func registerEmbeddedLiquidityAPI(d *Dispatcher, b *Backend) {
	d.RegisterModule("embedded.liquidity")

	// 1. embedded.liquidity.getLiquidityInfo([]) -> empty tokenTuples: [] (P7-19)!
	d.RegisterMethod("embedded.liquidity.getLiquidityInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.LiquidityContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		li, err := liquidity.GetLiquidityInfo(vctx)
		if err != nil {
			return nil, err
		}
		tuples := make([]rpcTokenTuple, len(li.TokenTuples))
		for i, tt := range li.TokenTuples {
			tuples[i] = rpcTokenTuple{
				TokenStandard: tt.TokenStandard,
				ZnnPercentage: tt.ZnnPercentage,
				QsrPercentage: tt.QsrPercentage,
				MinAmount:     AmountJSON(tt.MinAmount),
			}
		}
		return rpcLiquidityInfo{
			Administrator: li.Administrator.String(),
			IsHalted:      li.IsHalted,
			ZnnReward:     AmountJSON(li.ZnnReward),
			QsrReward:     AmountJSON(li.QsrReward),
			TokenTuples:   tuples,
		}, nil
	})

	// 2. embedded.liquidity.getSecurityInfo([])
	d.RegisterMethod("embedded.liquidity.getSecurityInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		return querySecurityInfo(b, types.LiquidityContract)
	})

	// 3. embedded.liquidity.getLiquidityStakeEntriesByAddress([addr, pIdx, pSize<=1024])
	d.RegisterMethod("embedded.liquidity.getLiquidityStakeEntriesByAddress", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 3, 3)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 1, MaxPageSize)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()
		vctx, err := newRPCVmContext(ms, types.LiquidityContract, b.params(), b.Consensus)
		if err != nil {
			return nil, err
		}
		entries, err := liquidity.ListLiquidityStakeEntriesByAddress(vctx, addr)
		if err != nil {
			return nil, err
		}
		totalAmt := common.ZeroUint256()
		totalWeighted := common.ZeroUint256()
		var filtered []rpcLiquidityStakeEntry
		for _, e := range entries {
			if e == nil || e.StakeAddress != addr || e.RevokeTime != 0 {
				continue
			}
			totalAmt, _ = totalAmt.Add(e.Amount)
			totalWeighted, _ = totalWeighted.Add(e.WeightedAmount)
			filtered = append(filtered, rpcLiquidityStakeEntry{
				Amount:              AmountJSON(e.Amount),
				TokenStandard:       e.TokenStandard.String(),
				WeightedAmount:      AmountJSON(e.WeightedAmount),
				StartTimestamp:      e.StartTime,
				ExpirationTimestamp: e.ExpirationTime,
				Address:             e.StakeAddress.String(),
				ID:                  e.Id.String(),
			})
		}
		page, _ := paginateSlice(filtered, pIdx, pSize)
		return rpcLiquidityStakeEntryList{
			TotalAmount:         AmountJSON(totalAmt),
			TotalWeightedAmount: AmountJSON(totalWeighted),
			Count:               len(filtered),
			List:                page,
		}, nil
	})

	// 4. embedded.liquidity.getUncollectedReward([addr])
	d.RegisterMethod("embedded.liquidity.getUncollectedReward", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		return queryUncollectedReward(b, types.LiquidityContract, addr)
	})

	// 5. embedded.liquidity.getFrontierRewardByPage([addr, pIdx, pSize<=1024])
	d.RegisterMethod("embedded.liquidity.getFrontierRewardByPage", func(ctx context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 3, 3)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		pIdx, pSize, err := decodePageParams(params, 1, MaxPageSize)
		if err != nil {
			return nil, err
		}
		return queryRewardHistoryByPage(ctx, b, types.LiquidityContract, addr, pIdx, pSize)
	})

	// 6. embedded.liquidity.getTimeChallengesInfo([]) -> {"count", "list"} with PascalCase items!
	d.RegisterMethod("embedded.liquidity.getTimeChallengesInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		return queryTimeChallengesInfo(b, types.LiquidityContract)
	})
}
