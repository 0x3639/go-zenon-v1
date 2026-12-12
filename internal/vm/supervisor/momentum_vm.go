package supervisor

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// ApplyMomentumOptions controls header, block, ChangesHash, and consensus seal
// verification during MomentumVM.ApplyMomentum.
type ApplyMomentumOptions struct {
	// NowUnix is the local wall-clock Unix timestamp (seconds) passed to
	// verifier.VerifyMomentum when !SkipHeaderVerify and NowUnix > 0.
	NowUnix uint64
	// SealVerifier validates the momentum hash, Ed25519 signature and producer
	// / consensus seal via verifier.VerifyMomentumTransaction after ChangesHash
	// matches. When nil, ApplyMomentum performs NONE of those checks: that is
	// correct only for callers that build or re-execute momentums they already
	// trust (Pillar candidate synthesis with BuildChangesHash, ReorgManager
	// canonical restore). Every import of peer-supplied momentums goes through
	// pipeline.New / protocol.NewReorgManager, which refuse a nil SealVerifier
	// unless explicitly opted out for tests
	// (InsecureSkipSealVerificationForTesting).
	SealVerifier engine.SealVerifier
	// StoreLoader resolves historical canonical MomentumStores when ChainCache is nil.
	StoreLoader verifier.MomentumStoreLoader
	// Preverified carries optional Stage-2 stateless crypto verdicts.
	Preverified *verifier.PreverifiedMomentum
	// SkipHeaderVerify skips verifier.VerifyMomentum (e.g. caller already ran it).
	SkipHeaderVerify bool
	// SkipBlockVerify skips verifier.VerifyAccountBlock / VerifyAccountBlockTransaction
	// for individual blocks in detailed.AccountBlocks.
	SkipBlockVerify bool
	// BuildChangesHash writes the computed Momentum.ChangesHash (and Momentum v3
	// smt-v1 StateRoot when SporkBitStateRoot is active) onto the returned
	// transaction's Momentum copy instead of rejecting a mismatch against
	// detailed.Momentum.ChangesHash / StateRoot (used by Pillar candidate synthesis).
	BuildChangesHash bool
	// SMTStagingSession optionally supplies an in-memory multi-momentum smt-v1
	// staging session (used by Pipeline Stage-4 coalesced batches).
	SMTStagingSession *smt.StagingSession
}

// BlockExecError identifies the exact AccountBlock in DetailedMomentum.AccountBlocks
// that failed validation during MomentumVM.ApplyMomentum so ContentSelector can
// evict only the offending block (and any dependent tail heights on that address)
// and retry slot synthesis without losing the slot (Round-2 H-1).
type BlockExecError struct {
	Address types.Address
	Height  uint64
	Hash    types.Hash
	Err     error
}

func (e *BlockExecError) Error() string { return e.Err.Error() }
func (e *BlockExecError) Unwrap() error { return e.Err }

// MomentumVM executes a DetailedMomentum deterministically on top of its parent
// MomentumStore, replaying every confirmed AccountBlock's stored patch (INCLUDING
// per-account SetFrontier keys [0x00/0x01/0x02]) under [0x03]||addr||...,
// updating [0x04] mailboxes & embedded FIFO sequencers, [0x05] confirmation
// heights, [0x08] 32-byte ZNN balance mirrors, and [0x09] AccountHeaderProto,
// and computing/verifying canonical Momentum.ChangesHash (EXCLUDING the
// momentum's own top-level [0x00/0x01/0x02]; spec/03 §4.1–4.2, spec/04 §3.1).
type MomentumVM struct {
	supervisor *Supervisor
}

// NewMomentumVM constructs a stateless MomentumVM backed by sup (defaulting to
// NewSupervisor(SupervisorConfig{}) if sup is nil).
func NewMomentumVM(sup *Supervisor) *MomentumVM {
	if sup == nil {
		sup = NewSupervisor(SupervisorConfig{})
	}
	return &MomentumVM{supervisor: sup}
}

// Supervisor returns the underlying Supervisor.
func (mvm *MomentumVM) Supervisor() *Supervisor { return mvm.supervisor }

// ApplyMomentum executes detailed extending parentStore and returns the
// verified *chain.MomentumTransaction (whose Changes patch is canonical
// MomentumStore.MomentumChanges(), ready for MomentumPool.AddMomentumTransaction).
func (mvm *MomentumVM) ApplyMomentum(
	parentStore *chain.MomentumStore,
	detailed *nom.DetailedMomentum,
	opts ApplyMomentumOptions,
) (*chain.MomentumTransaction, error) {
	if detailed == nil || detailed.Momentum == nil {
		return nil, vmerr.ErrMMissing
	}
	if parentStore == nil {
		return nil, vmerr.InternalError(chain.ErrNilStore)
	}

	params := mvm.supervisor.Params()
	m := detailed.Momentum

	parentVctx := verifier.NewStoreContext(parentStore, nil, nil, params).WithInclusionHeight(m.Height)
	if opts.StoreLoader != nil {
		parentVctx = parentVctx.WithMomentumStoreLoader(opts.StoreLoader)
	}
	if opts.Preverified != nil {
		parentVctx = parentVctx.WithPreverifiedMomentum(opts.Preverified)
	}

	if !opts.SkipHeaderVerify {
		nowUnix := opts.NowUnix
		if nowUnix == 0 {
			nowUnix = uint64(time.Now().Unix())
		}
		if err := verifier.VerifyMomentum(parentVctx, detailed, nowUnix); err != nil {
			return nil, err
		}
	} else {
		// Enforce positional equality AccountBlocks[i].Header() == Content[i]
		// even when header verification was skipped so execution strictly runs
		// in Content order and body/content mismatches return plain non-verdict
		// errors (P4-04).
		if err := verifier.VerifyDetailedContentMatch(detailed); err != nil {
			return nil, err
		}
	}

	// Momentum-level staging overlay over immutable parentStore (pooled; P4-08).
	parentReader := parentStore.KVReader()
	momOverlay := storage.AcquireOverlay(parentReader, nil, nil)
	defer storage.ReleaseOverlay(momOverlay)
	momStore := chain.NewMomentumStoreOverlay(momOverlay, nil, nil)
	momStore.SetWitnessReader(parentStore.WitnessReader())
	momStore.SetActiveKeyCache(parentStore.ActiveKeyCache())
	var intraMomWitnesses *nom.WitnessMemStore

	incMask, err := parentStore.SporkMaskAtHeight(m.Height, params)
	if err != nil {
		return nil, vmerr.InternalError(err)
	}
	isStateRootAtInc := (incMask & uint64(pow.SporkBitStateRoot)) != 0
	isPQAtInc := (incMask & uint64(pow.SporkBitPQAccounts)) != 0

	// Step 0 (Landmine #8, D-5, R4-03): When SporkBitPQAccounts (#10) is active at
	// m.Height, deterministically seed AuthRegistry[0x03] (at H_spork10 from
	// ExternalEd25519RevealIndex, or at H > H_spork10 from prevM.PublicKey) and
	// promote all due pending rotations (effectiveHeight <= m.Height) onto both
	// momStore and an isolated step0AuthOverlay so m.Content sees promoted keys
	// while mailboxes, balances, and confirmations stay pinned at parentStore.
	baseEvalStore := parentStore
	baseEvalVctx := parentVctx
	if isPQAtInc {
		step0Ov, step0Patch, sErr := mvm.supervisor.PrepareStep0AuthOverlay(parentStore, m.Height)
		if sErr != nil {
			return nil, vmerr.InternalError(sErr)
		}
		if step0Ov != nil {
			defer storage.ReleaseOverlay(step0Ov)
			applyAccountPatchToMomOverlay(momOverlay, types.AuthRegistryContract, step0Patch)
			baseEvalStore = parentStore.WithAccountOverlay(types.AuthRegistryContract, step0Ov)
			baseEvalVctx = parentVctx.WithMomentumStore(baseEvalStore)
		}
	}

	// Per-account staging overlays allow multiple contiguous blocks for the same
	// address within the same momentum while keeping global momentum state
	// (mailboxes, confirmations, other accounts, sporks) strictly pinned at parentStore.
	// Lazily acquired from OverlayPool ONLY for addresses appearing > 1 time in this
	// momentum (zero allocations on empty or single-block-per-address momentums; P4-08).
	var perAccountOverlays map[types.Address]*storage.FlatOverlay
	defer func() {
		for _, ov := range perAccountOverlays {
			storage.ReleaseOverlay(ov)
		}
	}()

	contractReceiveRules := vmerr.ContractReceiveRulesActiveWithParams(params, m.Height)
	if err := verifyDetailedAccountBlockCommitments(detailed.AccountBlocks, contractReceiveRules); err != nil {
		return nil, vmerr.UncommittedBodyError(err)
	}

	var addrRemaining map[types.Address]int
	if len(detailed.AccountBlocks) > 1 {
		for _, blk := range detailed.AccountBlocks {
			if blk == nil || blk.BlockType == nom.BlockTypeContractSend {
				continue
			}
			if addrRemaining == nil {
				addrRemaining = make(map[types.Address]int, len(detailed.AccountBlocks))
			}
			addrRemaining[blk.Address]++
		}
	}

	executedBlocks := make([]*nom.AccountBlock, len(detailed.AccountBlocks))
	var contractSendIdxs []int
	var executedDescendants map[types.AccountHeader]*nom.AccountBlock
	sporkMutatedInMom := false

	for i, blk := range detailed.AccountBlocks {
		if blk == nil {
			return nil, vmerr.InternalError(nom.ErrNilAccountBlock)
		}
		if blk.BlockType == nom.BlockTypeContractSend {
			executedBlocks[i] = blk.Copy()
			contractSendIdxs = append(contractSendIdxs, i)
			continue
		}

		// Build per-block verifier context: baseEvalStore (parentStore + Step-0
		// AuthRegistry promotions) for global state, with perAccountOverlays[blk.Address]
		// overlaid ONLY for blk.Address if an earlier block in this same momentum
		// already advanced blk.Address's chain.
		evalStore := baseEvalStore
		if acctOv, exists := perAccountOverlays[blk.Address]; exists {
			evalStore = baseEvalStore.WithAccountOverlay(blk.Address, acctOv)
		}
		if intraMomWitnesses != nil && evalStore != parentStore {
			evalStore.SetWitnessReader(intraMomWitnesses)
		}

		blockVctx := baseEvalVctx
		if evalStore != baseEvalStore {
			blockVctx = baseEvalVctx.WithMomentumStore(evalStore)
		}

		applyOpts := ApplyOptions{
			StrictPoW:              false,
			ContractReceiveRules:   contractReceiveRules,
			External:               true,
			SkipVerify:             opts.SkipBlockVerify,
			StoreLoader:            opts.StoreLoader,
			MomentumStore:          baseEvalStore,
			InclusionHeight:        m.Height,
			InclusionMomentumStore: momStore,
			Step0Prepared:          true,
			InclusionSporkMask:     incMask,
			HasInclusionSporkMask:  !sporkMutatedInMom,
		}

		tx, err := mvm.supervisor.ApplyBlock(blockVctx, blk, applyOpts)
		if err != nil {
			var failedGen *vmerr.AutoReceiveFailedGenerationMismatchError
			if !vmerr.IsInternalError(err) && !errors.As(err, &failedGen) && !errors.Is(err, vmerr.ErrVmRunPanic) {
				err = &BlockExecError{
					Address: blk.Address,
					Height:  blk.Height,
					Hash:    blk.Hash,
					Err:     err,
				}
			}
			return nil, vmerr.UncommittedBodyError(err)
		}

		if blk.Address == types.SporkContract && blk.BlockType == nom.BlockTypeContractReceive {
			sporkMutatedInMom = true
		}

		storedAccountPatch, err := buildStoredAccountPatch(tx.Block, tx.Changes)
		if err != nil {
			return nil, vmerr.InternalError(err)
		}

		if nom.HasAnyV2Witnesses([]*nom.AccountBlock{tx.Block}) {
			if intraMomWitnesses == nil {
				intraMomWitnesses = nom.NewWitnessMemStore(parentStore.WitnessReader())
				momStore.SetWitnessReader(intraMomWitnesses)
			}
			if err := intraMomWitnesses.StageBlock(tx.Block); err != nil {
				return nil, vmerr.InternalError(err)
			}
		}

		// Advance perAccountOverlays[blk.Address] ONLY when another block for
		// blk.Address remains in this momentum.
		if addrRemaining != nil {
			rem := addrRemaining[blk.Address] - 1
			addrRemaining[blk.Address] = rem
			if rem > 0 {
				if perAccountOverlays == nil {
					perAccountOverlays = make(map[types.Address]*storage.FlatOverlay)
				}
				acctOv, exists := perAccountOverlays[blk.Address]
				if !exists {
					acctOv = storage.AcquireOverlay(baseEvalStore.GetAccountStore(blk.Address).KVReader(), nil, nil)
					perAccountOverlays[blk.Address] = acctOv
				}
				applyPatchToOverlay(acctOv, storedAccountPatch)
			}
		}

		// Replay storedAccountPatch (including account SetFrontier [0x00/0x01/0x02])
		// into momStore under [0x03]||addr||..., mirror [0x08] 32B ZNN balance,
		// write [0x05] confirmation heights, [0x09] AccountHeaderProto, and update
		// [0x04] mailboxes & embedded FIFO sequencers.
		if err := momStore.ApplyAccountBlockCommit(tx.Block, storedAccountPatch, m.Height); err != nil {
			if errors.Is(err, chain.ErrABFromBlockMissing) {
				return nil, vmerr.UncommittedBodyError(vmerr.ErrABFromBlockMissing)
			}
			return nil, vmerr.InternalError(err)
		}

		executedBlocks[i] = tx.Block
		if tx.Block.BlockType == nom.BlockTypeContractReceive && len(tx.Block.DescendantBlocks) > 0 {
			for _, d := range tx.Block.DescendantBlocks {
				if d != nil && d.BlockType == nom.BlockTypeContractSend && d.Address == tx.Block.Address {
					if executedDescendants == nil {
						executedDescendants = make(map[types.AccountHeader]*nom.AccountBlock, len(tx.Block.DescendantBlocks))
					}
					executedDescendants[d.Header()] = d
				}
			}
		}
	}

	// Replace top-level standalone ContractSend wire copies with the VM's own
	// deterministically executed descendant blocks so forged wire witness/version
	// fields on pre-14,567,887 standalone ContractSend entries never propagate
	// into outTx.Detailed.AccountBlocks (H-1).
	for _, idx := range contractSendIdxs {
		if desc, ok := executedDescendants[detailed.AccountBlocks[idx].Header()]; ok && desc != nil {
			executedBlocks[idx] = desc.Copy()
		}
	}

	// Post-m.Content PTLC PointTypeEd25519 external reveal indexing (D-5, R4-02):
	// deterministic across BuildChangesHash=true and false because executedBlocks
	// are derived solely from m.Content.
	if isPQAtInc {
		for _, eb := range executedBlocks {
			if eb == nil || eb.BlockType != nom.BlockTypeContractReceive || eb.Address != types.PtlcContract {
				continue
			}
			if !chain.IsSucceededContractReceiveData(eb.Data) {
				continue
			}
			sendBlk, sErr := momStore.GetAccountBlockByHash(eb.FromBlockHash)
			if sErr != nil {
				return nil, vmerr.InternalError(sErr)
			}
			if sendBlk == nil {
				continue
			}
			for _, pk32 := range chain.ExtractPtlcCallDataEd25519PKs(sendBlk.Data) {
				if rErr := auth_registry.RecordExternalEd25519Reveal(momStore.GetAccountStore(types.AuthRegistryContract), pk32[:]); rErr != nil {
					return nil, vmerr.InternalError(rErr)
				}
			}
		}
	}

	// Canonical Momentum.ChangesHash EXCLUDES momentum's own [0x00/0x01/0x02]
	// while INCLUDING all confirmed accounts' [0x03]||addr||[0x00/0x01/0x02] +
	// account state + [0x04] + [0x05] + [0x08] + [0x09] (spec/03 §4.1).
	momChanges := momStore.MomentumChanges()
	computedChangesHash := momChanges.PatchHash()

	outMom := m.Copy()
	if opts.BuildChangesHash {
		outMom.ChangesHash = computedChangesHash
	} else if computedChangesHash != outMom.ChangesHash {
		if len(outMom.Content) > 0 {
			return nil, vmerr.UncommittedBodyError(vmerr.ErrMChangesHashInvalid)
		}
		return nil, vmerr.ErrMChangesHashInvalid
	}

	var stagedSMT *smt.StagedPatch
	if isStateRootAtInc {
		prevM, fErr := parentStore.FrontierHeader()
		if fErr != nil {
			return nil, vmerr.InternalError(fErr)
		}
		parentHasStateRoot := prevM != nil && prevM.Version >= 3
		var baseRoot types.Hash
		if parentHasStateRoot {
			baseRoot = prevM.StateRoot
		}

		var computedStateRoot types.Hash
		var smtErr error
		if opts.SMTStagingSession != nil {
			stagedSMT, computedStateRoot, smtErr = opts.SMTStagingSession.StageTransition(
				parentHasStateRoot,
				baseRoot,
				parentReader,
				momChanges,
			)
		} else if tree := parentStore.StateTree(); tree != nil {
			if !parentHasStateRoot || !tree.Initialized() {
				stagedSMT, computedStateRoot, smtErr = tree.StageFromLogicalReaderAndPatch(parentReader, momChanges)
			} else if has, hErr := tree.HasRoot(baseRoot); hErr != nil {
				smtErr = hErr
			} else if has {
				stagedSMT, computedStateRoot, smtErr = tree.StageNomPatchAtRoot(baseRoot, momChanges)
			} else {
				stagedSMT, computedStateRoot, smtErr = tree.StageFromLogicalReaderAndPatch(parentReader, momChanges)
			}
		} else {
			computedStateRoot, smtErr = smt.ComputeEphemeralStateRoot(parentReader, momChanges)
		}
		if smtErr != nil {
			return nil, vmerr.InternalError(smtErr)
		}

		if opts.BuildChangesHash {
			outMom.StateRoot = computedStateRoot
		} else if computedStateRoot != outMom.StateRoot {
			if len(outMom.Content) > 0 {
				return nil, vmerr.UncommittedBodyError(vmerr.ErrMStateRootMismatch)
			}
			return nil, vmerr.ErrMStateRootMismatch
		}
	}

	outTx := &chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{
			Momentum:      outMom,
			AccountBlocks: executedBlocks,
		},
		Changes:   momChanges,
		StagedSMT: stagedSMT,
	}

	if opts.SealVerifier != nil {
		verifyMom := outMom
		if !opts.BuildChangesHash {
			// Preserve original detailed.Momentum pointer so Stage-2
			// PreverifiedMomentum (pointer-bound to m) hits on MomentumStatic.
			verifyMom = m
		}
		verifyTx := &chain.MomentumTransaction{
			Detailed: &nom.DetailedMomentum{
				Momentum:      verifyMom,
				AccountBlocks: executedBlocks,
			},
			Changes:   momChanges,
			StagedSMT: stagedSMT,
		}
		if err := verifier.VerifyMomentumTransaction(parentVctx, verifyTx, opts.SealVerifier); err != nil {
			return nil, err
		}
	}

	if opts.SMTStagingSession != nil && stagedSMT != nil {
		opts.SMTStagingSession.RecordStaged(stagedSMT)
	}

	return outTx, nil
}

// verifyDetailedAccountBlockCommitments validates account-block body
// commitments before executing any block in the momentum (spec/05 §3.2) and
// ensures every standalone BlockTypeContractSend is an embedded block committed
// as a descendant of a hash-verified ContractReceive in the same momentum.
func verifyDetailedAccountBlockCommitments(blocks []*nom.AccountBlock, contractReceiveRules bool) error {
	var parentDescendants map[types.AccountHeader]struct{}
	for _, blk := range blocks {
		if blk == nil {
			return vmerr.InternalError(nom.ErrNilAccountBlock)
		}
		if blk.BlockType == nom.BlockTypeContractSend {
			continue
		}
		if blk.Hash == types.ZeroHash {
			return vmerr.ErrABHashMissing
		}
		if blk.ComputeHash() != blk.Hash {
			return vmerr.ErrABHashInvalid
		}
		if blk.BlockType == nom.BlockTypeContractReceive && len(blk.DescendantBlocks) > 0 {
			for _, d := range blk.DescendantBlocks {
				if d != nil && d.BlockType == nom.BlockTypeContractSend && d.Address == blk.Address {
					if parentDescendants == nil {
						parentDescendants = make(map[types.AccountHeader]struct{})
					}
					parentDescendants[d.Header()] = struct{}{}
				}
			}
		}
	}
	for _, blk := range blocks {
		if blk.BlockType != nom.BlockTypeContractSend {
			continue
		}
		if blk.Hash == types.ZeroHash {
			return vmerr.ErrABHashMissing
		}
		if !types.IsEmbeddedAddress(blk.Address) {
			if blk.ComputeHash() != blk.Hash {
				return vmerr.ErrABHashInvalid
			}
			return vmerr.ErrABTypeInvalidExternal
		}
		if _, ok := parentDescendants[blk.Header()]; !ok {
			if blk.ComputeHash() != blk.Hash {
				return vmerr.ErrABHashInvalid
			}
			return vmerr.ErrABTypeInvalidExternal
		}
		delete(parentDescendants, blk.Header())
		if (contractReceiveRules || blk.Version >= 2) && blk.ComputeHash() != blk.Hash {
			return vmerr.ErrABHashInvalid
		}
		if blk.Version >= 2 && nom.ValidateAccountBlockWitnessCaps(blk) != nil {
			return vmerr.ErrABSignatureInvalid
		}
	}
	return nil
}

// buildStoredAccountPatch clones changes and appends the 3 SetFrontier Put
// mutations ([0x00], [0x01]||hash, [0x02]||be_u64(h)) for each DescendantBlock
// in slice order and then for block itself (spec/03 §4.1 bullet 3).
func buildStoredAccountPatch(block *nom.AccountBlock, changes *storage.Patch) (*storage.Patch, error) {
	p := storage.NewPatch()
	if changes != nil {
		p = changes.Clone()
	}

	appendSetFrontier := func(b *nom.AccountBlock) error {
		blkBytes, err := b.SerializeStrippedBodyProto()
		if err != nil {
			return err
		}
		hhBytes := nom.SerializeHashHeightProto(b.Identifier())

		var hashKey [1 + types.HashSize]byte
		hashKey[0] = chain.PrefixHeightByHash
		copy(hashKey[1:], b.Hash[:])

		var heightVal [8]byte
		binary.BigEndian.PutUint64(heightVal[:], b.Height)

		var heightKey [9]byte
		heightKey[0] = chain.PrefixEntryByHeight
		copy(heightKey[1:9], heightVal[:])

		p.Put([]byte{chain.KeyFrontierIdentifier}, hhBytes)
		p.Put(hashKey[:], heightVal[:])
		p.Put(heightKey[:], blkBytes)
		return nil
	}

	for _, desc := range block.DescendantBlocks {
		if desc == nil {
			return nil, nom.ErrNilAccountBlock
		}
		if err := appendSetFrontier(desc); err != nil {
			return nil, err
		}
	}
	if err := appendSetFrontier(block); err != nil {
		return nil, err
	}
	return p, nil
}

func applyPatchToOverlay(ov *storage.FlatOverlay, patch *storage.Patch) {
	if ov == nil || patch == nil {
		return
	}
	for _, e := range patch.Entries() {
		if e.Deleted {
			ov.Delete(e.Key)
		} else {
			ov.Put(e.Key, e.Value)
		}
	}
}

// -----------------------------------------------------------------------------
// Read-Only MomentumStore KVReader & Per-Account Override Adapter
// -----------------------------------------------------------------------------

// momentumStoreKVReader adapts any read-only *chain.MomentumStore into a
// storage.KVReader covering all logical momentum prefixes [0x00]..[0x09].
type momentumStoreKVReader struct {
	ms *chain.MomentumStore
}

func (r *momentumStoreKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	if r == nil || r.ms == nil || len(key) == 0 {
		return nil, nopCloser{}, storage.ErrNotFound
	}
	switch key[0] {
	case chain.KeyFrontierIdentifier:
		if len(key) != 1 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		hh, err := r.ms.Identifier()
		if err != nil {
			return nil, nopCloser{}, err
		}
		if hh.Height == 0 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		return nom.SerializeHashHeightProto(hh), nopCloser{}, nil

	case chain.PrefixHeightByHash:
		if len(key) != 1+types.HashSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var h types.Hash
		copy(h[:], key[1:])
		m, err := r.ms.ByHash(h)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if m == nil {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var val [8]byte
		binary.BigEndian.PutUint64(val[:], m.Height)
		return val[:], nopCloser{}, nil

	case chain.PrefixEntryByHeight:
		if len(key) != 9 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		height := binary.BigEndian.Uint64(key[1:9])
		m, err := r.ms.ByHeight(height)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if m == nil {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		raw, err := m.SerializeProto()
		if err != nil {
			return nil, nopCloser{}, err
		}
		return raw, nopCloser{}, nil

	case chain.PrefixMomentumAccountStore:
		if len(key) <= 1+types.AddressSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var addr types.Address
		copy(addr[:], key[1:1+types.AddressSize])
		ar := &accountStoreKVReader{as: r.ms.GetAccountStore(addr)}
		return ar.Get(key[1+types.AddressSize:])

	case chain.PrefixMomentumAccountMailbox:
		if len(key) <= 1+types.AddressSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var addr types.Address
		copy(addr[:], key[1:1+types.AddressSize])
		return getMailboxKey(r.ms.GetAccountMailbox(addr), key[1+types.AddressSize:])

	case chain.PrefixMomentumBlockConfHeight:
		if len(key) != 1+types.HashSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var h types.Hash
		copy(h[:], key[1:])
		confH, ok, err := r.ms.GetBlockConfirmationHeight(h)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if !ok {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var val [8]byte
		binary.BigEndian.PutUint64(val[:], confH)
		return val[:], nopCloser{}, nil

	case chain.PrefixMomentumZnnBalance:
		if len(key) != 1+types.AddressSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var addr types.Address
		copy(addr[:], key[1:])
		bal, err := r.ms.GetZnnBalance(addr)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if bal.IsZero() {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		b32 := bal.ToBytes32()
		return b32[:], nopCloser{}, nil

	case chain.PrefixMomentumAccountHeaderByHash:
		if len(key) != 1+types.HashSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var h types.Hash
		copy(h[:], key[1:])
		hdr, err := r.ms.GetAccountHeaderByHash(h)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if hdr == nil {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		return nom.SerializeAccountHeaderProto(*hdr), nopCloser{}, nil

	default:
		return nil, nopCloser{}, storage.ErrNotFound
	}
}

func getMailboxKey(mbox *chain.AccountMailbox, relKey []byte) ([]byte, io.Closer, error) {
	if mbox == nil || len(relKey) == 0 {
		return nil, nopCloser{}, storage.ErrNotFound
	}
	switch relKey[0] {
	case chain.PrefixMailboxUnreceived:
		if len(relKey) != 1+types.HashSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var h types.Hash
		copy(h[:], relKey[1:])
		ok, err := mbox.WasSentTo(h)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if !ok {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		out := beOne
		return out[:], nopCloser{}, nil

	case chain.PrefixMailboxPending:
		if len(relKey) != 1+types.HashSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var h types.Hash
		copy(h[:], relKey[1:])
		ok, err := mbox.IsPending(h)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if !ok {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		out := beOne
		return out[:], nopCloser{}, nil

	case chain.PrefixMailboxReceivingBlock:
		if len(relKey) != 1+types.HashSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var h types.Hash
		copy(h[:], relKey[1:])
		hdr, err := mbox.GetReceivingBlock(h)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if hdr == nil {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		return nom.SerializeAccountHeaderProto(*hdr), nopCloser{}, nil

	case chain.KeyMailboxSequencerNumInserted:
		if len(relKey) != 1 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		n, err := mbox.SequencerNumInserted()
		if err != nil {
			return nil, nopCloser{}, err
		}
		if n == 0 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var val [8]byte
		binary.BigEndian.PutUint64(val[:], n)
		return val[:], nopCloser{}, nil

	case chain.PrefixMailboxSequencerHeader:
		if len(relKey) != 9 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		idx := binary.BigEndian.Uint64(relKey[1:9])
		hdr, err := mbox.SequencerHeaderAt(idx)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if hdr == nil {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		return nom.SerializeAccountHeaderProto(*hdr), nopCloser{}, nil

	default:
		return nil, nopCloser{}, storage.ErrNotFound
	}
}

func (r *momentumStoreKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	if r == nil || r.ms == nil {
		return emptyKVIterator{}, nil
	}
	if len(lower) >= 1+types.AddressSize && lower[0] == chain.PrefixMomentumAccountStore {
		var addr types.Address
		copy(addr[:], lower[1:1+types.AddressSize])
		acctPref := chain.AccountStorePrefix(addr)
		relLower := lower[1+types.AddressSize:]
		var relUpper []byte
		if len(upper) >= len(acctPref) && bytes.HasPrefix(upper, acctPref[:]) {
			relUpper = upper[len(acctPref):]
		}
		ar := &accountStoreKVReader{as: r.ms.GetAccountStore(addr)}
		inner, err := ar.NewIter(relLower, relUpper)
		if err != nil {
			return nil, err
		}
		return &prefixAddIterator{
			inner:  inner,
			prefix: acctPref[:],
			lower:  append([]byte(nil), lower...),
			upper:  append([]byte(nil), upper...),
		}, nil
	}
	return emptyKVIterator{}, nil
}

// prepareStep0AuthOverlay executes Step-0 AuthRegistryContract transitions at
// incHeight over parentStore:
//  1. At H_spork10 (first height where SporkBitPQAccounts is active), seeds
//     AuthRegistry[0x03] with all historical Phase-0/1.0 external Ed25519 reveals
//     (Pillar 0x00 Momentum headers + succeeded PTLC PointTypeEd25519 locks, D-5).
//  2. At H > H_spork10, records prevM.PublicKey into AuthRegistry[0x03] if prevM
//     was sealed with a 0x00 Ed25519 producer key.
//  3. Promotes all pending AuthRegistry key rotations with effectiveHeight <= incHeight.
//
// Returns (nil, nil, nil) with zero retained allocations when SporkBitPQAccounts
// is inactive at incHeight or when Step 0 produces no AuthRegistry mutations.
func prepareStep0AuthOverlay(
	parentStore *chain.MomentumStore,
	incHeight uint64,
	params *common.ProtocolParams,
) (*storage.FlatOverlay, *storage.Patch, error) {
	if parentStore == nil || incHeight <= 1 {
		return nil, nil, nil
	}
	incMask, err := parentStore.SporkMaskAtHeight(incHeight, params)
	if err != nil {
		return nil, nil, err
	}
	if (incMask & uint64(pow.SporkBitPQAccounts)) == 0 {
		return nil, nil, nil
	}

	parentHH, err := parentStore.Identifier()
	if err != nil {
		return nil, nil, err
	}
	parentMask, err := parentStore.SporkMaskAtHeight(parentHH.Height, params)
	if err != nil {
		return nil, nil, err
	}
	wasPQAtParent := (parentMask & uint64(pow.SporkBitPQAccounts)) != 0

	step0Ov := storage.AcquireOverlay(parentStore.GetAccountStore(types.AuthRegistryContract).KVReader(), nil, nil)
	step0AS := chain.NewAccountStoreOverlay(types.AuthRegistryContract, step0Ov)

	if !wasPQAtParent {
		window, total, eErr := resolveHistoricalExternalRevealsWindowForStep0(
			parentStore,
			parentHH,
			parentHH.Height,
			0,
			auth_registry.MaxStep0SeedRevealsPerMomentum,
		)
		if eErr != nil {
			storage.ReleaseOverlay(step0Ov)
			return nil, nil, eErr
		}
		if len(window) > 0 {
			if sErr := auth_registry.SeedExternalEd25519RevealsWindow(
				step0AS,
				window,
				total,
				parentHH.Height,
				0,
			); sErr != nil {
				storage.ReleaseOverlay(step0Ov)
				return nil, nil, sErr
			}
			if uint64(len(window)) >= total {
				if idx := parentStore.ExternalRevealIndex(); idx != nil {
					idx.ClearAnchorCache(parentHH.Height)
				}
			}
		}
	} else {
		if cur, hasCur, cErr := parentStore.GetAuthExternalSeedCursor(); cErr != nil {
			storage.ReleaseOverlay(step0Ov)
			return nil, nil, cErr
		} else if hasCur {
			window, total, eErr := resolveHistoricalExternalRevealsWindowForStep0(
				parentStore,
				parentHH,
				cur.AnchorHeight,
				cur.NextOffset,
				auth_registry.MaxStep0SeedRevealsPerMomentum,
			)
			if eErr != nil {
				storage.ReleaseOverlay(step0Ov)
				return nil, nil, eErr
			}
			if sErr := auth_registry.SeedExternalEd25519RevealsWindow(
				step0AS,
				window,
				total,
				cur.AnchorHeight,
				cur.NextOffset,
			); sErr != nil {
				storage.ReleaseOverlay(step0Ov)
				return nil, nil, sErr
			}
			if cur.NextOffset+uint64(len(window)) >= total {
				if idx := parentStore.ExternalRevealIndex(); idx != nil {
					idx.ClearAnchorCache(cur.AnchorHeight)
				}
			}
		}
		if parentHH.Height >= 2 {
			prevM, fErr := parentStore.FrontierHeader()
			if fErr != nil {
				storage.ReleaseOverlay(step0Ov)
				return nil, nil, fErr
			}
			if prevM != nil {
				if rawPK, ok := chain.ExtractMomentumProducerEd25519PK(prevM.PublicKey); ok {
					if rErr := auth_registry.RecordExternalEd25519Reveal(step0AS, rawPK); rErr != nil {
						storage.ReleaseOverlay(step0Ov)
						return nil, nil, rErr
					}
				}
			}
		}
	}

	if pErr := auth_registry.PromoteDuePendingRotations(step0AS, incHeight); pErr != nil {
		storage.ReleaseOverlay(step0Ov)
		return nil, nil, pErr
	}

	patch := chain.AccountChanges(step0Ov)
	if patch == nil || len(patch.Entries()) == 0 {
		storage.ReleaseOverlay(step0Ov)
		return nil, nil, nil
	}
	return step0Ov, patch, nil
}

func resolveHistoricalExternalRevealsWindowForStep0(
	parentStore *chain.MomentumStore,
	parentHH types.HashHeight,
	anchorHeight uint64,
	startOffset uint64,
	maxBatch int,
) ([]chain.ExternalEd25519Reveal, uint64, error) {
	if parentStore == nil || anchorHeight <= 1 || parentHH.Height < anchorHeight {
		return nil, 0, nil
	}
	idx := parentStore.ExternalRevealIndex()
	if idx != nil {
		idxHH := idx.Identifier()
		if idxHH == parentHH {
			w, tot := idx.EntriesBatchAtOrBefore(anchorHeight, startOffset, maxBatch)
			return w, tot, nil
		}
		if idxHH.Height >= anchorHeight && idxHH.Height <= parentHH.Height {
			if canon, err := parentStore.IsCanonical(idxHH); err == nil && canon {
				w, tot := idx.EntriesBatchAtOrBefore(anchorHeight, startOffset, maxBatch)
				return w, tot, nil
			}
		}
		if idxHH.Height > 0 && idxHH.Height < anchorHeight {
			if canon, err := parentStore.IsCanonical(idxHH); err == nil && canon {
				workIdx := idx.Clone()
				parentReader := parentStore.KVReader()
				okDelta := true
				for h := idxHH.Height + 1; h <= anchorHeight; h++ {
					mh, hErr := parentStore.HeaderByHeight(h)
					if hErr != nil || mh == nil {
						okDelta = false
						break
					}
					if aErr := workIdx.ApplyMomentumView(mh.Height, mh.Hash, mh.PublicKey, parentReader); aErr != nil {
						okDelta = false
						break
					}
				}
				if okDelta {
					w, tot := workIdx.EntriesBatchAtOrBefore(anchorHeight, startOffset, maxBatch)
					return w, tot, nil
				}
			}
		}
	}
	rebuilt := chain.NewExternalEd25519RevealIndex()
	if err := rebuilt.RebuildFromReader(parentStore.KVReader(), anchorHeight); err != nil {
		return nil, 0, err
	}
	w, tot := rebuilt.EntriesBatchAtOrBefore(anchorHeight, startOffset, maxBatch)
	return w, tot, nil
}

func applyAccountPatchToMomOverlay(momOv *storage.FlatOverlay, addr types.Address, acctPatch *storage.Patch) {
	if momOv == nil || acctPatch == nil {
		return
	}
	pref := chain.AccountStorePrefix(addr)
	var keyBuf [128]byte
	for _, e := range acctPatch.Entries() {
		fullKey := storage.AppendPrefixedKey(keyBuf[:0], pref[:], e.Key)
		keyCopy := make([]byte, len(fullKey))
		copy(keyCopy, fullKey)
		if e.Deleted {
			momOv.Delete(keyCopy)
		} else {
			momOv.Put(keyCopy, e.Value)
		}
	}
}
