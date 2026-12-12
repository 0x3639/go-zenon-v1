package supervisor

import (
	"fmt"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// SupervisorConfig configures a stateless Supervisor instance (OWNERSHIP.tsv line 18).
type SupervisorConfig struct {
	Registry   *ContractRegistry
	Params     *common.ProtocolParams
	EpochStats engine.EpochStatsProvider
	ChainCache *cache.ChainCache
}

// ApplyOptions controls verification and execution flags for Supervisor.ApplyBlock
// and Supervisor.VerifyAndApplyContractReceive.
type ApplyOptions struct {
	// StrictPoW enforces mempool PoW caps (true for external mempool admission,
	// false for in-momentum verification with PR #346 legacy PoW support).
	StrictPoW bool
	// ContractReceiveRules enforces post-14,567,887 ContractReceive plasma and
	// descendant verification rules (spec/05 §1.3, §3.2).
	ContractReceiveRules bool
	// External enforces post-execution hash re-check (postExecHash == preExecHash,
	// rejecting dirty ABI padding / mutated block.Data with ErrABHashInvalid)
	// and full AccountBlockTransaction verification.
	External bool
	// SkipVerify skips verifier.VerifyAccountBlock and VerifyAccountBlockTransaction
	// when the caller has already run verification or is locally authoring blocks.
	SkipVerify bool
	// StoreLoader optionally supplies historical MomentumStore snapshots for
	// plasma lookup when ChainCache is nil.
	StoreLoader verifier.MomentumStoreLoader
	// MomentumStore optionally pins the immutable parent MomentumStore snapshot
	// used for global VM reads (baseline ChainPlasma, fused QSR, mailboxes,
	// confirmations, sporks) independently of vctx's per-account staging overlay.
	MomentumStore *chain.MomentumStore
	// InclusionHeight optionally pins the Momentum height including this block
	// (m.Height during MomentumVM; defaults to frontierHH.Height + 1 when 0).
	InclusionHeight uint64
	// InclusionMomentumStore optionally supplies the live MomentumStore of the
	// including Momentum (seeing Step-0 promotions and prior intra-Momentum commits).
	InclusionMomentumStore *chain.MomentumStore
	// Step0Prepared indicates that MomentumStore already layers the Step-0
	// AuthRegistryContract overlay for InclusionHeight (avoiding redundant Step-0
	// recomputation across multi-block slot selection and MomentumVM execution).
	Step0Prepared bool
	// InclusionSporkMask optionally supplies a precomputed inclusion-height spork
	// mask when HasInclusionSporkMask is true, avoiding per-block spork overlay reads.
	InclusionSporkMask    uint64
	HasInclusionSporkMask bool
}

// DefaultApplyOptions returns the strict standalone admission options for an
// external account block (StrictPoW=true, ContractReceiveRules=true, External=true).
func DefaultApplyOptions() ApplyOptions {
	return ApplyOptions{
		StrictPoW:            true,
		ContractReceiveRules: true,
		External:             true,
	}
}

// Supervisor is the stateless Layer 6 VM dispatcher (OWNERSHIP.tsv line 18).
// It owns no mutable state, recovers any VM/contract panic into vmerr.ErrVmRunPanic,
// enforces canonical ABI repacking hash checks (PR #339), and classifies
// external ContractReceive mismatches per Issue #239.
type cachedStep0Patch struct {
	parentHH  types.HashHeight
	incHeight uint64
	patch     *storage.Patch
}

type Supervisor struct {
	vm         *VM
	params     *common.ProtocolParams
	epochStats engine.EpochStatsProvider
	chainCache *cache.ChainCache
	step0Cache atomic.Pointer[cachedStep0Patch]
}

// NewSupervisor constructs a stateless Supervisor from cfg.
func NewSupervisor(cfg SupervisorConfig) *Supervisor {
	params := abi_common.ResolveParams(cfg.Params)
	reg := cfg.Registry
	if reg == nil {
		reg = NewDefaultRegistry(params)
	}
	return &Supervisor{
		vm:         NewVM(reg),
		params:     params,
		epochStats: cfg.EpochStats,
		chainCache: cfg.ChainCache,
	}
}

// VM returns the underlying stateless VM instance.
func (s *Supervisor) VM() *VM { return s.vm }

// Registry returns the immutable ContractRegistry.
func (s *Supervisor) Registry() *ContractRegistry { return s.vm.Registry() }

// Params returns the immutable ProtocolParams.
func (s *Supervisor) Params() *common.ProtocolParams { return s.params }

// PrepareStep0AuthOverlay computes (or replays from a content-addressed 1-entry
// cache when parentStore is a read-only canonical snapshot) the Step-0
// AuthRegistryContract overlay and account patch for incHeight on top of
// parentStore (Round-2 H-1 & M-1). Callers MUST call storage.ReleaseOverlay on
// a non-nil returned overlay.
func (s *Supervisor) PrepareStep0AuthOverlay(
	parentStore *chain.MomentumStore,
	incHeight uint64,
) (*storage.FlatOverlay, *storage.Patch, error) {
	if parentStore == nil || incHeight <= 1 {
		return nil, nil, nil
	}
	params := s.params
	if params == nil {
		params = common.AlphanetParams()
	}
	var parentHH types.HashHeight
	canCache := false
	if parentStore.ReadOnly() {
		if hh, err := parentStore.Identifier(); err == nil && hh.Height > 0 && hh.Hash != types.ZeroHash {
			parentHH = hh
			canCache = true
			if c := s.step0Cache.Load(); c != nil && c.parentHH == parentHH && c.incHeight == incHeight {
				if c.patch == nil {
					return nil, nil, nil
				}
				ov := storage.AcquireOverlay(parentStore.GetAccountStore(types.AuthRegistryContract).KVReader(), nil, nil)
				for _, e := range c.patch.Entries() {
					if e.Deleted {
						ov.Delete(e.Key)
					} else {
						ov.Put(e.Key, e.Value)
					}
				}
				return ov, c.patch, nil
			}
		}
	}
	ov, patch, err := prepareStep0AuthOverlay(parentStore, incHeight, params)
	if err != nil {
		return nil, nil, err
	}
	if canCache {
		s.step0Cache.Store(&cachedStep0Patch{
			parentHH:  parentHH,
			incHeight: incHeight,
			patch:     patch,
		})
	}
	return ov, patch, nil
}

// runSafe executes fn and converts any panic into an error wrapping vmerr.ErrVmRunPanic.
func runSafe(fn func() error) (err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("%w: %v", vmerr.ErrVmRunPanic, r)
		}
	}()
	return fn()
}

// ApplyBlock verifies and executes a user or contract account block against vctx,
// returning the executed AccountBlockTransaction (with canonical Changes and
// ChangesHash) without mutating caller-owned stores.
//
// For external user blocks (opts.External == true):
//  1. Runs verifier.VerifyAccountBlock (unless opts.SkipVerify).
//  2. Executes EnoughPlasma + ApplySend / ApplyReceive inside panic recovery.
//  3. Verifies postExecHash == preExecHash (rejecting dirty ABI scalar padding
//     or pre-DP trailing bytes mutated by canonical repacking with ErrABHashInvalid).
//  4. Runs verifier.VerifyAccountBlockTransaction (unless opts.SkipVerify).
//
// For ContractReceive blocks, delegates to VerifyAndApplyContractReceive.
func (s *Supervisor) ApplyBlock(
	vctx *verifier.Context,
	block *nom.AccountBlock,
	opts ApplyOptions,
) (*chain.AccountBlockTransaction, error) {
	if block == nil {
		return nil, vmerr.InternalError(nom.ErrNilAccountBlock)
	}
	if vctx == nil {
		return nil, vmerr.InternalError(chain.ErrNilStore)
	}

	if block.BlockType == nom.BlockTypeContractReceive {
		return s.VerifyAndApplyContractReceive(vctx, block, opts)
	}

	work := block.Copy()
	preExecHash := work.Hash

	// Pin the frontier MomentumStore snapshot BEFORE verification so VerifyAccountBlock,
	// VerifyAccountBlockTransaction, and VM execution all observe one consistent MVCC
	// frontier, and stamp VerifiedFrontierHeight with the true verification frontier
	// height (never work.MomentumAcknowledged.Height, R2-02).
	var verifiedH uint64
	if preStore, relPre, preErr := vctx.FrontierStore(); preErr == nil && preStore != nil {
		defer relPre()
		vctx = vctx.WithMomentumStore(preStore)
		if hh, idErr := preStore.Identifier(); idErr == nil {
			verifiedH = hh.Height
		}
	}
	if opts.MomentumStore != nil {
		if hh, idErr := opts.MomentumStore.Identifier(); idErr == nil && (verifiedH == 0 || hh.Height < verifiedH) {
			verifiedH = hh.Height
		}
	}
	if opts.InclusionHeight > 0 {
		vctx = vctx.WithInclusionHeight(opts.InclusionHeight)
	}

	if !opts.SkipVerify {
		if err := verifier.VerifyAccountBlock(vctx, block, opts.StrictPoW); err != nil {
			return nil, err
		}
		if opts.External {
			// Run transaction-level verification (hash, signature, producer,
			// plasmaFields, descendants) BEFORE building the VM context and
			// executing contract send validation (P4-06).
			verifyTx := &chain.AccountBlockTransaction{Block: block}
			if err := verifier.VerifyAccountBlockTransaction(vctx, verifyTx, opts.ContractReceiveRules, opts.StrictPoW); err != nil {
				return nil, err
			}
		}
	}

	frontierStore, releaseFrontier, err := vctx.FrontierStore()
	if err != nil {
		return nil, vmerr.InternalError(err)
	}
	defer releaseFrontier()

	baseAS, releaseAS, err := vctx.AccountStoreAt(frontierStore, work.Address, work.Previous())
	if err != nil {
		return nil, vmerr.InternalError(err)
	}
	if baseAS == nil {
		releaseAS()
		return nil, vmerr.ErrABPreviousMissing
	}
	defer releaseAS()

	vmMomStore := frontierStore
	if opts.MomentumStore != nil {
		vmMomStore = opts.MomentumStore
	}
	params := s.effectiveParams(vctx)
	incH := opts.InclusionHeight
	if incH == 0 {
		incH = vctx.InclusionHeight()
	}
	if incH == 0 && verifiedH > 0 {
		incH = verifiedH + 1
	}
	if !opts.Step0Prepared && opts.InclusionMomentumStore == nil &&
		work.BlockType == nom.BlockTypeUserSend && work.ToAddress == types.AuthRegistryContract && incH > 0 {
		step0Ov, _, sErr := s.PrepareStep0AuthOverlay(vmMomStore, incH)
		if sErr != nil {
			return nil, vmerr.InternalError(sErr)
		}
		if step0Ov != nil {
			defer storage.ReleaseOverlay(step0Ov)
			vmMomStore = vmMomStore.WithAccountOverlay(types.AuthRegistryContract, step0Ov)
		}
	}
	vmCtx := NewAccountVmContext(AccountVmContextConfig{
		Address:                work.Address,
		BaseAccountStore:       baseAS,
		MomentumStore:          vmMomStore,
		Block:                  work,
		SporkHeight:            work.MomentumAcknowledged.Height,
		InclusionHeight:        incH,
		InclusionMomentumStore: opts.InclusionMomentumStore,
		InclusionSporkMask:     opts.InclusionSporkMask,
		HasInclusionSporkMask:  opts.HasInclusionSporkMask,
		Params:                 params,
		EpochStats:             s.epochStats,
		ChainCache:             s.chainCache,
		StoreLoader:            s.effectiveStoreLoader(vctx, opts.StoreLoader),
	})
	defer vmCtx.Release()

	execErr := runSafe(func() error {
		if err := s.vm.EnoughPlasma(vmCtx, work); err != nil {
			return err
		}
		switch work.BlockType {
		case nom.BlockTypeUserSend:
			if err := s.vm.ApplySend(vmCtx, work); err != nil {
				return err
			}
		case nom.BlockTypeUserReceive:
			if err := s.vm.ApplyReceive(vmCtx, work); err != nil {
				return err
			}
		default:
			return vmerr.ErrABTypeUnsupported
		}
		// F-04.1: Persist [0x09] cached public key (and [0x0a] legacy Ed25519 PK
		// for 0x00 user addresses) strictly on AccountBlock v2 first-reveal user
		// blocks when SporkBitPQAccounts is active at H_inc (never touching v1 blocks).
		if !types.IsEmbeddedAddress(work.Address) && work.Version >= 2 && len(work.PublicKey) > 0 {
			incMask, mErr := vmCtx.InclusionSporkMaskErr()
			if mErr != nil {
				return vmerr.InternalError(mErr)
			}
			if (incMask & uint64(pow.SporkBitPQAccounts)) != 0 {
				if err := vmCtx.GetAccountStore().SetCachedPublicKey(work.PublicKey); err != nil {
					return err
				}
				if work.Address[0] == types.UserAddrByte &&
					len(work.PublicKey) == crypto.WireEd25519PubSize &&
					work.PublicKey[0] == crypto.AlgEd25519 {
					if err := vmCtx.GetAccountStore().SetLegacyEd25519PK(work.PublicKey[1:]); err != nil {
						return err
					}
				}
			}
		}
		return nil
	})
	if execErr != nil {
		return nil, execErr
	}
	if sporkErr := vmCtx.SporkErr(); sporkErr != nil {
		return nil, vmerr.InternalError(sporkErr)
	}

	changes := vmCtx.Changes()
	if !opts.External {
		work.ChangesHash = changes.PatchHash()
	}
	tx := &chain.AccountBlockTransaction{
		Block:                  work,
		Changes:                changes,
		VerifiedFrontierHeight: verifiedH,
	}

	if opts.External {
		// External block hash re-check (spec/05 §4 #2, PR #339, P4-06):
		// preserve ErrABHashMissing when Hash == ZeroHash, and re-run
		// transaction verification ONLY when execution mutated the block hash
		// (e.g. canonical ABI repacking stripping dirty scalar padding or
		// pre-DP trailing bytes), rejecting with ErrABHashInvalid.
		if preExecHash == types.ZeroHash {
			return nil, vmerr.ErrABHashMissing
		}
		if work.ComputeHash() != preExecHash {
			if !opts.SkipVerify {
				if err := verifier.VerifyAccountBlockTransaction(vctx, tx, opts.ContractReceiveRules, opts.StrictPoW); err != nil {
					return nil, err
				}
			}
			return nil, vmerr.ErrABHashInvalid
		}
	}

	return tx, nil
}

// GenerateContractReceive deterministically executes an embedded contract's
// receive of fromBlockHash (at targetMA, defaulting to sendBlock's confirmation
// momentum) inside panic recovery and returns the generated AccountBlockTransaction
// plus any business-logic rollback cause.
func (s *Supervisor) GenerateContractReceive(
	vctx *verifier.Context,
	contractAddr types.Address,
	fromBlockHash types.Hash,
	targetMA types.HashHeight,
	storeLoader verifier.MomentumStoreLoader,
) (tx *chain.AccountBlockTransaction, rollbackCause error, fatalErr error) {
	if vctx == nil {
		return nil, nil, vmerr.InternalError(chain.ErrNilStore)
	}
	if !types.IsEmbeddedAddress(contractAddr) {
		return nil, nil, vmerr.ErrNotContractAddress
	}

	frontierStore, releaseFrontier, err := vctx.FrontierStore()
	if err != nil {
		return nil, nil, vmerr.InternalError(err)
	}
	defer releaseFrontier()

	params := s.effectiveParams(vctx)
	var frontierH uint64
	if hh, idErr := frontierStore.Identifier(); idErr == nil {
		frontierH = hh.Height
	}
	incH := vctx.InclusionHeight()
	if incH == 0 && frontierH > 0 {
		incH = frontierH + 1
	}

	evalFrontierStore := frontierStore
	var step0Ov *storage.FlatOverlay
	if contractAddr == types.AuthRegistryContract && incH > 0 {
		var sErr error
		step0Ov, _, sErr = s.PrepareStep0AuthOverlay(frontierStore, incH)
		if sErr != nil {
			return nil, nil, vmerr.InternalError(sErr)
		}
		if step0Ov != nil {
			defer storage.ReleaseOverlay(step0Ov)
			evalFrontierStore = frontierStore.WithAccountOverlay(types.AuthRegistryContract, step0Ov)
		}
	}

	var baseAS *chain.AccountStore
	if ap := vctx.AccountPool(); ap != nil {
		var baseReader storage.KVReader
		if step0Ov != nil {
			baseReader = evalFrontierStore.GetAccountStore(contractAddr).KVReader()
		}
		poolAS, releaseAS := ap.GetFrontierAccountStoreOverBase(contractAddr, baseReader, nil)
		if releaseAS != nil {
			defer releaseAS()
		}
		baseAS = poolAS
	}
	if baseAS == nil {
		baseAS = evalFrontierStore.GetAccountStore(contractAddr)
	}
	vmCtx := NewAccountVmContext(AccountVmContextConfig{
		Address:                contractAddr,
		BaseAccountStore:       baseAS,
		MomentumStore:          evalFrontierStore,
		SporkHeight:            targetMA.Height,
		InclusionHeight:        incH,
		InclusionMomentumStore: evalFrontierStore,
		Params:                 params,
		EpochStats:             s.epochStats,
		ChainCache:             s.chainCache,
		StoreLoader:            s.effectiveStoreLoader(vctx, storeLoader),
	})
	defer vmCtx.Release()

	var genTx *chain.AccountBlockTransaction
	var rbCause error
	execErr := runSafe(func() error {
		var fErr error
		genTx, rbCause, fErr = s.vm.GenerateEmbeddedReceive(vmCtx, fromBlockHash, targetMA)
		return fErr
	})
	if execErr != nil {
		return nil, rbCause, execErr
	}
	if genTx != nil && frontierH > 0 {
		genTx.VerifiedFrontierHeight = frontierH
	}
	return genTx, rbCause, nil
}

// VerifyAndApplyContractReceive verifies an external ContractReceive block by
// running local GenerateEmbeddedReceive and comparing ChangesHash and Hash
// against external (spec/05 §4 #6, Issue #239):
//   - If local execution returns a fatal error (executionErr != nil, e.g. local
//     DB fault, pre-spork stall, or VM panic): returns
//     vmerr.AutoReceiveFailedGenerationMismatchError (IsValidationError == false).
//   - If local execution succeeds (executionErr == nil) and ChangesHash differs:
//     returns vmerr.AutoReceiveMismatchError wrapping ErrAutoReceiveChangesHashMismatch
//     (IsValidationError == true).
//   - If local execution succeeds and Hash differs: returns
//     vmerr.AutoReceiveMismatchError wrapping ErrAutoReceiveHashMismatch
//     (IsValidationError == true).
func (s *Supervisor) VerifyAndApplyContractReceive(
	vctx *verifier.Context,
	external *nom.AccountBlock,
	opts ApplyOptions,
) (*chain.AccountBlockTransaction, error) {
	if external == nil {
		return nil, vmerr.InternalError(nom.ErrNilAccountBlock)
	}
	if vctx == nil {
		return nil, vmerr.InternalError(chain.ErrNilStore)
	}
	if external.BlockType == nom.BlockTypeContractSend {
		return nil, vmerr.ErrABTypeInvalidExternal
	}
	if external.BlockType != nom.BlockTypeContractReceive {
		return nil, vmerr.ErrABTypeMustBeContract
	}

	if opts.InclusionHeight > 0 {
		vctx = vctx.WithInclusionHeight(opts.InclusionHeight)
	}

	if !opts.SkipVerify {
		if err := verifier.VerifyAccountBlock(vctx, external, opts.StrictPoW); err != nil {
			return nil, err
		}
	}

	// Cheap O(1) static pre-checks on external BEFORE running VM execution so
	// forged ContractReceive spam cannot trigger expensive contract methods
	// (e.g. Pillar.Update()).
	if !types.IsEmbeddedAddress(external.Address) {
		return nil, vmerr.ErrABTypeMustBeUser
	}
	if external.Hash == types.ZeroHash {
		return nil, vmerr.ErrABHashMissing
	}
	if external.ComputeHash() != external.Hash {
		return nil, vmerr.ErrABHashInvalid
	}
	if len(external.PublicKey) != 0 {
		return nil, vmerr.ErrABPublicKeyMustBeZero
	}
	if len(external.Signature) != 0 {
		return nil, vmerr.ErrABSignatureMustBeZero
	}
	if opts.ContractReceiveRules && (external.BasePlasma != 0 || external.TotalPlasma != 0) {
		return nil, vmerr.ErrABPlasmaMustBeZero
	}

	frontierStore, releaseFrontier, err := vctx.FrontierStore()
	if err != nil {
		return nil, vmerr.InternalError(err)
	}
	defer releaseFrontier()

	// Anchor contract AccountStore strictly at d_0.Previous() when descendants
	// are attached, else external.Previous() (matching verifier/account_block.go).
	linkPrevHH := external.Previous()
	if len(external.DescendantBlocks) > 0 {
		first := external.DescendantBlocks[0]
		if first == nil || first.Height == 0 {
			return nil, vmerr.DescendantVerifyError(vmerr.ErrABMHeightMissing)
		}
		linkPrevHH = first.Previous()
	}

	vmMomStore := frontierStore
	if opts.MomentumStore != nil {
		vmMomStore = opts.MomentumStore
	}
	params := s.effectiveParams(vctx)
	var frontierH uint64
	if hh, idErr := vmMomStore.Identifier(); idErr == nil {
		frontierH = hh.Height
	}
	incH := opts.InclusionHeight
	if incH == 0 {
		incH = vctx.InclusionHeight()
	}
	if incH == 0 && frontierH > 0 {
		incH = frontierH + 1
	}

	incMomStore := opts.InclusionMomentumStore
	accountFrontierStore := frontierStore
	var step0BaseReader storage.KVReader
	if incMomStore == nil && external.Address == types.AuthRegistryContract && incH > 0 {
		if opts.Step0Prepared {
			incMomStore = vmMomStore
			accountFrontierStore = vmMomStore
			step0BaseReader = vmMomStore.GetAccountStore(external.Address).KVReader()
		} else {
			step0Ov, _, sErr := s.PrepareStep0AuthOverlay(vmMomStore, incH)
			if sErr != nil {
				return nil, vmerr.InternalError(sErr)
			}
			if step0Ov != nil {
				defer storage.ReleaseOverlay(step0Ov)
				step0Store := vmMomStore.WithAccountOverlay(types.AuthRegistryContract, step0Ov)
				incMomStore = step0Store
				accountFrontierStore = step0Store
				step0BaseReader = step0Store.GetAccountStore(external.Address).KVReader()
			}
		}
	}

	baseAS, releaseAS, err := vctx.AccountStoreAtOverBase(accountFrontierStore, external.Address, linkPrevHH, step0BaseReader, nil)
	if err != nil {
		return nil, vmerr.InternalError(err)
	}
	if baseAS == nil {
		releaseAS()
		return nil, vmerr.ErrABPreviousMissing
	}
	defer releaseAS()

	vmCtx := NewAccountVmContext(AccountVmContextConfig{
		Address:                external.Address,
		BaseAccountStore:       baseAS,
		MomentumStore:          vmMomStore,
		Block:                  external.Copy(),
		SporkHeight:            external.MomentumAcknowledged.Height,
		InclusionHeight:        incH,
		InclusionMomentumStore: incMomStore,
		InclusionSporkMask:     opts.InclusionSporkMask,
		HasInclusionSporkMask:  opts.HasInclusionSporkMask,
		Params:                 params,
		EpochStats:             s.epochStats,
		ChainCache:             s.chainCache,
		StoreLoader:            s.effectiveStoreLoader(vctx, opts.StoreLoader),
	})
	defer vmCtx.Release()

	var generated *chain.AccountBlockTransaction
	execErr := runSafe(func() error {
		var fErr error
		generated, _, fErr = s.vm.GenerateEmbeddedReceive(vmCtx, external.FromBlockHash, external.MomentumAcknowledged)
		return fErr
	})
	if execErr != nil {
		// Issue #239: local generation failure MUST NOT be classified as a
		// peer validation error so honest peers are never falsely penalized.
		return nil, vmerr.NewAutoReceiveFailedGenerationMismatchError(vmerr.ErrAutoReceiveHashMismatch, execErr)
	}
	if generated == nil || generated.Block == nil {
		return nil, vmerr.NewAutoReceiveFailedGenerationMismatchError(vmerr.ErrAutoReceiveHashMismatch, vmerr.ErrVerifierInternal)
	}

	if external.ChangesHash != generated.Block.ChangesHash {
		return nil, vmerr.NewAutoReceiveMismatchError(
			vmerr.ErrAutoReceiveChangesHashMismatch,
			fmt.Sprintf("external=%s generated=%s", external.ChangesHash, generated.Block.ChangesHash),
		)
	}
	if external.Hash != generated.Block.Hash {
		return nil, vmerr.NewAutoReceiveMismatchError(
			vmerr.ErrAutoReceiveHashMismatch,
			fmt.Sprintf("external=%s generated=%s", external.Hash, generated.Block.Hash),
		)
	}

	if !opts.SkipVerify {
		verifyTx := &chain.AccountBlockTransaction{
			Block:   external,
			Changes: generated.Changes,
		}
		if err := verifier.VerifyAccountBlockTransaction(vctx, verifyTx, opts.ContractReceiveRules, opts.StrictPoW); err != nil {
			return nil, err
		}
	}

	outBlock := external.Copy()
	if opts.ContractReceiveRules {
		outBlock = generated.Block.Copy()
	}
	tx := &chain.AccountBlockTransaction{
		Block:                  outBlock,
		Changes:                generated.Changes,
		VerifiedFrontierHeight: frontierH,
	}

	return tx, nil
}

func (s *Supervisor) effectiveParams(vctx *verifier.Context) *common.ProtocolParams {
	if vctx != nil && vctx.Params() != nil {
		return vctx.Params()
	}
	return s.params
}

func (s *Supervisor) effectiveStoreLoader(vctx *verifier.Context, explicit verifier.MomentumStoreLoader) verifier.MomentumStoreLoader {
	if explicit != nil {
		return explicit
	}
	if vctx != nil && vctx.HasStoreLoader() {
		return vctx.MomentumStoreAt
	}
	return nil
}
