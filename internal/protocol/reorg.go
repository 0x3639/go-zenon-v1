package protocol

import (
	"context"
	"errors"
	"fmt"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// Reorg depth bound (spec/08 §2.2, spec/02 §5.3, spec/09 §3.7).
const MaxSideChainRollback = engine.LegacyMaxReorgDepth // 30

// Reorg and batch-admission sentinel errors (spec/08 §2.2, spec/09 §3.7).
var (
	ErrEmptyBatch             = errors.New("protocol: empty momentum batch")
	ErrBatchMisplaced         = errors.New("protocol: side-chain rollback depth exceeds allowed reorg bound or unknown ancestor")
	ErrBatchInconclusive      = errors.New("protocol: candidate side-chain does not strictly surpass canonical frontier height")
	ErrBatchNonContiguous     = errors.New("protocol: candidate momentum batch is not contiguous")
	ErrBatchRejectedCandidate = errors.New("protocol: candidate momentum batch contains previously rejected momentum")
)

// SideChainRejected is returned whenever a candidate batch or side-chain fails
// consensus/validation rules, attributing the rejection strictly to OriginPeer
// so ONLY OriginPeer is quarantined (spec/08 §2.2, spec/09 §3.7).
type SideChainRejected struct {
	OriginPeer   p2p.NodeID
	MomentumHash types.Hash
	Height       uint64
	Cause        error
}

func (e *SideChainRejected) Error() string {
	if e == nil {
		return "protocol: side-chain rejected"
	}
	return fmt.Sprintf("protocol: side-chain rejected from peer %s at height %d (%s): %v",
		e.OriginPeer.ShortHex(), e.Height, e.MomentumHash, e.Cause)
}

func (e *SideChainRejected) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.Cause
}

// IsSideChainRejected extracts *SideChainRejected from err when present.
func IsSideChainRejected(err error) (*SideChainRejected, bool) {
	var target *SideChainRejected
	if errors.As(err, &target) {
		return target, true
	}
	return nil, false
}

// ReorgConfig configures a ReorgManager.
type ReorgConfig struct {
	MomentumPool         *chain.MomentumPool
	NomStore             *storage.VersionedStore // optional: enables zero-reexecution canonical snapshot restore
	AccountPool          *chain.AccountPool      // optional: defaults to MomentumPool.AccountPool()
	MomentumVM           *supervisor.MomentumVM
	SealVerifier         engine.SealVerifier // optional
	Pipeline             *pipeline.Pipeline  // optional: used for Stage-2/3/4 batch import
	Quarantine           *PeerQuarantine
	Rejected             *RejectedCandidates
	EmbeddedReceiveCache *EmbeddedReceiveCache
	PeerAddr             func(p2p.NodeID) string // optional: resolves remoteAddr for subnet-bounded PeerQuarantine
	Params               *common.ProtocolParams
	Clock                common.Clock
	Logger               common.Logger
}

// ReorgOutcome reports the result of an ApplyBatch call.
type ReorgOutcome struct {
	Imported   int
	Reorged    bool
	RolledBack uint64
	NewHeight  uint64
	NewHash    types.Hash
}

// ReorgManager enforces Zenon's 30-block FinalityWatermark-clamped strict `>`
// longest-chain reorg protocol, pre-rollback validation, atomic canonical +
// AccountPool bit-for-bit restoration on mid-batch failure, and OriginPeer-only
// quarantine (spec/08 §2.2, spec/09 §3.7).
type ReorgManager struct {
	mp         *chain.MomentumPool
	nomStore   *storage.VersionedStore
	ap         *chain.AccountPool
	mvm        *supervisor.MomentumVM
	seal       engine.SealVerifier
	pipe       *pipeline.Pipeline
	quarantine *PeerQuarantine
	rejected   *RejectedCandidates
	embCache   *EmbeddedReceiveCache
	peerAddr   func(p2p.NodeID) string
	params     *common.ProtocolParams
	clock      common.Clock
	logger     common.Logger

	// testHookBeforeInsertLock, when non-nil, runs after the pre-L1 cooldown
	// scan and Stage-2/3 work and immediately before L1 AcquireInsert(). Tests
	// only (export_test.go); always nil in production.
	testHookBeforeInsertLock func()
}

// NewReorgManager constructs a ReorgManager with spec/08 §2.2 defaults.
func NewReorgManager(cfg ReorgConfig) (*ReorgManager, error) {
	if cfg.MomentumPool == nil || cfg.MomentumVM == nil {
		return nil, fmt.Errorf("protocol: MomentumPool and MomentumVM are required for ReorgManager")
	}
	ap := cfg.AccountPool
	if ap == nil {
		ap = cfg.MomentumPool.AccountPool()
	}
	params := cfg.Params
	if params == nil {
		params = cfg.MomentumVM.Supervisor().Params()
	}
	if params == nil {
		params = common.AlphanetParams()
	}
	clk := cfg.Clock
	if clk == nil {
		clk = common.RealClock{}
	}
	q := cfg.Quarantine
	if q == nil {
		q = NewPeerQuarantine(PeerQuarantineTTL, PeerQuarantineCap, clk)
	}
	rej := cfg.Rejected
	if rej == nil {
		rej = NewRejectedCandidates(RejectedCandidatesTTL, RejectedCandidatesCap, clk)
	}
	emb := cfg.EmbeddedReceiveCache
	if emb == nil {
		emb = NewEmbeddedReceiveCache(EmbeddedReceiveCacheCap, EmbeddedReceiveCacheMaxBytes, ImportDeferredCooldown, clk)
	}
	return &ReorgManager{
		mp:         cfg.MomentumPool,
		nomStore:   cfg.NomStore,
		ap:         ap,
		mvm:        cfg.MomentumVM,
		seal:       cfg.SealVerifier,
		pipe:       cfg.Pipeline,
		quarantine: q,
		rejected:   rej,
		embCache:   emb,
		peerAddr:   cfg.PeerAddr,
		params:     params,
		clock:      clk,
		logger:     cfg.Logger,
	}, nil
}

// Quarantine returns the ReorgManager's PeerQuarantine table.
func (rm *ReorgManager) Quarantine() *PeerQuarantine { return rm.quarantine }

// Rejected returns the ReorgManager's RejectedCandidates table.
func (rm *ReorgManager) Rejected() *RejectedCandidates { return rm.rejected }

// EmbeddedReceiveCache returns the ReorgManager's EmbeddedReceiveCache.
func (rm *ReorgManager) EmbeddedReceiveCache() *EmbeddedReceiveCache { return rm.embCache }

// EffectiveMaxReorgDepth returns the current FinalityWatermark-clamped max
// rollback depth at (frontierHeight, finalizedHeight).
func (rm *ReorgManager) EffectiveMaxReorgDepth(frontierHeight, finalizedHeight uint64) uint64 {
	if rm.seal != nil {
		return rm.seal.MaxReorgDepth(frontierHeight, finalizedHeight)
	}
	return engine.EffectiveMaxReorgDepth(frontierHeight, finalizedHeight)
}

// isValidationRejection reports whether err is a consensus/validation rejection
// that warrants recording the candidate hash and quarantining OriginPeer
// (strictly excluding ErrVerifierInternal, ImportDeferredError, context errors,
// and unknown-spork fail-closed halts).
func isValidationRejection(err error) bool {
	if err == nil {
		return false
	}
	if IsImportDeferred(err) || errors.Is(err, vmerr.ErrVerifierInternal) ||
		errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) ||
		errors.Is(err, chain.ErrUnknownActiveSpork) || errors.Is(err, chain.ErrCanonicalStateUncertain) {
		return false
	}
	if vmerr.IsValidationError(err) ||
		vmerr.IsBodyDeliveryError(err) ||
		errors.Is(err, engine.ErrMProducerInvalid) ||
		errors.Is(err, ErrBatchNonContiguous) ||
		errors.Is(err, ErrBatchRejectedCandidate) {
		return true
	}
	return false
}

// isPureHashCommittedHeaderVerdict reports whether err is on the strict
// explicit allow-list of pure, timeless header verdicts committed to by
// Momentum.ComputeHash() == Momentum.Hash (Phase 4 P4-04 final allow-list).
// Clock-dependent verdicts (ErrMTimestampInTheFuture), fields outside the
// version's hash preimage (e.g. V1 NextFusionPrice/NextWorkPrice wrapped via
// UncommittedBodyError), hash/signature/pubkey/producer verdicts, batch-shape
// errors, already-rejected hits, and uncommitted body-delivery errors are
// strictly excluded.
func isPureHashCommittedHeaderVerdict(err error) bool {
	return errors.Is(err, vmerr.ErrMVersionMissing) ||
		errors.Is(err, vmerr.ErrMVersionInvalid) ||
		errors.Is(err, vmerr.ErrMChainIdentifierMissing) ||
		errors.Is(err, vmerr.ErrMChainIdentifierMismatch) ||
		errors.Is(err, vmerr.ErrABChainIdentifierMissing) ||
		errors.Is(err, vmerr.ErrABChainIdentifierMismatch) ||
		errors.Is(err, vmerr.ErrMDataMustBeZero) ||
		errors.Is(err, vmerr.ErrMContentTooBig) ||
		errors.Is(err, vmerr.ErrMTimestampMissing) ||
		errors.Is(err, vmerr.ErrMTimestampNotIncreasing) ||
		errors.Is(err, vmerr.ErrMPrevHashMissing) ||
		errors.Is(err, vmerr.ErrMNotGenesis) ||
		errors.Is(err, vmerr.ErrMPreviousMissing) ||
		errors.Is(err, vmerr.ErrMMinimumValueInvalid) ||
		errors.Is(err, vmerr.ErrMFusionPriceMismatch) ||
		errors.Is(err, vmerr.ErrMWorkPriceMismatch) ||
		errors.Is(err, vmerr.ErrMChangesHashInvalid) ||
		errors.Is(err, vmerr.ErrMStaleAcknowledgement)
}

// shouldBlacklistMomentumHash enforces the strict three-part invariant before
// recording a momentum hash in rm.rejected:
//  1. !vmerr.IsBodyDeliveryError(err)
//  2. isPureHashCommittedHeaderVerdict(err)
//  3. m.ComputeHash() == m.Hash
func shouldBlacklistMomentumHash(m *nom.Momentum, err error) bool {
	if m == nil || m.Hash == types.ZeroHash || err == nil {
		return false
	}
	if vmerr.IsBodyDeliveryError(err) {
		return false
	}
	if !isPureHashCommittedHeaderVerdict(err) {
		return false
	}
	return m.ComputeHash() == m.Hash
}

func (rm *ReorgManager) rejectOrigin(origin p2p.NodeID, m *nom.Momentum, cause error) error {
	var hash types.Hash
	var height uint64
	if m != nil {
		hash = m.Hash
		height = m.Height
	}
	if shouldBlacklistMomentumHash(m, cause) {
		rm.rejected.Add(hash)
	}
	var remoteAddr string
	if rm.peerAddr != nil {
		remoteAddr = rm.peerAddr(origin)
	}
	rm.quarantine.QuarantinePeer(origin, remoteAddr, cause.Error())
	if rm.logger != nil {
		rm.logger.Warn("momentum batch rejected",
			"peer", origin.ShortHex(),
			"addr", remoteAddr,
			"height", height,
			"hash", hash.String(),
			"err", cause.Error(),
		)
	}
	return &SideChainRejected{
		OriginPeer:   origin,
		MomentumHash: hash,
		Height:       height,
		Cause:        cause,
	}
}

// validateBatchContiguity ensures batch is non-empty, every item has a non-nil
// Momentum with Height > 0, and adjacent items satisfy contiguous Height+1 and
// PreviousHash == prev.Hash links.
func validateBatchContiguity(batch []*nom.DetailedMomentum) (badIdx int, err error) {
	if len(batch) == 0 {
		return -1, ErrEmptyBatch
	}
	for i, dm := range batch {
		if dm == nil || dm.Momentum == nil || dm.Momentum.Height == 0 {
			return i, fmt.Errorf("%w: nil or height-0 momentum at index %d", ErrBatchNonContiguous, i)
		}
		if i > 0 {
			prev := batch[i-1].Momentum
			cur := dm.Momentum
			if cur.Height != prev.Height+1 || cur.PreviousHash != prev.Hash {
				return i, fmt.Errorf("%w: index %d (h=%d prev=%s) does not extend index %d (h=%d hash=%s)",
					ErrBatchNonContiguous, i, cur.Height, cur.PreviousHash, i-1, prev.Height, prev.Hash)
			}
		}
	}
	return -1, nil
}

// ApplyBatch validates and imports a contiguous batch of DetailedMomentums
// attributed to originPeer, executing either a direct frontier extension or a
// 30-block FinalityWatermark-clamped strict `>` longest-chain reorg.
func (rm *ReorgManager) ApplyBatch(
	ctx context.Context,
	originPeer p2p.NodeID,
	batch []*nom.DetailedMomentum,
) (ReorgOutcome, error) {
	return rm.applyBatchInternal(ctx, originPeer, batch, nil)
}

// ApplyBatchPreverified validates and imports a contiguous batch whose Stage-2
// stateless cryptographic verdicts have already been computed outside L1
// AcquireInsert() (P6-08).
func (rm *ReorgManager) ApplyBatchPreverified(
	ctx context.Context,
	originPeer p2p.NodeID,
	pre []*pipeline.PreverifiedDetailed,
) (ReorgOutcome, error) {
	if len(pre) == 0 {
		return ReorgOutcome{}, ErrEmptyBatch
	}
	batch := make([]*nom.DetailedMomentum, len(pre))
	for i, it := range pre {
		if it != nil {
			batch[i] = it.Detailed
		}
	}
	return rm.applyBatchInternal(ctx, originPeer, batch, pre)
}

func (rm *ReorgManager) applyBatchInternal(
	ctx context.Context,
	originPeer p2p.NodeID,
	batch []*nom.DetailedMomentum,
	pre []*pipeline.PreverifiedDetailed,
) (ReorgOutcome, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if badIdx, err := validateBatchContiguity(batch); err != nil {
		if errors.Is(err, ErrEmptyBatch) {
			return ReorgOutcome{}, err
		}
		var badMom *nom.Momentum
		if badIdx >= 0 && badIdx < len(batch) && batch[badIdx] != nil {
			badMom = batch[badIdx].Momentum
		}
		return ReorgOutcome{}, rm.rejectOrigin(originPeer, badMom, err)
	}

	// Fast O(1) check against previously rejected candidate hashes.
	for _, dm := range batch {
		if rm.rejected.Contains(dm.Momentum.Hash) {
			return ReorgOutcome{}, rm.rejectOrigin(originPeer, dm.Momentum, ErrBatchRejectedCandidate)
		}
	}

	// Pre-L1 deferred-import cooldown scan (30s ImportDeferredError without
	// quarantining the peer; spec/08 §2.2) over EVERY candidate, not only
	// batch[0] (LUP-193). It is scoped to direct frontier extensions: there
	// batch[0] cannot already be canonical, so a cooled-down batch[0] safely
	// defers the whole batch before any Stage-2/3 work, and a cooled-down
	// batch[k > 0] bounds Stage-2/3 to the importable prefix batch[:k]. Any
	// other shape (canonical lead, side chain) goes straight to applyLocked,
	// which trims the already-canonical lead BEFORE consulting cooldowns, so a
	// cooled-down hash that is already canonical never defers a valid reorg.
	//
	// This scan is only an optimisation: cooldowns can start or expire before
	// L1 is acquired (a concurrent Fetcher/Downloader import may defer a
	// candidate in between), so applyLocked re-checks them authoritatively.
	fastBatch, fastPre := batch, pre
	if batch[0].Momentum.Height == rm.mp.Height()+1 && batch[0].Momentum.PreviousHash == rm.mp.Hash() {
		deferIdx, deferErr := rm.firstDeferredCandidate(batch)
		if deferIdx == 0 {
			return ReorgOutcome{}, deferErr
		}
		if deferIdx > 0 {
			fastBatch = batch[:deferIdx]
			if pre != nil {
				fastPre = pre[:deferIdx]
			}
		}
	}

	// P6-08: Run Stage-2 parallel stateless pre-verification and Stage-3 MVCC
	// prefetch strictly OUTSIDE L1 AcquireInsert() on the fast frontier-extension
	// path, over the importable prefix only (never the cooled-down candidate).
	var readAhead *pipeline.ReadAheadCache
	if rm.pipe != nil &&
		fastBatch[0].Momentum.Height == rm.mp.Height()+1 &&
		fastBatch[0].Momentum.PreviousHash == rm.mp.Hash() {
		if fastPre == nil {
			var preErr error
			fastPre, preErr = rm.pipe.Preverify(ctx, fastBatch)
			if preErr != nil {
				return ReorgOutcome{}, preErr
			}
		}
		if len(fastBatch) <= pipeline.DefaultMaxBatchSize {
			if ra, raErr := rm.pipe.Prefetch(ctx, fastBatch); raErr == nil {
				readAhead = ra
			}
		}
	}

	nowUnix := uint64(rm.clock.Now().Unix())

	applyLocked := func() (ReorgOutcome, func(), *chain.AcknowledgementRequirement, error) {
		if rm.testHookBeforeInsertLock != nil {
			rm.testHookBeforeInsertLock()
		}
		rm.mp.AcquireInsert()
		defer rm.mp.ReleaseInsert()

		ourHeight := rm.mp.Height()
		ourHash := rm.mp.Hash()
		finalizedHeight := rm.mp.FinalizedHeight()

		// Fast path: batch directly extends the live canonical frontier. The
		// non-atomic fast path commits every importable segment and stops at
		// the first candidate still inside its cooldown, re-checked under L1
		// (LUP-193).
		if batch[0].Momentum.Height == ourHeight+1 && batch[0].Momentum.PreviousHash == ourHash {
			outcome, notifyFn, err := rm.applyFastPathLocked(ctx, originPeer, batch, fastPre, readAhead, ourHeight, nowUnix)
			return outcome, notifyFn, nil, err
		}

		// Side-chain / reorg path.
		if batch[0].Momentum.Height > ourHeight+1 {
			return ReorgOutcome{}, nil, nil, ErrBatchMisplaced
		}

		// Trim any leading prefix already present on our canonical chain.
		liveMS, releaseLive := rm.mp.GetFrontierMomentumStore()
		if liveMS == nil {
			return ReorgOutcome{}, nil, nil, chain.ErrMomentumPoolClosed
		}
		divIdx := 0
		for divIdx < len(batch) {
			canon, err := liveMS.IsCanonical(batch[divIdx].Momentum.Identifier())
			if err != nil {
				releaseLive()
				return ReorgOutcome{}, nil, nil, err
			}
			if !canon {
				break
			}
			divIdx++
		}
		releaseLive()

		if divIdx == len(batch) {
			// Entire batch is already canonical; does not strictly extend frontier.
			return ReorgOutcome{}, nil, nil, ErrBatchInconclusive
		}

		sideChain := batch[divIdx:]
		sideHead := sideChain[0]
		forkHH := sideHead.Momentum.Previous()

		if forkHH.Height > ourHeight {
			return ReorgOutcome{}, nil, nil, ErrBatchMisplaced
		}

		// Enforce 30-block reorg bound clamped dynamically by FinalityWatermark!
		rollbackDepth := ourHeight - forkHH.Height
		effectiveMax := rm.EffectiveMaxReorgDepth(ourHeight, finalizedHeight)
		if rollbackDepth > effectiveMax {
			return ReorgOutcome{}, nil, nil, fmt.Errorf("%w: depth=%d > max=%d (frontier=%d finalized=%d)",
				ErrBatchMisplaced, rollbackDepth, effectiveMax, ourHeight, finalizedHeight)
		}

		// Verify fork ancestor exists on our canonical chain.
		forkTarget, releaseFork, err := rm.mp.GetMomentumStoreAt(forkHH)
		if err != nil {
			if errors.Is(err, chain.ErrMomentumNotFound) {
				return ReorgOutcome{}, nil, nil, fmt.Errorf("%w: fork ancestor %s@%d not canonical",
					ErrBatchMisplaced, forkHH.Hash, forkHH.Height)
			}
			return ReorgOutcome{}, nil, nil, err
		}

		// Enforce strict longest-chain rule: batchTail.Height MUST be strictly > ourHeight!
		batchTail := sideChain[len(sideChain)-1].Momentum
		if batchTail.Height <= ourHeight {
			releaseFork()
			return ReorgOutcome{}, nil, nil, fmt.Errorf("%w: candidate tail height %d <= frontier height %d",
				ErrBatchInconclusive, batchTail.Height, ourHeight)
		}

		// Side-chain import is all-or-nothing, so a cooled-down candidate
		// anywhere in sideChain dooms the attempt. Defer right after the cheap
		// structural checks and BEFORE any cryptographic pre-validation
		// (VerifyMomentumStatic / VerifyMomentum / VerifySeal), canonical
		// snapshot or rollback, so a redelivered side chain costs zero crypto
		// and zero rollback/restore churn during the cooldown (LUP-193). The
		// already-canonical lead (batch[:divIdx]) is never re-executed and is
		// deliberately not consulted.
		if _, sideDeferErr := rm.firstDeferredCandidate(sideChain); sideDeferErr != nil {
			releaseFork()
			return ReorgOutcome{}, nil, nil, sideDeferErr
		}

		// Pre-validate static hashes/Ed25519 across the entire sideChain AND
		// validate sideHead against forkTarget (header verifier + seal verifier)
		// BEFORE rolling back any canonical state!
		for _, dm := range sideChain {
			if err := verifier.VerifyMomentumStatic(dm.Momentum); err != nil {
				releaseFork()
				return ReorgOutcome{}, nil, nil, rm.rejectOrigin(originPeer, dm.Momentum, err)
			}
		}
		forkVctx := verifier.NewStoreContext(forkTarget, rm.mp, nil, rm.params).
			WithMomentumStoreLoader(rm.mp.GetMomentumStoreAt)
		if err := verifier.VerifyMomentum(forkVctx, sideHead, nowUnix); err != nil {
			releaseFork()
			if isValidationRejection(err) {
				return ReorgOutcome{}, nil, nil, rm.rejectOrigin(originPeer, sideHead.Momentum, err)
			}
			return ReorgOutcome{}, nil, nil, err
		}
		if rm.seal != nil {
			if err := rm.seal.VerifySeal(forkTarget, sideHead.Momentum); err != nil {
				releaseFork()
				if isValidationRejection(err) {
					return ReorgOutcome{}, nil, nil, rm.rejectOrigin(originPeer, sideHead.Momentum, err)
				}
				return ReorgOutcome{}, nil, nil, err
			}
		}
		releaseFork()

		// Snapshot canonical momentums (forkHH.Height+1 .. ourHeight) AND full
		// AccountPool uncommitted state BEFORE mutating canonical storage!
		canonicalSnap, err := rm.snapshotCanonicalRangeLocked(forkHH.Height+1, ourHeight)
		if err != nil {
			return ReorgOutcome{}, nil, nil, err
		}

		// LUP-196: open the AccountPool reorg admission fence atomically with
		// the AccountPool snapshot. Until endWindow, no external admission
		// (RPC/P2P/AutoReceiver/ContractUpdater) can insert, and none whose
		// validation reads overlap this window can insert afterwards, so the
		// restore below never silently discards a block that reported success
		// and nothing is ever admitted against transient side-chain state.
		// Lock order: L1 (held) -> AccountPool.mu; admitters park on the fence
		// holding no locks, and this window never waits on them.
		var apSnap *chain.AccountPoolSnapshot
		windowOpen := false
		// endWindow lifts the fence once canonical state is settled (side
		// chain won, or canonical chain + AccountPool restored). windowOpen
		// is cleared only AFTER EndReorgWindow returns, so a panic inside the
		// AccountPool restore still poisons the fence below.
		endWindow := func(restore *chain.AccountPoolSnapshot) {
			if windowOpen {
				rm.ap.EndReorgWindow(restore)
				windowOpen = false
			}
		}
		// failWindow leaves the window WITHOUT reopening admission: canonical
		// state could not be restored, so the fence is poisoned and every
		// parked or later admission fails with fatalErr instead of being
		// validated against / inserted on top of a partially restored chain.
		failWindow := func(fatalErr error) {
			if windowOpen {
				windowOpen = false
				rm.ap.FailReorgWindow(fatalErr)
			}
		}
		if rm.ap != nil {
			apSnap = rm.ap.BeginReorgWindow()
			windowOpen = true
		}
		// Safety net: runs BEFORE the deferred ReleaseInsert (LIFO), so the
		// window is always strictly nested in L1. A panic inside the window
		// (after the canonical chain may already be rolled back) poisons the
		// fence and re-panics; an early error return before any rollback
		// simply closes it (nothing was mutated).
		defer func() {
			if r := recover(); r != nil {
				failWindow(fmt.Errorf("%w: panic inside momentum reorg window: %v", chain.ErrCanonicalStateUncertain, r))
				panic(r)
			}
			endWindow(nil)
		}()

		// Roll back canonical chain to forkHH.Height (deferring DeleteMomentum
		// notifications until AFTER L1 is released and the side-chain wins).
		delEv, err := rm.mp.RollbackToDeferred(forkHH.Height)
		if err != nil {
			if errors.Is(err, chain.ErrCanonicalStateUncertain) {
				failWindow(err)
			}
			return ReorgOutcome{}, nil, nil, err
		}

		// Import candidate side-chain sequentially (Stage 2/3/4 or direct),
		// deferring InsertMomentum/OnMomentumCommitted callbacks until after L1!
		imported, failedIdx, insNotify, importErr := rm.importContiguousLocked(ctx, sideChain, nowUnix, true)
		if importErr != nil || rm.mp.Height() <= ourHeight {
			if importErr == nil {
				importErr = ErrBatchInconclusive
			}

			// Restore canonical chain AND AccountPool bit-for-bit, discarding all
			// tentative delEv / insNotify callbacks so failed reorgs emit zero events!
			// The AccountPool restore and fence close are one critical section
			// (EndReorgWindow), taken before classifyImportError so quarantine
			// bookkeeping never runs with admitters parked on the fence. If the
			// canonical restore fails the chain is partially restored: poison
			// the fence (never reopen admission) and fail-stop upstream.
			if restoreErr := rm.restoreCanonicalLocked(forkHH.Height, canonicalSnap, nowUnix); restoreErr != nil {
				fatalErr := errors.Join(chain.ErrCanonicalStateUncertain, restoreErr, importErr)
				failWindow(fatalErr)
				return ReorgOutcome{}, nil, nil, fatalErr
			}
			if errors.Is(importErr, chain.ErrCanonicalStateUncertain) {
				// The import itself left state uncertain and is fatal upstream:
				// never reopen admission on top of it.
				failWindow(importErr)
				return ReorgOutcome{}, nil, nil, importErr
			}
			endWindow(apSnap)
			return ReorgOutcome{}, nil, nil, rm.classifyImportError(originPeer, sideChain, failedIdx, ourHeight, importErr)
		}

		// Side-chain succeeded and strictly surpassed old frontier height: the
		// new canonical state is final, so lift the admission fence.
		endWindow(nil)

		// Capture AcknowledgementRequirement under L1 so AccountPool pruning
		// (which fires AccountPool listeners) runs strictly after L1 release.
		var pruneReq *chain.AcknowledgementRequirement
		if rm.ap != nil {
			ms, rel := rm.mp.GetFrontierMomentumStore()
			if ms != nil {
				if req, reqErr := chain.NewAcknowledgementRequirement(ms); reqErr == nil && req.Active() {
					pruneReq = req
				}
				rel()
			}
		}

		notifyFn := func() {
			delEv.Notify()
			if insNotify != nil {
				insNotify()
			}
		}

		return ReorgOutcome{
			Imported:   imported,
			Reorged:    rollbackDepth > 0,
			RolledBack: rollbackDepth,
			NewHeight:  rm.mp.Height(),
			NewHash:    rm.mp.Hash(),
		}, notifyFn, pruneReq, nil
	}

	outcome, notifyFn, pruneReq, err := applyLocked()

	// Unlock-Before-Callback Law (spec/02 §6): invoke ALL MomentumPool,
	// AccountPool, and OnMomentumCommitted callbacks strictly AFTER L1
	// AcquireInsert() has been released!
	if notifyFn != nil {
		notifyFn()
	}
	if rm.ap != nil && pruneReq != nil && pruneReq.Active() {
		rm.ap.PruneStaleUncommitted(pruneReq)
	}
	return outcome, err
}

// firstDeferredCandidate returns the index of the first candidate in batch
// whose hash is inside its local deferred-import cooldown, together with the
// matching *ImportDeferredError, or (-1, nil) when no candidate is cooling down.
// It never refreshes a cooldown and never quarantines the serving peer.
func (rm *ReorgManager) firstDeferredCandidate(batch []*nom.DetailedMomentum) (int, *ImportDeferredError) {
	for i, dm := range batch {
		if inCD, rem := rm.embCache.InCooldown(dm.Momentum.Hash); inCD {
			return i, &ImportDeferredError{
				MomentumHash: dm.Momentum.Hash,
				RetryAfter:   rem,
			}
		}
	}
	return -1, nil
}

// applyFastPathLocked imports a batch that directly extends the canonical
// frontier. Callers MUST hold L1 AcquireInsert(). pre (optional) holds Stage-2
// verdicts for a prefix of batch, and readAhead (optional) is the Stage-3 cache
// anchored at the frontier batch[0] extends.
//
// Deferred-import cooldowns are re-checked here under L1 (LUP-193): a
// concurrent importer may have deferred a candidate after this call's pre-L1
// scan, and a cooldown may expire while an earlier segment commits. The batch
// is therefore imported segment by segment, re-checking cooldowns over the
// remaining candidates before each segment:
//   - a cooled-down candidate at the head of the remainder stops the import and
//     returns *ImportDeferredError with the RetryAfter computed at that moment,
//     after every earlier segment committed (never a stale pre-commit value);
//   - a cooled-down candidate later in the remainder bounds the next segment;
//   - once a cooldown has expired the remainder keeps importing in this call
//     instead of reporting a deferral that no longer holds.
//
// Committed segments stay committed (non-atomic fast path). The returned
// notifyFn fires their callbacks in commit order and MUST be invoked only after
// L1 is released.
func (rm *ReorgManager) applyFastPathLocked(
	ctx context.Context,
	originPeer p2p.NodeID,
	batch []*nom.DetailedMomentum,
	pre []*pipeline.PreverifiedDetailed,
	readAhead *pipeline.ReadAheadCache,
	frontierHeight uint64,
	nowUnix uint64,
) (ReorgOutcome, func(), error) {
	var (
		imported int
		notifies []func()
		err      error
	)
	for start := 0; start < len(batch); {
		deferIdx, deferErr := rm.firstDeferredCandidate(batch[start:])
		if deferIdx == 0 {
			err = deferErr
			break
		}
		end := len(batch)
		if deferIdx > 0 {
			end = start + deferIdx
		}
		// Stage-2 verdicts may cover only a prefix of batch (computed outside
		// L1 for the then-importable prefix); split there so pre-verified and
		// fully verified segments never mix.
		var segPre []*pipeline.PreverifiedDetailed
		if start < len(pre) {
			end = min(end, len(pre))
			segPre = pre[start:end]
		}
		// readAhead is anchored at the pre-import frontier: valid for the first
		// segment only.
		segReadAhead := readAhead
		if start > 0 {
			segReadAhead = nil
		}
		seg := batch[start:end]
		n, failedIdx, notifyFn, segErr := rm.importFastPathLocked(ctx, seg, segPre, segReadAhead, nowUnix)
		imported += n
		if notifyFn != nil {
			notifies = append(notifies, notifyFn)
		}
		if segErr != nil {
			err = rm.classifyImportError(originPeer, seg, failedIdx, frontierHeight, segErr)
			break
		}
		start = end
	}

	var notifyFn func()
	switch len(notifies) {
	case 0:
	case 1:
		notifyFn = notifies[0]
	default:
		notifyFn = func() {
			for _, fn := range notifies {
				fn()
			}
		}
	}
	return ReorgOutcome{
		Imported:  imported,
		Reorged:   false,
		NewHeight: rm.mp.Height(),
		NewHash:   rm.mp.Hash(),
	}, notifyFn, err
}

func (rm *ReorgManager) classifyImportError(
	originPeer p2p.NodeID,
	batch []*nom.DetailedMomentum,
	failedIdx int,
	frontierHeight uint64,
	err error,
) error {
	var failMom *nom.DetailedMomentum
	if failedIdx >= 0 && failedIdx < len(batch) {
		failMom = batch[failedIdx]
	} else if len(batch) > 0 {
		failMom = batch[0]
	}

	// Detect far-embedded-receive deferral (frontier - MA >= 360) on local
	// transient errors: apply 30s cooldown WITHOUT quarantining OriginPeer!
	if failMom != nil && failMom.Momentum != nil && errors.Is(err, vmerr.ErrVerifierInternal) {
		for _, blk := range failMom.AccountBlocks {
			if blk != nil && types.IsEmbeddedAddress(blk.Address) &&
				IsFarEmbeddedAck(frontierHeight, blk.MomentumAcknowledged.Height) {
				return rm.embCache.MarkDeferred(failMom.Momentum.Hash, err)
			}
		}
	}

	if isValidationRejection(err) {
		var m *nom.Momentum
		if failMom != nil {
			m = failMom.Momentum
		}
		return rm.rejectOrigin(originPeer, m, err)
	}
	return err
}

func (rm *ReorgManager) importFastPathLocked(
	ctx context.Context,
	batch []*nom.DetailedMomentum,
	pre []*pipeline.PreverifiedDetailed,
	readAhead *pipeline.ReadAheadCache,
	nowUnix uint64,
) (imported int, failedIdx int, notifyFn func(), err error) {
	if rm.pipe != nil && len(pre) == len(batch) {
		res, pErr := rm.pipe.ExecutePreverified(ctx, pre, pipeline.ImportOptions{
			NowUnix:        nowUnix,
			SkipInsertLock: true,
			AtomicChunk:    false,
			ReadAhead:      readAhead,
		})
		return res.Imported, res.FirstFailedIndex, res.DeferredNotify, pErr
	}
	return rm.importContiguousLocked(ctx, batch, nowUnix, false)
}

func (rm *ReorgManager) importContiguousLocked(
	ctx context.Context,
	batch []*nom.DetailedMomentum,
	nowUnix uint64,
	atomicChunk bool,
) (imported int, failedIdx int, notifyFn func(), err error) {
	if rm.pipe != nil {
		res, pErr := rm.pipe.ImportBatch(ctx, batch, pipeline.ImportOptions{
			NowUnix:        nowUnix,
			SkipInsertLock: true,
			AtomicChunk:    atomicChunk,
		})
		return res.Imported, res.FirstFailedIndex, res.DeferredNotify, pErr
	}

	var deferred chain.DeferredChainEvents
	for i, dm := range batch {
		if err := ctx.Err(); err != nil {
			return imported, i, deferred.Notify, err
		}
		ms, release := rm.mp.GetFrontierMomentumStore()
		if ms == nil {
			return imported, i, deferred.Notify, chain.ErrMomentumPoolClosed
		}
		tx, applyErr := rm.mvm.ApplyMomentum(ms, dm, supervisor.ApplyMomentumOptions{
			NowUnix:      nowUnix,
			SealVerifier: rm.seal,
			StoreLoader:  rm.mp.GetMomentumStoreAt,
		})
		release()
		if applyErr != nil {
			return imported, i, deferred.Notify, applyErr
		}
		ev, addErr := rm.mp.AddMomentumTransactionDeferred(tx)
		if addErr != nil {
			return imported, i, deferred.Notify, addErr
		}
		deferred.Append(ev)
		imported++
	}
	return imported, -1, deferred.Notify, nil
}

type canonicalMomentumSnap struct {
	detailed     *nom.DetailedMomentum
	forwardPatch *storage.Patch // nil if NomStore was not supplied
}

func (rm *ReorgManager) snapshotCanonicalRangeLocked(fromHeight, toHeight uint64) ([]canonicalMomentumSnap, error) {
	if fromHeight > toHeight {
		return nil, nil
	}
	ms, release := rm.mp.GetFrontierMomentumStore()
	if ms == nil {
		return nil, chain.ErrMomentumPoolClosed
	}
	defer release()

	snaps := make([]canonicalMomentumSnap, 0, toHeight-fromHeight+1)
	for h := fromHeight; h <= toHeight; h++ {
		m, err := ms.ByHeight(h)
		if err != nil {
			return nil, err
		}
		if m == nil {
			return nil, fmt.Errorf("protocol: missing canonical momentum at height %d during reorg snapshot", h)
		}
		blocks, err := LoadMomentumAccountBlocks(ms, m)
		if err != nil {
			return nil, err
		}
		var fwd *storage.Patch
		if rm.nomStore != nil {
			p, pErr := rm.nomStore.GetForwardPatch(h)
			if pErr == nil {
				fwd = p
			}
		}
		snaps = append(snaps, canonicalMomentumSnap{
			detailed: &nom.DetailedMomentum{
				Momentum:      m.Copy(),
				AccountBlocks: blocks,
			},
			forwardPatch: fwd,
		})
	}
	return snaps, nil
}

// restoreCanonicalLocked re-commits the snapshotted canonical range on top of
// forkHeight. The AccountPool snapshot is restored by the caller through
// AccountPool.EndReorgWindow so restore + fence close are atomic (LUP-196).
func (rm *ReorgManager) restoreCanonicalLocked(
	forkHeight uint64,
	snaps []canonicalMomentumSnap,
	nowUnix uint64,
) error {
	// Use deferred rollback/add so speculative rollback + canonical restore
	// never fires spurious DeleteMomentum/InsertMomentum callbacks.
	if _, err := rm.mp.RollbackToDeferred(forkHeight); err != nil {
		return fmt.Errorf("rollback failed side-chain to %d: %w", forkHeight, err)
	}
	for _, sc := range snaps {
		var tx *chain.MomentumTransaction
		if sc.forwardPatch != nil {
			tx = &chain.MomentumTransaction{
				Detailed: sc.detailed,
				Changes:  sc.forwardPatch,
			}
		} else {
			ms, release := rm.mp.GetFrontierMomentumStore()
			if ms == nil {
				return chain.ErrMomentumPoolClosed
			}
			var err error
			tx, err = rm.mvm.ApplyMomentum(ms, sc.detailed, supervisor.ApplyMomentumOptions{
				NowUnix:          nowUnix,
				SkipHeaderVerify: true,
				SkipBlockVerify:  true,
				StoreLoader:      rm.mp.GetMomentumStoreAt,
			})
			release()
			if err != nil {
				return fmt.Errorf("re-execute canonical height %d: %w", sc.detailed.Momentum.Height, err)
			}
		}
		if _, err := rm.mp.AddMomentumTransactionDeferred(tx); err != nil {
			return fmt.Errorf("re-commit canonical height %d: %w", sc.detailed.Momentum.Height, err)
		}
	}
	return nil
}
