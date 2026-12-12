// Package pipeline implements Zenon's 4-stage multi-core sync pipeline
// (spec/02 §4.2, spec/09 §3.7, OWNERSHIP.tsv):
//
//   - Stage 1: Pipelined batch feeder splitting incoming DetailedMomentums into
//     chunks of up to MaxBatchSize (256) momentums.
//   - Stage 2: Parallel stateless pre-verification worker pool (GOMAXPROCS
//     workers, zero DB locks) computing structural correspondence, Momentum hash
//     and Ed25519 verdicts, and AccountBlock hash/Ed25519/PoW verdicts,
//     attaching them to each item WITHOUT aborting out-of-order so Stage 4
//     evaluates all checks in 100% identical error precedence to serial import.
//   - Stage 3: Parallel MVCC FrontierView state prefetcher (4..8 reader
//     goroutines) concurrently loading touched account frontiers, balances,
//     mailboxes, and referenced FromBlockHash send blocks into a batch-scoped,
//     (anchorHeight, anchorHash)-tagged ReadAheadCache without mutating shared
//     HotStateCache outside L1 AcquireInsert().
//   - Stage 4: Deterministic single-writer state execution under
//     MomentumPool.AcquireInsert(), running Supervisor + MomentumVM over an
//     in-memory staging FlatOverlay and coalesced MomentumPool.CommitCoalescedBatch
//     group commits (up to 256 momentums per KVBatch under opMu), flushing
//     immediately at any spork activation boundary, halting fail-closed at
//     enforcementHeight - 1 if an unimplemented spork activates, and delivering
//     all ChainEventListener/AccountPool/OnMomentumCommitted callbacks strictly
//     outside both opMu and L1 AcquireInsert().
package pipeline

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"runtime"
	"slices"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/crypto/zkverify"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// Pipeline sizing defaults (spec/02 §4.2, OWNERSHIP.tsv).
const (
	DefaultMaxBatchSize    = 256
	MinPrefetchWorkers     = 4
	DefaultPrefetchWorkers = 8
	MaxPrefetchWorkers     = 8
	defaultStreamQueueCap  = 4
)

// Pipeline sentinel errors.
var (
	ErrNilPipelineConfig = errors.New("pipeline: MomentumPool and MomentumVM are required")
	ErrPipelineStopped   = errors.New("pipeline: stopped")
	ErrPipelineRunning   = errors.New("pipeline: already started")
)

// Config configures a 4-stage sync Pipeline.
type Config struct {
	// MomentumPool is required; Stage 4 acquires AcquireInsert() per chunk.
	MomentumPool *chain.MomentumPool
	// NomStore is optional. When provided (matching MomentumPool's underlying
	// VersionedStore), Stage 4 stages up to MaxBatchSize heights in a single
	// coalesced BatchCommitter KVBatch. When nil, Stage 4 commits each height
	// via MomentumPool.AddMomentumTransaction.
	NomStore *storage.VersionedStore
	// HotCache is optional and retained for config compatibility; Stage 3
	// NEVER mutates HotStateCache outside L1 AcquireInsert() (OWNERSHIP.tsv:9),
	// leaving HotStateCache updates solely to VersionedStore's atomic
	// commit/pop seqlock under opMu.
	HotCache *storage.HotStateCache
	// MomentumVM is required for deterministic state transition execution.
	MomentumVM *supervisor.MomentumVM
	// SealVerifier is REQUIRED: Stage 4 passes it to MomentumVM.ApplyMomentum,
	// which only then runs verifier.VerifyMomentumTransaction (momentum hash,
	// Ed25519 signature, and producer / consensus seal, i.e. DPoS producer
	// election for LegacyDposV1). New rejects a nil or typed-nil SealVerifier
	// with engine.ErrSealVerifierRequired unless
	// InsecureSkipSealVerificationForTesting is set.
	SealVerifier engine.SealVerifier
	// InsecureSkipSealVerificationForTesting permits a nil SealVerifier, in
	// which case Stage 4 imports momentums WITHOUT authenticating them: the
	// momentum hash, Ed25519 signature and producer election are all left
	// unchecked. It exists solely for tests whose fixtures are not produced by
	// an elected producer. Production code MUST NOT set it. Setting it
	// together with a non-nil SealVerifier is rejected with
	// engine.ErrSealVerifierConflict.
	InsecureSkipSealVerificationForTesting bool
	// Params overrides MomentumVM.Supervisor().Params() when non-nil.
	Params *common.ProtocolParams
	// Clock supplies local wall-clock time for verifier.VerifyMomentum.
	Clock common.Clock
	// MaxBatchSize caps momentums per Stage-1/Stage-4 coalesced chunk (default 256).
	MaxBatchSize int
	// PreverifyWorkers sets Stage-2 parallelism (default GOMAXPROCS).
	PreverifyWorkers int
	// PrefetchWorkers sets Stage-3 MVCC reader parallelism (clamped [4, 8], default 8).
	PrefetchWorkers int
	// OnMomentumCommitted is optionally invoked strictly outside opMu and L1
	// AcquireInsert() for each committed momentum (on both coalesced and direct paths).
	OnMomentumCommitted func(m *nom.Momentum)
}

// ImportOptions tunes per-batch execution behavior.
type ImportOptions struct {
	// NowUnix overrides Clock.Now().Unix() when > 0 so deterministic tests can
	// compare serial and pipelined runs with identical wall-clock timestamps.
	NowUnix uint64
	// SkipInsertLock indicates the caller already holds MomentumPool.AcquireInsert()
	// (e.g., ReorgManager coordinating rollback + side-chain import atomically).
	// When true, all ChainEventListener, AccountPool, and OnMomentumCommitted
	// notifications are deferred into ImportResult.DeferredNotify so the caller
	// fires them strictly after ReleaseInsert() (or discards them on rollback).
	SkipInsertLock bool
	// AtomicChunk guarantees all-or-nothing chunk execution: if any momentum in
	// the chunk fails (even after an intermediate spork-boundary flush), the
	// chunk is rolled back cleanly to its pre-chunk height and zero callbacks
	// fire. Default (false) commits the valid prefix before the failing
	// momentum, matching serial one-by-one import bit-for-bit.
	AtomicChunk bool
	// ReadAhead optionally supplies a pre-warmed Stage-3 ReadAheadCache computed
	// outside L1 AcquireInsert() (verified against baseView's anchor height/hash).
	ReadAhead *ReadAheadCache
}

// ImportResult summarizes a completed or partially completed batch import.
type ImportResult struct {
	Imported         int
	LastHeight       uint64
	LastHash         types.Hash
	FirstFailedIndex int // -1 if all momentums succeeded
	PreverifiedCount int
	PrefetchedKeys   int
	CoalescedCommits int
	// DeferredNotify is populated when ImportOptions.SkipInsertLock is true and
	// delivers all MomentumPool ChainEventListener, AccountPool, and
	// OnMomentumCommitted callbacks. Callers MUST invoke it strictly after
	// releasing L1 AcquireInsert() (or discard it if the batch is rolled back).
	DeferredNotify func()
}

// -----------------------------------------------------------------------------
// Stage 2: Parallel Stateless Pre-Verification (Zero DB Locks)
// -----------------------------------------------------------------------------

// PreverifiedDetailed binds Stage-2 stateless cryptographic and structural
// verdicts to an exact *nom.DetailedMomentum without mutating it or aborting
// out-of-order (spec/02 §4.2, spec/09 §3.7).
type PreverifiedDetailed struct {
	Detailed    *nom.DetailedMomentum
	Preverified *verifier.PreverifiedMomentum
	StructErr   error
}

// ValidateStructuralCorrespondence verifies positional 1:1 correspondence
// between Momentum.Content headers and DetailedMomentum.AccountBlocks (P4-04):
// wraps mismatches with vmerr.UncommittedBodyError so ReorgManager quarantines
// the bad peer WITHOUT blacklisting the canonical Momentum.Hash.
func ValidateStructuralCorrespondence(dm *nom.DetailedMomentum) error {
	if dm == nil || dm.Momentum == nil {
		return vmerr.ErrMMissing
	}
	m := dm.Momentum
	if len(m.Content) != len(dm.AccountBlocks) {
		return vmerr.UncommittedBodyError(fmt.Errorf("momentum content headers (%d) != account blocks (%d)",
			len(m.Content), len(dm.AccountBlocks)))
	}
	for i, hdr := range m.Content {
		blk := dm.AccountBlocks[i]
		if blk == nil {
			return vmerr.UncommittedBodyError(fmt.Errorf("nil account block at index %d", i))
		}
		if blk.Header() != hdr {
			return vmerr.UncommittedBodyError(fmt.Errorf("account block %d header mismatch", i))
		}
	}
	return nil
}

type stage2PreverifyEnv struct {
	view       *storage.FrontierView
	sporkIdx   *chain.SporkIndex
	keyCache   *chain.ActiveKeyCache
	params     *common.ProtocolParams
	allowStark bool
}

func shouldAllowStage2StarkPreverify(
	dm *nom.DetailedMomentum,
	structErr error,
	pm *verifier.PreverifiedMomentum,
	params *common.ProtocolParams,
) bool {
	if structErr != nil || dm == nil || dm.Momentum == nil || pm == nil || !pm.HashOK || !pm.SigOK {
		return false
	}
	maxProofWitnessBytes := uint64(crypto.MaxSingleProofWitnessBytes) * 4
	if params != nil && params.Config().Phase1AMaxProofWitnessBytes > 0 {
		maxProofWitnessBytes = uint64(params.Config().Phase1AMaxProofWitnessBytes)
	}
	var totalWitness uint64
	hasWitness := false
	for _, blk := range dm.AccountBlocks {
		if blk != nil && len(blk.ProofWitness) > 0 {
			hasWitness = true
			totalWitness += uint64(len(blk.ProofWitness))
			if totalWitness > maxProofWitnessBytes {
				return false
			}
		}
	}
	return hasWitness
}

func preverifySingleBlockStage2(blk *nom.AccountBlock, incHeight uint64, env stage2PreverifyEnv) *verifier.PreverifiedBlock {
	var isPostSunset bool
	if env.sporkIdx != nil && incHeight > 1 {
		isPostSunset = (env.sporkIdx.SporkMaskAt(incHeight) & common.SporkBitLegacyCryptoSunset) != 0
	}
	pv := verifier.PreverifyAccountBlockWithView(blk, env.view, incHeight, isPostSunset, env.keyCache)
	sigVerified := pv != nil && pv.HashOK && pv.SigOK &&
		(pv.ValidMask&(verifier.PreverifyAuthSig|verifier.PreverifySig)) != 0 &&
		(blk == nil || blk.Difficulty == 0 || (pv.ValidMask&verifier.PreverifyPoW != 0 && pv.PoWOK))
	if env.allowStark &&
		sigVerified &&
		env.view != nil &&
		blk != nil &&
		blk.Version >= 2 &&
		len(blk.ProofWitness) > 0 &&
		len(blk.ProofWitness) <= crypto.MaxSingleProofWitnessBytes &&
		blk.BlockType == nom.BlockTypeUserSend &&
		blk.ToAddress == types.AuthRegistryContract &&
		len(blk.Data) >= 4 {
		var sel [4]byte
		copy(sel[:], blk.Data[:4])
		if sel == auth_registry.SelectorRescueWithPoKoS {
			var param auth_registry.RescueWithPoKoSParam
			if err := auth_registry.ABI().UnpackMethod(&param, "RescueWithPoKoS", blk.Data); err == nil {
				roMS := chain.NewMomentumStoreReader(env.view, nil, env.sporkIdx, nil)
				var expectedNonce uint64
				if rec, hasRec, rErr := roMS.EffectiveAuthRecordAt(param.TargetAddress, incHeight); rErr == nil && hasRec {
					expectedNonce = rec.RotationNonce
				}
				chainID := blk.ChainIdentifier
				if chainID == 0 && env.params != nil {
					chainID = env.params.ChainIdentifier()
				}
				genesisHash := auth_registry.ResolveGenesisHash(roMS, env.params)
				popIn := auth_registry.AuthPopInput{
					ChainIdentifier:       chainID,
					GenesisMomentumHash:   genesisHash,
					OpByte:                auth_registry.AuthPopOpRescuePoKoS,
					TargetAddress:         param.TargetAddress,
					SenderAddress:         blk.Address,
					SenderHeight:          blk.Height,
					ExpectedRotationNonce: expectedNonce,
					PrevActivePubKeyHash:  types.ZeroHash,
					AlgId:                 param.AlgId,
					NewPublicKeyRaw:       param.NewPublicKey,
				}
				if auth_registry.VerifyAuthPopSignature(popIn, param.NewKeyPopSignature) == nil {
					if hasExp, expPK, rErr := auth_registry.ResolveLegacyEd25519Exposure(roMS, nil, param.TargetAddress); rErr == nil {
						pi := zkverify.PoKoSPublicInputs{
							GenesisHash:     genesisHash,
							ChainIdentifier: chainID,
							TargetAddress:   param.TargetAddress,
							HasExposedPK:    hasExp,
							ExpectedPubKeyA: expPK,
							PopDigest:       auth_registry.AuthPopDigest(popIn),
						}
						_ = auth_registry.PreverifyAndCachePoKoSProof(pi, blk.ProofWitness)
					}
				}
			}
		}
	}
	return pv
}

// PreverifyDetailedMomentum executes Stage-2 stateless cryptographic checks on
// dm outside all DB locks, attaching pointer-bound verdicts to Preverified.
// Never aborts out-of-order: Stage 4 consults Preverified at the exact verifier
// check step so error precedence matches serial verification 100%.
func PreverifyDetailedMomentum(dm *nom.DetailedMomentum, params *common.ProtocolParams) *PreverifiedDetailed {
	return preverifyDetailedMomentumWithEnv(dm, stage2PreverifyEnv{params: params})
}

func preverifyDetailedMomentumWithEnv(dm *nom.DetailedMomentum, env stage2PreverifyEnv) *PreverifiedDetailed {
	out := &PreverifiedDetailed{
		Detailed:  dm,
		StructErr: ValidateStructuralCorrespondence(dm),
	}
	if dm == nil || dm.Momentum == nil {
		return out
	}
	params := env.params
	if params == nil {
		params = common.AlphanetParams()
		env.params = params
	}

	pm := verifier.PreverifyMomentumWithCache(dm.Momentum, env.keyCache)
	env.allowStark = shouldAllowStage2StarkPreverify(dm, out.StructErr, pm, params)
	if len(dm.AccountBlocks) > 0 {
		pm.Blocks = make(map[*nom.AccountBlock]*verifier.PreverifiedBlock, len(dm.AccountBlocks))
		contractRules := vmerr.ContractReceiveRulesActiveWithParams(params, dm.Momentum.Height)
		// Iterative explicit stack guarantees O(1) Go stack depth up to MaxDescendantDepth.
		stack := make([]*nom.AccountBlock, 0, len(dm.AccountBlocks))
		for _, blk := range dm.AccountBlocks {
			if blk != nil {
				stack = append(stack, blk)
			}
		}
		for len(stack) > 0 {
			blk := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if _, seen := pm.Blocks[blk]; seen {
				continue
			}
			// Pre-verify all non-ContractSend blocks, and also ContractSend descendants
			// once post-14,567,887 contract receive rules enforce descendant hashes.
			if blk.BlockType != nom.BlockTypeContractSend || contractRules {
				pm.Blocks[blk] = preverifySingleBlockStage2(blk, dm.Momentum.Height, env)
			}
			if len(blk.DescendantBlocks) > 0 {
				for _, desc := range blk.DescendantBlocks {
					if desc != nil {
						stack = append(stack, desc)
					}
				}
			}
		}
	}
	out.Preverified = pm
	return out
}

const minParallelSingleMomentumBlocks = 64

// preverifyDetailedMomentumParallel executes Stage-2 stateless cryptographic
// checks on a single DetailedMomentum, fanning out per-block PreverifyAccountBlock
// across up to workers goroutines when the momentum carries many blocks (e.g.
// 1,000–1,200 blocks under 100+ TPS Dynamic Plasma).
func preverifyDetailedMomentumParallel(
	ctx context.Context,
	dm *nom.DetailedMomentum,
	env stage2PreverifyEnv,
	workers int,
) (*PreverifiedDetailed, error) {
	if workers <= 1 || dm == nil || dm.Momentum == nil || len(dm.AccountBlocks) < minParallelSingleMomentumBlocks {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		return preverifyDetailedMomentumWithEnv(dm, env), nil
	}
	params := env.params
	if params == nil {
		params = common.AlphanetParams()
		env.params = params
	}

	out := &PreverifiedDetailed{
		Detailed:  dm,
		StructErr: ValidateStructuralCorrespondence(dm),
	}
	pm := verifier.PreverifyMomentumWithCache(dm.Momentum, env.keyCache)
	env.allowStark = shouldAllowStage2StarkPreverify(dm, out.StructErr, pm, params)
	contractRules := vmerr.ContractReceiveRulesActiveWithParams(params, dm.Momentum.Height)

	seen := make(map[*nom.AccountBlock]struct{}, len(dm.AccountBlocks))
	targets := make([]*nom.AccountBlock, 0, len(dm.AccountBlocks))
	stack := make([]*nom.AccountBlock, 0, len(dm.AccountBlocks))
	for _, blk := range dm.AccountBlocks {
		if blk != nil {
			stack = append(stack, blk)
		}
	}
	for len(stack) > 0 {
		blk := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if _, ok := seen[blk]; ok {
			continue
		}
		seen[blk] = struct{}{}
		if blk.BlockType != nom.BlockTypeContractSend || contractRules {
			targets = append(targets, blk)
		}
		for _, desc := range blk.DescendantBlocks {
			if desc != nil {
				stack = append(stack, desc)
			}
		}
	}

	pm.Blocks = make(map[*nom.AccountBlock]*verifier.PreverifiedBlock, len(targets))
	if len(targets) < minParallelSingleMomentumBlocks {
		for _, blk := range targets {
			pm.Blocks[blk] = preverifySingleBlockStage2(blk, dm.Momentum.Height, env)
		}
		out.Preverified = pm
		return out, nil
	}

	if workers > len(targets) {
		workers = len(targets)
	}
	verdicts := make([]*verifier.PreverifiedBlock, len(targets))
	tg, err := common.NewBoundedTaskGroup(ctx, workers)
	if err != nil {
		return nil, err
	}
	chunkSize := (len(targets) + workers - 1) / workers
	var doneWg sync.WaitGroup
	for w := 0; w < workers; w++ {
		start := w * chunkSize
		if start >= len(targets) {
			break
		}
		end := start + chunkSize
		if end > len(targets) {
			end = len(targets)
		}
		doneWg.Add(1)
		if !tg.Go(func(wctx context.Context) {
			defer doneWg.Done()
			for i := start; i < end; i++ {
				if wctx.Err() != nil {
					return
				}
				verdicts[i] = preverifySingleBlockStage2(targets[i], dm.Momentum.Height, env)
			}
		}) {
			doneWg.Done()
		}
	}
	doneWg.Wait()
	tg.Stop()
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	for i, pv := range verdicts {
		if pv != nil {
			pm.Blocks[targets[i]] = pv
		}
	}
	out.Preverified = pm
	return out, nil
}

// PreverifyBatch runs Stage-2 stateless pre-verification across up to workers
// goroutines managed by a bounded common.TaskGroup (zero detached goroutines).
func PreverifyBatch(
	ctx context.Context,
	batch []*nom.DetailedMomentum,
	workers int,
	params *common.ProtocolParams,
) ([]*PreverifiedDetailed, error) {
	return preverifyBatchWithEnv(ctx, batch, workers, stage2PreverifyEnv{params: params})
}

func preverifyBatchWithEnv(
	ctx context.Context,
	batch []*nom.DetailedMomentum,
	workers int,
	env stage2PreverifyEnv,
) ([]*PreverifiedDetailed, error) {
	if len(batch) == 0 {
		return nil, nil
	}
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if workers <= 0 {
		workers = runtime.GOMAXPROCS(0)
	}
	if len(batch) == 1 {
		res, err := preverifyDetailedMomentumParallel(ctx, batch[0], env, workers)
		if err != nil {
			return nil, err
		}
		return []*PreverifiedDetailed{res}, nil
	}
	if workers > len(batch) {
		workers = len(batch)
	}
	if workers < 1 {
		workers = 1
	}

	results := make([]*PreverifiedDetailed, len(batch))
	if workers == 1 {
		for i, dm := range batch {
			if err := ctx.Err(); err != nil {
				return nil, err
			}
			results[i] = preverifyDetailedMomentumWithEnv(dm, env)
		}
		return results, nil
	}

	jobs := make(chan int, len(batch))
	for i := range batch {
		jobs <- i
	}
	close(jobs)

	tg, err := common.NewBoundedTaskGroup(ctx, workers)
	if err != nil {
		return nil, err
	}
	var doneWg sync.WaitGroup
	for w := 0; w < workers; w++ {
		doneWg.Add(1)
		if !tg.Go(func(wctx context.Context) {
			defer doneWg.Done()
			for idx := range jobs {
				if wctx.Err() != nil {
					return
				}
				results[idx] = preverifyDetailedMomentumWithEnv(batch[idx], env)
			}
		}) {
			doneWg.Done()
		}
	}
	doneWg.Wait()
	tg.Stop()
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	return results, nil
}

// -----------------------------------------------------------------------------
// Stage 3: Parallel MVCC FrontierView State Prefetcher (4..8 Reader Goroutines)
// -----------------------------------------------------------------------------

type prefetchEntry struct {
	val   []byte
	found bool
}

// ReadAheadCache is an immutable (post-Stage-3) batch-scoped state cache
// populated concurrently from a pinned MVCC FrontierView snapshot.
type ReadAheadCache struct {
	anchorHeight uint64
	anchorHash   types.Hash
	entries      map[string]prefetchEntry
}

// Len returns the number of prefetched logical keys (both hits and negative hits).
func (rc *ReadAheadCache) Len() int {
	if rc == nil {
		return 0
	}
	return len(rc.entries)
}

// Get checks whether logicalKey was prefetched.
// Returns (val, found, cached): when cached is true and found is false, the key
// is known absent in the anchored FrontierView (avoiding a disk miss).
func (rc *ReadAheadCache) Get(logicalKey []byte) (val []byte, found bool, cached bool) {
	if rc == nil || len(rc.entries) == 0 {
		return nil, false, false
	}
	ent, ok := rc.entries[string(logicalKey)]
	if !ok {
		return nil, false, false
	}
	return ent.val, ent.found, true
}

func makeAccountFrontierKey(addr types.Address) []byte {
	k := make([]byte, 1+types.AddressSize+1)
	k[0] = chain.PrefixMomentumAccountStore
	copy(k[1:], addr[:])
	k[1+types.AddressSize] = chain.KeyFrontierIdentifier
	return k
}

func makeAccountBalanceKey(addr types.Address, zts types.ZenonTokenStandard) []byte {
	k := make([]byte, 1+types.AddressSize+1+types.ZTSSize)
	k[0] = chain.PrefixMomentumAccountStore
	copy(k[1:], addr[:])
	k[1+types.AddressSize] = chain.PrefixAccountBalance
	copy(k[1+types.AddressSize+1:], zts[:])
	return k
}

func makeAccountEntryByHeightKey(addr types.Address, height uint64) []byte {
	k := make([]byte, 1+types.AddressSize+1+8)
	k[0] = chain.PrefixMomentumAccountStore
	copy(k[1:], addr[:])
	k[1+types.AddressSize] = chain.PrefixEntryByHeight
	binary.BigEndian.PutUint64(k[1+types.AddressSize+1:], height)
	return k
}

func makeAccountSeqCursorKey(addr types.Address) []byte {
	k := make([]byte, 1+types.AddressSize+1)
	k[0] = chain.PrefixMomentumAccountStore
	copy(k[1:], addr[:])
	k[1+types.AddressSize] = chain.KeyAccountSequencerCursor
	return k
}

func makeZnnMirrorKey(addr types.Address) []byte {
	k := make([]byte, 1+types.AddressSize)
	k[0] = chain.PrefixMomentumZnnBalance
	copy(k[1:], addr[:])
	return k
}

func makeMailboxKey(addr types.Address, rel byte, hash types.Hash) []byte {
	k := make([]byte, 1+types.AddressSize+1+types.HashSize)
	k[0] = chain.PrefixMomentumAccountMailbox
	copy(k[1:], addr[:])
	k[1+types.AddressSize] = rel
	copy(k[1+types.AddressSize+1:], hash[:])
	return k
}

func makeMailboxSeqNumKey(addr types.Address) []byte {
	k := make([]byte, 1+types.AddressSize+1)
	k[0] = chain.PrefixMomentumAccountMailbox
	copy(k[1:], addr[:])
	k[1+types.AddressSize] = chain.KeyMailboxSequencerNumInserted
	return k
}

func makeHeaderByHashKey(h types.Hash) []byte {
	k := make([]byte, 1+types.HashSize)
	k[0] = chain.PrefixMomentumAccountHeaderByHash
	copy(k[1:], h[:])
	return k
}

func makeConfHeightKey(h types.Hash) []byte {
	k := make([]byte, 1+types.HashSize)
	k[0] = chain.PrefixMomentumBlockConfHeight
	copy(k[1:], h[:])
	return k
}

func makePlasmaVarsKey() []byte {
	k := make([]byte, 1+types.AddressSize+2)
	k[0] = chain.PrefixMomentumAccountStore
	copy(k[1:], types.PlasmaContract[:])
	k[1+types.AddressSize] = chain.PrefixAccountContractStorage
	k[1+types.AddressSize+1] = 0x03
	return k
}

// PrefetchBatch executes Stage-3 parallel MVCC snapshot reads over view across
// workers (4..8) goroutines managed by common.TaskGroup, loading touched
// account frontiers, balances, mailboxes, and FromBlockHash send blocks into an
// immutable (anchorHeight, anchorHash)-tagged ReadAheadCache.
//
// Strictly read-only: NEVER mutates shared HotStateCache outside L1
// AcquireInsert() (OWNERSHIP.tsv:9), preventing stale cache poisoning across
// concurrent commits or Pop() rollbacks.
func PrefetchBatch(
	ctx context.Context,
	view *storage.FrontierView,
	batch []*nom.DetailedMomentum,
	workers int,
) (*ReadAheadCache, error) {
	if view == nil || len(batch) == 0 {
		return &ReadAheadCache{}, nil
	}
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if workers < MinPrefetchWorkers {
		workers = MinPrefetchWorkers
	}
	if workers > MaxPrefetchWorkers {
		workers = MaxPrefetchWorkers
	}

	// Collect deduplicated primary keys from all blocks and descendants in batch.
	keySet := make(map[string][]byte, len(batch)*8)
	addKey := func(k []byte) {
		ks := string(k)
		if _, ok := keySet[ks]; !ok {
			keySet[ks] = k
		}
	}

	// Always warm momentum frontier identifier and Plasma variables.
	addKey([]byte{chain.KeyFrontierIdentifier})
	addKey(makePlasmaVarsKey())

	fromHashes := make(map[types.Hash]struct{})
	touchedAddrs := make(map[types.Address]struct{})

	for _, dm := range batch {
		if dm == nil {
			continue
		}
		stack := make([]*nom.AccountBlock, 0, len(dm.AccountBlocks))
		for _, blk := range dm.AccountBlocks {
			if blk != nil {
				stack = append(stack, blk)
			}
		}
		for len(stack) > 0 {
			blk := stack[len(stack)-1]
			stack = stack[:len(stack)-1]

			if blk.Address != types.ZeroAddress {
				touchedAddrs[blk.Address] = struct{}{}
				addKey(makeAccountFrontierKey(blk.Address))
				addKey(makeZnnMirrorKey(blk.Address))
				if blk.TokenStandard != types.ZeroTokenStandard {
					addKey(makeAccountBalanceKey(blk.Address, blk.TokenStandard))
				}
				if types.IsEmbeddedAddress(blk.Address) {
					addKey(makeAccountSeqCursorKey(blk.Address))
					addKey(makeMailboxSeqNumKey(blk.Address))
				} else if blk.Version >= 2 {
					ck := chain.NomCachedPubKeyLogicalKey(blk.Address)
					ak := chain.NomAuthRecordLogicalKey(blk.Address)
					addKey(ck[:])
					addKey(ak[:])
				}
			}
			if blk.ToAddress != types.ZeroAddress {
				touchedAddrs[blk.ToAddress] = struct{}{}
				addKey(makeAccountFrontierKey(blk.ToAddress))
				addKey(makeZnnMirrorKey(blk.ToAddress))
				if blk.TokenStandard != types.ZeroTokenStandard {
					addKey(makeAccountBalanceKey(blk.ToAddress, blk.TokenStandard))
				}
				if types.IsEmbeddedAddress(blk.ToAddress) {
					addKey(makeMailboxSeqNumKey(blk.ToAddress))
				}
			}
			if blk.FromBlockHash != types.ZeroHash {
				fromHashes[blk.FromBlockHash] = struct{}{}
				addKey(makeHeaderByHashKey(blk.FromBlockHash))
				addKey(makeConfHeightKey(blk.FromBlockHash))
				if blk.Address != types.ZeroAddress {
					addKey(makeMailboxKey(blk.Address, chain.PrefixMailboxUnreceived, blk.FromBlockHash))
					addKey(makeMailboxKey(blk.Address, chain.PrefixMailboxPending, blk.FromBlockHash))
				}
			}
			for _, desc := range blk.DescendantBlocks {
				if desc != nil {
					stack = append(stack, desc)
				}
			}
		}
	}

	keys := make([][]byte, 0, len(keySet))
	for _, k := range keySet {
		keys = append(keys, k)
	}

	entries := make(map[string]prefetchEntry, len(keys)+len(fromHashes)+len(touchedAddrs))
	var (
		secondaryKeys  [][]byte
		secondaryGuard = make(map[string]struct{})
	)
	addSecondary := func(k []byte) {
		ks := string(k)
		if _, dup := secondaryGuard[ks]; !dup {
			secondaryGuard[ks] = struct{}{}
			secondaryKeys = append(secondaryKeys, k)
		}
	}

	type workerKV struct {
		key      string
		val      []byte
		found    bool
		followUp []byte
	}
	readOne := func(k []byte, inspectSecondary bool) (workerKV, error) {
		val, ok, err := view.GetBytes(k)
		if err != nil {
			return workerKV{}, err
		}
		var followUp []byte
		if inspectSecondary && ok {
			// Follow account frontier -> frontier AccountBlock;
			// follow [0x09]||fromHash AccountHeader -> sender's AccountBlock.
			if len(k) == 1+types.AddressSize+1 && k[0] == chain.PrefixMomentumAccountStore && k[1+types.AddressSize] == chain.KeyFrontierIdentifier {
				if hh, decErr := nom.DecodeHashHeightProto(val); decErr == nil && hh.Height > 0 {
					var addr types.Address
					copy(addr[:], k[1:1+types.AddressSize])
					followUp = makeAccountEntryByHeightKey(addr, hh.Height)
				}
			} else if len(k) == 1+types.HashSize && k[0] == chain.PrefixMomentumAccountHeaderByHash {
				if hdr, decErr := nom.DecodeAccountHeaderProto(val); decErr == nil && hdr.Height > 0 {
					followUp = makeAccountEntryByHeightKey(hdr.Address, hdr.Height)
				}
			}
		}
		return workerKV{key: string(k), val: val, found: ok, followUp: followUp}, nil
	}

	readKeysParallel := func(target [][]byte, inspectSecondary bool) error {
		if len(target) == 0 {
			return nil
		}
		// Fast path for small/empty-momentum batches: avoid spawning goroutines and channels.
		if len(target) <= 8 {
			for _, k := range target {
				if err := ctx.Err(); err != nil {
					return err
				}
				kv, err := readOne(k, inspectSecondary)
				if err != nil {
					return err
				}
				entries[kv.key] = prefetchEntry{val: kv.val, found: kv.found}
				if kv.followUp != nil {
					addSecondary(kv.followUp)
				}
			}
			return nil
		}

		wCount := workers
		if wCount > len(target) {
			wCount = len(target)
		}
		perWorker := make([][]workerKV, wCount)

		tg, err := common.NewBoundedTaskGroup(ctx, wCount)
		if err != nil {
			return err
		}
		var doneWg sync.WaitGroup
		chunkLen := (len(target) + wCount - 1) / wCount
		for i := 0; i < wCount; i++ {
			start := i * chunkLen
			if start >= len(target) {
				break
			}
			end := start + chunkLen
			if end > len(target) {
				end = len(target)
			}
			workerIdx := i
			slice := target[start:end]
			doneWg.Add(1)
			if !tg.GoErr(func(wctx context.Context) error {
				defer doneWg.Done()
				local := make([]workerKV, 0, len(slice))
				for _, k := range slice {
					if err := wctx.Err(); err != nil {
						return err
					}
					kv, err := readOne(k, inspectSecondary)
					if err != nil {
						return err
					}
					local = append(local, kv)
				}
				perWorker[workerIdx] = local
				return nil
			}) {
				doneWg.Done()
			}
		}
		doneWg.Wait()
		tg.Stop()
		if err := tg.Err(); err != nil {
			return err
		}
		if err := ctx.Err(); err != nil {
			return err
		}
		// Single lock-free merge after workers join (zero per-key mutex contention).
		for _, local := range perWorker {
			for _, kv := range local {
				entries[kv.key] = prefetchEntry{val: kv.val, found: kv.found}
				if kv.followUp != nil {
					addSecondary(kv.followUp)
				}
			}
		}
		return nil
	}

	// Pass 1: primary frontiers, balances, mailboxes, and AccountHeaders.
	if err := readKeysParallel(keys, true); err != nil {
		return nil, err
	}
	// Pass 2: resolved frontier blocks and FromBlockHash send blocks.
	if err := readKeysParallel(secondaryKeys, false); err != nil {
		return nil, err
	}

	return &ReadAheadCache{
		anchorHeight: view.Height,
		anchorHash:   view.Hash,
		entries:      entries,
	}, nil
}

// -----------------------------------------------------------------------------
// Stage 4: Deterministic Single-Writer Execution & Coalesced Group Commit
// -----------------------------------------------------------------------------

// Pipeline orchestrates Stages 1..4 for both synchronous batch import
// (ImportBatch) and continuous streaming import (Start/Submit/Stop).
type Pipeline struct {
	mp               *chain.MomentumPool
	nomStore         *storage.VersionedStore
	hotCache         *storage.HotStateCache
	mvm              *supervisor.MomentumVM
	sealVerifier     engine.SealVerifier
	params           *common.ProtocolParams
	clock            common.Clock
	maxBatchSize     int
	preverifyWorkers int
	prefetchWorkers  int
	onCommitted      func(m *nom.Momentum)

	mu     sync.Mutex
	tg     *common.TaskGroup
	stream chan streamRequest
}

type streamRequest struct {
	batch []*nom.DetailedMomentum
	opts  ImportOptions
	reply chan streamResponse
}

type streamResponse struct {
	res ImportResult
	err error
}

// New constructs a 4-stage sync Pipeline.
//
// It fails closed with engine.ErrSealVerifierRequired when cfg.SealVerifier is
// nil or typed-nil and cfg.InsecureSkipSealVerificationForTesting is false,
// and with engine.ErrSealVerifierConflict when both are set.
func New(cfg Config) (*Pipeline, error) {
	if cfg.MomentumPool == nil || cfg.MomentumVM == nil {
		return nil, ErrNilPipelineConfig
	}
	sealVerifier, err := engine.ResolveSealVerifier(cfg.SealVerifier, cfg.InsecureSkipSealVerificationForTesting)
	if err != nil {
		return nil, fmt.Errorf("pipeline: %w", err)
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
	maxBatch := cfg.MaxBatchSize
	if maxBatch <= 0 {
		maxBatch = DefaultMaxBatchSize
	}
	preWorkers := cfg.PreverifyWorkers
	if preWorkers <= 0 {
		preWorkers = runtime.GOMAXPROCS(0)
		if preWorkers < 1 {
			preWorkers = 1
		}
	}
	prefWorkers := cfg.PrefetchWorkers
	if prefWorkers <= 0 {
		prefWorkers = DefaultPrefetchWorkers
	}
	if prefWorkers < MinPrefetchWorkers {
		prefWorkers = MinPrefetchWorkers
	}
	if prefWorkers > MaxPrefetchWorkers {
		prefWorkers = MaxPrefetchWorkers
	}

	return &Pipeline{
		mp:               cfg.MomentumPool,
		nomStore:         cfg.NomStore,
		hotCache:         cfg.HotCache,
		mvm:              cfg.MomentumVM,
		sealVerifier:     sealVerifier,
		params:           params,
		clock:            clk,
		maxBatchSize:     maxBatch,
		preverifyWorkers: preWorkers,
		prefetchWorkers:  prefWorkers,
		onCommitted:      cfg.OnMomentumCommitted,
	}, nil
}

// SealVerificationEnabled reports whether Stage 4 authenticates momentum
// producer / consensus seals. It is false only for pipelines constructed with
// Config.InsecureSkipSealVerificationForTesting.
func (p *Pipeline) SealVerificationEnabled() bool {
	return p.sealVerifier != nil
}

// SealVerifier returns the verifier Stage 4 passes to
// MomentumVM.ApplyMomentum, or an untyped nil for pipelines constructed with
// Config.InsecureSkipSealVerificationForTesting. protocol.NewReorgManager uses
// it to require that the ReorgManager and the Pipeline it imports through
// enforce the same seal verification policy.
func (p *Pipeline) SealVerifier() engine.SealVerifier {
	return p.sealVerifier
}

// Start launches the streaming Stage 1 -> Stage 2 -> Stage 3/4 actor goroutines
// under a structured common.TaskGroup so Stop() drains all stages cleanly with
// zero leaked goroutines.
func (p *Pipeline) Start(ctx context.Context) error {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.tg != nil {
		return ErrPipelineRunning
	}
	tg := common.NewTaskGroup(ctx)
	reqCh := make(chan streamRequest, defaultStreamQueueCap)

	type preparedStream struct {
		req streamRequest
		pre []*PreverifiedDetailed
		err error
	}
	stage2Out := make(chan preparedStream, defaultStreamQueueCap)

	// Stage 1 -> Stage 2 worker: pre-verifies incoming batches concurrently
	// ahead of Stage 4 while preserving FIFO delivery order into Stage 4.
	tg.Go(func(sctx context.Context) {
		defer close(stage2Out)
		for {
			select {
			case <-sctx.Done():
				return
			case req, ok := <-reqCh:
				if !ok {
					return
				}
				pre, err := p.Preverify(sctx, req.batch)
				select {
				case stage2Out <- preparedStream{req: req, pre: pre, err: err}:
				case <-sctx.Done():
					req.reply <- streamResponse{err: sctx.Err()}
					return
				}
			}
		}
	})

	// Stage 3 + Stage 4 single-writer actor: consumes pre-verified batches in
	// strict order, prefetches each chunk, and executes deterministically.
	tg.Go(func(sctx context.Context) {
		for item := range stage2Out {
			if item.err != nil {
				item.req.reply <- streamResponse{err: item.err}
				continue
			}
			res, err := p.executePreverifiedChunks(sctx, item.pre, item.req.opts)
			item.req.reply <- streamResponse{res: res, err: err}
		}
	})

	p.tg = tg
	p.stream = reqCh
	return nil
}

// Submit submits a batch into a running streaming Pipeline and awaits its
// deterministic Stage-4 result (or ctx cancellation).
func (p *Pipeline) Submit(ctx context.Context, batch []*nom.DetailedMomentum, opts ImportOptions) (ImportResult, error) {
	p.mu.Lock()
	tg := p.tg
	reqCh := p.stream
	p.mu.Unlock()

	if tg == nil || reqCh == nil {
		return p.ImportBatch(ctx, batch, opts)
	}
	if ctx == nil {
		ctx = context.Background()
	}

	reply := make(chan streamResponse, 1)
	req := streamRequest{batch: batch, opts: opts, reply: reply}
	select {
	case <-ctx.Done():
		return ImportResult{FirstFailedIndex: -1}, ctx.Err()
	case <-tg.Context().Done():
		return ImportResult{FirstFailedIndex: -1}, ErrPipelineStopped
	case reqCh <- req:
	}

	select {
	case <-ctx.Done():
		return ImportResult{FirstFailedIndex: -1}, ctx.Err()
	case <-tg.Context().Done():
		return ImportResult{FirstFailedIndex: -1}, ErrPipelineStopped
	case resp := <-reply:
		return resp.res, resp.err
	}
}

// Stop cancels the pipeline context and blocks until all 4 stage goroutines
// exit cleanly. Idempotent.
func (p *Pipeline) Stop() {
	p.mu.Lock()
	tg := p.tg
	p.tg = nil
	p.stream = nil
	p.mu.Unlock()

	if tg != nil {
		tg.Stop()
	}
}

// Preverify executes Stage-2 stateless cryptographic pre-verification on batch
// outside all DB locks using p's configured worker pool, lock-free FrontierView
// cached-PK/AuthRegistry resolution, and shared ActiveKeyCache (P6-08, F-08).
func (p *Pipeline) Preverify(ctx context.Context, batch []*nom.DetailedMomentum) ([]*PreverifiedDetailed, error) {
	env := stage2PreverifyEnv{params: p.params}
	if p.mp != nil {
		env.sporkIdx = p.mp.SporkIndex()
		env.keyCache = p.mp.ActiveKeyCache()
		env.view = p.mp.AcquireFrontierView()
		if env.view != nil {
			defer env.view.Release()
		}
	} else if p.nomStore != nil {
		env.view = p.nomStore.AcquireView()
		if env.view != nil {
			defer env.view.Release()
		}
	}
	return preverifyBatchWithEnv(ctx, batch, p.preverifyWorkers, env)
}

// Prefetch executes Stage-3 parallel MVCC snapshot state prefetching on batch
// outside L1 AcquireInsert() against the current committed FrontierView (P6-08).
func (p *Pipeline) Prefetch(ctx context.Context, batch []*nom.DetailedMomentum) (*ReadAheadCache, error) {
	if p.nomStore == nil || len(batch) == 0 {
		return nil, nil
	}
	view := p.nomStore.AcquireView()
	if view == nil {
		return nil, nil
	}
	defer view.Release()
	return PrefetchBatch(ctx, view, batch, p.prefetchWorkers)
}

// ExecutePreverified runs Stages 3 and 4 over an already Stage-2 pre-verified
// batch (P6-08), allowing callers such as ReorgManager and Downloader to execute
// Stage-2 crypto verification strictly outside L1 AcquireInsert().
func (p *Pipeline) ExecutePreverified(
	ctx context.Context,
	pre []*PreverifiedDetailed,
	opts ImportOptions,
) (ImportResult, error) {
	if len(pre) == 0 {
		return ImportResult{FirstFailedIndex: -1}, nil
	}
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return ImportResult{FirstFailedIndex: -1}, err
	}
	return p.executePreverifiedChunks(ctx, pre, opts)
}

// ImportBatch executes all 4 pipeline stages over batch (chunked at
// MaxBatchSize = 256): Stage 1 feeds chunks into Stage 2 parallel stateless
// pre-verification while Stage 3 prefetches MVCC state and Stage 4 executes
// deterministically and commits coalesced Pebble batches.
func (p *Pipeline) ImportBatch(
	ctx context.Context,
	batch []*nom.DetailedMomentum,
	opts ImportOptions,
) (ImportResult, error) {
	res := ImportResult{FirstFailedIndex: -1}
	if len(batch) == 0 {
		return res, nil
	}
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return res, err
	}

	// Stage 1 -> Stage 2 pipelined chunk feeding under a structured TaskGroup:
	// chunk k+1 pre-verifies in parallel while chunk k runs Stage 3 + Stage 4.
	chunks := splitChunks(batch, p.maxBatchSize)
	if len(chunks) == 1 {
		pre, err := p.Preverify(ctx, chunks[0])
		if err != nil {
			return res, err
		}
		return p.executePreverifiedChunks(ctx, pre, opts)
	}

	type preChunk struct {
		offset int
		items  []*PreverifiedDetailed
		err    error
	}

	tg := common.NewTaskGroup(ctx)
	ch := make(chan preChunk, 2)

	tg.Go(func(sctx context.Context) {
		defer close(ch)
		offset := 0
		for _, chunk := range chunks {
			pre, err := p.Preverify(sctx, chunk)
			select {
			case ch <- preChunk{offset: offset, items: pre, err: err}:
			case <-sctx.Done():
				return
			}
			if err != nil {
				return
			}
			offset += len(chunk)
		}
	})

	var firstErr error
	var deferredNotifies []func()
	for pc := range ch {
		if pc.err != nil {
			firstErr = pc.err
			tg.Cancel()
			break
		}
		chunkRes, err := p.executeSingleChunk(ctx, pc.items, opts)
		res.Imported += chunkRes.Imported
		res.PreverifiedCount += chunkRes.PreverifiedCount
		res.PrefetchedKeys += chunkRes.PrefetchedKeys
		res.CoalescedCommits += chunkRes.CoalescedCommits
		if chunkRes.Imported > 0 {
			res.LastHeight = chunkRes.LastHeight
			res.LastHash = chunkRes.LastHash
		}
		if chunkRes.DeferredNotify != nil {
			deferredNotifies = append(deferredNotifies, chunkRes.DeferredNotify)
		}
		if err != nil {
			if chunkRes.FirstFailedIndex >= 0 {
				res.FirstFailedIndex = pc.offset + chunkRes.FirstFailedIndex
			}
			firstErr = err
			tg.Cancel()
			break
		}
	}

	// Drain any remaining producer work and await clean goroutine exit.
	tg.Stop()
	res.DeferredNotify = composeNotify(deferredNotifies)
	return res, firstErr
}

// ImportSerial imports batch strictly serially (no Stage-2 parallel pool, no
// Stage-3 prefetcher, no coalesced BatchCommitter), serving as the exact
// reference oracle for differential equivalence tests.
func (p *Pipeline) ImportSerial(
	ctx context.Context,
	batch []*nom.DetailedMomentum,
	opts ImportOptions,
) (ImportResult, error) {
	res := ImportResult{FirstFailedIndex: -1}
	if len(batch) == 0 {
		return res, nil
	}
	if ctx == nil {
		ctx = context.Background()
	}
	nowUnix := opts.NowUnix
	if nowUnix == 0 {
		nowUnix = uint64(p.clock.Now().Unix())
	}

	var deferredEvents chain.DeferredChainEvents
	var committedMoms []*nom.Momentum
	runLocked := func() error {
		if !opts.SkipInsertLock {
			p.mp.AcquireInsert()
			defer p.mp.ReleaseInsert()
		}

		for i, dm := range batch {
			if err := ctx.Err(); err != nil {
				res.FirstFailedIndex = i
				return err
			}
			ms, release := p.mp.GetFrontierMomentumStore()
			if ms == nil {
				res.FirstFailedIndex = i
				return chain.ErrMomentumPoolClosed
			}
			applyOpts := supervisor.ApplyMomentumOptions{
				NowUnix:      nowUnix,
				SealVerifier: p.sealVerifier,
				StoreLoader:  p.mp.GetMomentumStoreAt,
			}
			tx, err := p.mvm.ApplyMomentum(ms, dm, applyOpts)
			release()
			if err != nil {
				res.FirstFailedIndex = i
				return err
			}
			ev, err := p.mp.AddMomentumTransactionDeferred(tx)
			if err != nil {
				res.FirstFailedIndex = i
				return err
			}
			deferredEvents.Append(ev)
			committedMoms = append(committedMoms, tx.Detailed.Momentum.Copy())
			res.Imported++
			res.LastHeight = tx.Detailed.Momentum.Height
			res.LastHash = tx.Detailed.Momentum.Hash
		}
		return nil
	}

	err := runLocked()
	notifyFn := makeNotify(&deferredEvents, committedMoms, p.onCommitted)
	if opts.SkipInsertLock {
		res.DeferredNotify = notifyFn
	} else if notifyFn != nil {
		notifyFn()
	}
	return res, err
}

func makeNotify(ev *chain.DeferredChainEvents, moms []*nom.Momentum, onCommitted func(*nom.Momentum)) func() {
	if ev == nil && (onCommitted == nil || len(moms) == 0) {
		return nil
	}
	return func() {
		if ev != nil {
			ev.Notify()
		}
		if onCommitted != nil {
			for _, m := range moms {
				onCommitted(m)
			}
		}
	}
}

func composeNotify(fns []func()) func() {
	if len(fns) == 0 {
		return nil
	}
	if len(fns) == 1 {
		return fns[0]
	}
	return func() {
		for _, fn := range fns {
			if fn != nil {
				fn()
			}
		}
	}
}

func splitChunks(batch []*nom.DetailedMomentum, maxSize int) [][]*nom.DetailedMomentum {
	if maxSize <= 0 {
		maxSize = DefaultMaxBatchSize
	}
	var chunks [][]*nom.DetailedMomentum
	for start := 0; start < len(batch); start += maxSize {
		end := start + maxSize
		if end > len(batch) {
			end = len(batch)
		}
		chunks = append(chunks, batch[start:end])
	}
	return chunks
}

func (p *Pipeline) executePreverifiedChunks(
	ctx context.Context,
	pre []*PreverifiedDetailed,
	opts ImportOptions,
) (ImportResult, error) {
	res := ImportResult{FirstFailedIndex: -1}
	var deferredNotifies []func()
	for start := 0; start < len(pre); start += p.maxBatchSize {
		end := start + p.maxBatchSize
		if end > len(pre) {
			end = len(pre)
		}
		cRes, err := p.executeSingleChunk(ctx, pre[start:end], opts)
		res.Imported += cRes.Imported
		res.PreverifiedCount += cRes.PreverifiedCount
		res.PrefetchedKeys += cRes.PrefetchedKeys
		res.CoalescedCommits += cRes.CoalescedCommits
		if cRes.Imported > 0 {
			res.LastHeight = cRes.LastHeight
			res.LastHash = cRes.LastHash
		}
		if cRes.DeferredNotify != nil {
			deferredNotifies = append(deferredNotifies, cRes.DeferredNotify)
		}
		if err != nil {
			if cRes.FirstFailedIndex >= 0 {
				res.FirstFailedIndex = start + cRes.FirstFailedIndex
			}
			res.DeferredNotify = composeNotify(deferredNotifies)
			return res, err
		}
	}
	res.DeferredNotify = composeNotify(deferredNotifies)
	return res, nil
}

func (p *Pipeline) executeSingleChunk(
	ctx context.Context,
	items []*PreverifiedDetailed,
	opts ImportOptions,
) (ImportResult, error) {
	res := ImportResult{
		FirstFailedIndex: -1,
		PreverifiedCount: len(items),
	}
	if len(items) == 0 {
		return res, nil
	}

	nowUnix := opts.NowUnix
	if nowUnix == 0 {
		nowUnix = uint64(p.clock.Now().Unix())
	}

	rawBatch := make([]*nom.DetailedMomentum, len(items))
	for i, it := range items {
		if it != nil {
			rawBatch[i] = it.Detailed
		}
	}

	// Stage 3: Parallel MVCC FrontierView prefetching OUTSIDE AcquireInsert.
	// Strictly read-only: populates ONLY ReadAheadCache (never HotStateCache).
	readAhead := opts.ReadAhead
	if readAhead == nil && p.nomStore != nil {
		prefView := p.nomStore.AcquireView()
		if prefView != nil {
			var err error
			readAhead, err = PrefetchBatch(ctx, prefView, rawBatch, p.prefetchWorkers)
			prefView.Release()
			if err != nil {
				return res, err
			}
			res.PrefetchedKeys = readAhead.Len()
		}
	} else if readAhead != nil {
		res.PrefetchedKeys = readAhead.Len()
	}

	// Stage 4: Deterministic single-writer execution.
	if p.nomStore == nil {
		return p.executeSingleWriterDirect(ctx, items, nowUnix, opts)
	}
	return p.executeCoalescedChunk(ctx, items, readAhead, nowUnix, opts)
}

func (p *Pipeline) executeSingleWriterDirect(
	ctx context.Context,
	items []*PreverifiedDetailed,
	nowUnix uint64,
	opts ImportOptions,
) (ImportResult, error) {
	res := ImportResult{
		FirstFailedIndex: -1,
		PreverifiedCount: len(items),
	}

	var deferredEvents chain.DeferredChainEvents
	var committedMoms []*nom.Momentum

	runLocked := func() error {
		if !opts.SkipInsertLock {
			p.mp.AcquireInsert()
			defer p.mp.ReleaseInsert()
		}

		preChunkHeight := p.mp.Height()
		handleErr := func(failIdx int, origErr error) error {
			res.FirstFailedIndex = failIdx
			// Fail-stop: once canonical state is uncertain, perform zero further
			// canonical writes (no chunk rollback). Already-committed heights
			// stay reported in res.
			if errors.Is(origErr, chain.ErrCanonicalStateUncertain) {
				return origErr
			}
			if opts.AtomicChunk && p.mp.Height() > preChunkHeight {
				_, rbErr := p.mp.RollbackToDeferred(preChunkHeight)
				deferredEvents = chain.DeferredChainEvents{}
				committedMoms = nil
				res.Imported = 0
				res.LastHeight = 0
				res.LastHash = types.ZeroHash
				if rbErr != nil {
					return errors.Join(chain.ErrCanonicalStateUncertain, rbErr, origErr)
				}
			}
			return origErr
		}

		for i, it := range items {
			if err := ctx.Err(); err != nil {
				return handleErr(i, err)
			}
			var dm *nom.DetailedMomentum
			var pv *verifier.PreverifiedMomentum
			if it != nil {
				dm = it.Detailed
				pv = it.Preverified
			}
			ms, release := p.mp.GetFrontierMomentumStore()
			if ms == nil {
				return handleErr(i, chain.ErrMomentumPoolClosed)
			}
			applyOpts := supervisor.ApplyMomentumOptions{
				NowUnix:      nowUnix,
				SealVerifier: p.sealVerifier,
				StoreLoader:  p.mp.GetMomentumStoreAt,
				Preverified:  pv,
			}
			tx, err := p.mvm.ApplyMomentum(ms, dm, applyOpts)
			release()
			if err != nil {
				return handleErr(i, err)
			}
			ev, err := p.mp.AddMomentumTransactionDeferred(tx)
			if err != nil {
				return handleErr(i, err)
			}
			deferredEvents.Append(ev)
			committedMoms = append(committedMoms, tx.Detailed.Momentum.Copy())
			res.Imported++
			res.LastHeight = tx.Detailed.Momentum.Height
			res.LastHash = tx.Detailed.Momentum.Hash
		}
		return nil
	}

	err := runLocked()

	// Unlock-Before-Callback Law (spec/02 §6): invoke listeners strictly outside
	// opMu and L1 AcquireInsert() (or defer to caller when SkipInsertLock is true).
	notifyFn := makeNotify(&deferredEvents, committedMoms, p.onCommitted)
	if opts.SkipInsertLock {
		res.DeferredNotify = notifyFn
	} else if notifyFn != nil {
		notifyFn()
	}
	return res, err
}

type stagedMomentumCommit struct {
	mom       *nom.Momentum
	detailed  *nom.DetailedMomentum
	fullPatch *storage.Patch
	stagedSMT *smt.StagedPatch
}

func (p *Pipeline) executeCoalescedChunk(
	ctx context.Context,
	items []*PreverifiedDetailed,
	readAhead *ReadAheadCache,
	nowUnix uint64,
	opts ImportOptions,
) (ImportResult, error) {
	res := ImportResult{
		FirstFailedIndex: -1,
		PreverifiedCount: len(items),
		PrefetchedKeys:   readAhead.Len(),
	}

	var deferredEvents chain.DeferredChainEvents
	var committedMoms []*nom.Momentum
	runLocked := func() error {
		if !opts.SkipInsertLock {
			p.mp.AcquireInsert()
			defer p.mp.ReleaseInsert()
		}

		preChunkHeight := p.mp.Height()

		// Anchor a staging BatchCommitter, O(1) incremental stagedHistory, and
		// shadow SporkIndex at the current committed frontier. Whenever a spork
		// boundary is hit mid-chunk, we flush immediately and reopen a fresh stage.
		var (
			bc              *storage.BatchCommitter
			baseView        *storage.FrontierView
			stagingOv       *storage.FlatOverlay
			stagedHist      *stagedHistory
			stagedSporkIdx  *chain.SporkIndex
			stagedWitnesses *nom.WitnessMemStore
			smtSession      *smt.StagingSession
			staged          []stagedMomentumCommit
			baseHeight      uint64
			useReadAhead    = readAhead
		)

		const maxChunkMemoStores = 64
		var (
			memoStores   map[types.HashHeight]*chain.MomentumStore
			memoReleases []func()
		)

		closeStage := func() {
			for i := len(memoReleases) - 1; i >= 0; i-- {
				if memoReleases[i] != nil {
					memoReleases[i]()
				}
			}
			memoReleases = nil
			memoStores = nil
			if bc != nil {
				bc.Abort()
				bc = nil
			}
			baseView = nil
			stagingOv = nil
			stagedHist = nil
			stagedSporkIdx = nil
			stagedWitnesses = nil
			smtSession = nil
			staged = nil
		}
		defer closeStage()

		openStage := func() error {
			closeStage()
			var err error
			bc, err = p.nomStore.NewBatchCommitter()
			if err != nil {
				return err
			}
			baseView = bc.BaseView()
			if baseView == nil {
				bc.Abort()
				bc = nil
				return storage.ErrClosed
			}
			baseHeight = baseView.Height
			var baseReader storage.KVReader = baseView
			if useReadAhead != nil && useReadAhead.Len() > 0 &&
				useReadAhead.anchorHeight == baseView.Height &&
				useReadAhead.anchorHash == baseView.Hash {
				baseReader = &readAheadKVReader{
					cache: useReadAhead,
					base:  baseView,
				}
			} else {
				useReadAhead = nil
			}
			stagingOv = storage.NewFlatOverlay(baseReader, p.hotCache, nil)
			if p.hotCache != nil {
				stagingOv.SetHotEpochCheck(p.nomStore.HotEpochCheck(baseView))
			}
			stagedHist = newStagedHistory(baseReader)
			stagedWitnesses = nom.NewWitnessMemStore(nom.NewSidecarGetterWitnessReader(baseView))
			if tree := p.mp.StateTree(); tree != nil {
				smtSession = tree.NewStagingSession()
			}

			mpSpork := p.mp.SporkIndex()
			if mpSpork != nil && mpSpork.Height() == baseView.Height && mpSpork.Identifier().Hash == baseView.Hash {
				stagedSporkIdx = mpSpork.Clone()
			} else {
				stagedSporkIdx = chain.NewSporkIndex(p.params)
				if baseView.Height > 0 {
					if err := stagedSporkIdx.RebuildFromStore(baseView); err != nil {
						closeStage()
						return err
					}
				}
			}
			return nil
		}

		flushStage := func() error {
			if len(staged) == 0 {
				return nil
			}
			commitItems := make([]chain.CoalescedMomentumItem, len(staged))
			for i, sc := range staged {
				commitItems[i] = chain.CoalescedMomentumItem{
					Detailed:  sc.detailed,
					FullPatch: sc.fullPatch,
					StagedSMT: sc.stagedSMT,
				}
			}
			// CommitCoalescedBatch serializes bc.Commit() + index/cache/AccountPool
			// reconciliation under MomentumPool.opMu and returns deferred events
			// so ZERO callbacks fire under opMu or L1 AcquireInsert().
			ev, err := p.mp.CommitCoalescedBatch(bc, commitItems)
			if err != nil {
				// CommitCoalescedBatch consumed bc (committed or aborted) on
				// this attempt: the batch was rejected without being published,
				// or reported as ErrCanonicalStateUncertain. Drop the stage so
				// a later handleChunkErr flush cannot resubmit the closed
				// committer and replace err with a spurious ErrHeightMismatch.
				closeStage()
				return err
			}
			res.CoalescedCommits++
			deferredEvents.Append(ev)
			for _, sc := range staged {
				res.Imported++
				res.LastHeight = sc.mom.Height
				res.LastHash = sc.mom.Hash
				if p.onCommitted != nil {
					committedMoms = append(committedMoms, sc.mom.Copy())
				}
			}

			// Stale ReadAheadCache entries may be outdated after flush; subsequent
			// sub-chunks read freshly from baseView.
			useReadAhead = nil
			closeStage()
			return nil
		}

		handleChunkErr := func(failIdx int, origErr error) error {
			res.FirstFailedIndex = failIdx
			// Fail-stop: once canonical state is uncertain, perform zero further
			// canonical writes. Neither flush the remaining staged heights nor
			// roll back earlier spork-boundary flushes; those stay reported in res.
			if errors.Is(origErr, chain.ErrCanonicalStateUncertain) {
				closeStage()
				return origErr
			}
			if !opts.AtomicChunk {
				// Commit the valid heights staged before failIdx. If that flush
				// fails, they failed too.
				pendingStart := failIdx - len(staged)
				if flushErr := flushStage(); flushErr != nil {
					res.FirstFailedIndex = pendingStart
					return flushErr
				}
				return origErr
			}
			// AtomicChunk: abort uncommitted staging and roll back any earlier
			// spork-boundary flushes in this chunk to preChunkHeight so zero
			// partial heights or callbacks leak.
			closeStage()
			if p.mp.Height() > preChunkHeight {
				_, rbErr := p.mp.RollbackToDeferred(preChunkHeight)
				deferredEvents = chain.DeferredChainEvents{}
				committedMoms = nil
				res.Imported = 0
				res.LastHeight = 0
				res.LastHash = types.ZeroHash
				if rbErr != nil {
					return errors.Join(chain.ErrCanonicalStateUncertain, rbErr, origErr)
				}
			}
			return origErr
		}

		cc := p.mp.ChainCache()

		// storeLoader resolves historical MomentumStores both at committed
		// heights (<= baseHeight) AND at heights already staged in this chunk
		// in O(1) via stagedHistory (P6-09, eliminating O(k^2) patch replay!).
		// Committed historical lookups (<= baseHeight) are memoized within the
		// current chunk stage (released cleanly in closeStage) so repeated
		// non-plasma historical lookups for the same HashHeight never recompute.
		var storeLoader func(types.HashHeight) (*chain.MomentumStore, func(), error)
		storeLoader = func(hh types.HashHeight) (*chain.MomentumStore, func(), error) {
			if hh.Height == 0 || hh.Hash == types.ZeroHash {
				return nil, func() {}, chain.ErrMomentumNotFound
			}
			if hh.Height <= baseHeight {
				if memoStores != nil {
					if cached, ok := memoStores[hh]; ok {
						return cached, func() {}, nil
					}
				}
				ms, rel, err := p.mp.GetMomentumStoreAt(hh)
				if err == nil && ms != nil {
					if cc != nil && ms.ChainCache() == nil {
						ms.SetChainCache(cc)
					}
					ms.SetStoreLoader(storeLoader)
					if len(memoStores) < maxChunkMemoStores {
						if memoStores == nil {
							memoStores = make(map[types.HashHeight]*chain.MomentumStore, 8)
						}
						memoStores[hh] = ms
						memoReleases = append(memoReleases, rel)
						return ms, func() {}, nil
					}
				}
				return ms, rel, err
			}
			offset := int(hh.Height - baseHeight - 1)
			if offset < 0 || offset >= len(staged) || staged[offset].mom.Hash != hh.Hash {
				return nil, func() {}, chain.ErrMomentumNotFound
			}
			// Fast path: requesting the immediate staged tip reuses stagingOv directly.
			if offset == len(staged)-1 {
				ms := chain.NewMomentumStoreReader(&overlayKVReader{ov: stagingOv}, nil, stagedSporkIdx, nil)
				if cc != nil {
					ms.SetChainCache(cc)
				}
				ms.SetWitnessReader(stagedWitnesses)
				ms.SetStoreLoader(storeLoader)
				return ms, func() {}, nil
			}
			// O(1) historical view over stagedHistory at exact height hh.Height (P6-09).
			snapReader := &stagedSnapshotKVReader{
				hist:      stagedHist,
				maxHeight: hh.Height,
			}
			ms := chain.NewMomentumStoreReader(snapReader, nil, nil, nil)
			if cc != nil {
				ms.SetChainCache(cc)
			}
			ms.SetWitnessReader(stagedWitnesses)
			ms.SetStoreLoader(storeLoader)
			return ms, func() {}, nil
		}

		if err := openStage(); err != nil {
			return err
		}

		for i, it := range items {
			if err := ctx.Err(); err != nil {
				return handleChunkErr(i, err)
			}

			var dm *nom.DetailedMomentum
			var pv *verifier.PreverifiedMomentum
			if it != nil {
				dm = it.Detailed
				pv = it.Preverified
			}

			// Build read-only view of current staged frontier (overlay over baseView),
			// wiring ChainCache so O(log H) historical plasma lookups hit for EVERY
			// momentum i=0..255 whenever ma.Height <= baseHeight (P6-09 residual).
			parentMS := chain.NewMomentumStoreReader(&overlayKVReader{ov: stagingOv}, nil, stagedSporkIdx, nil)
			if cc != nil {
				parentMS.SetChainCache(cc)
			}
			parentMS.SetWitnessReader(stagedWitnesses)
			parentMS.SetExternalRevealIndex(p.mp.ExternalRevealIndex())
			parentMS.SetActiveKeyCache(p.mp.ActiveKeyCache())
			parentMS.SetStoreLoader(storeLoader)
			applyOpts := supervisor.ApplyMomentumOptions{
				NowUnix:           nowUnix,
				SealVerifier:      p.sealVerifier,
				StoreLoader:       storeLoader,
				Preverified:       pv,
				SMTStagingSession: smtSession,
			}

			tx, err := p.mvm.ApplyMomentum(parentMS, dm, applyOpts)
			if err != nil {
				return handleChunkErr(i, err)
			}

			m := tx.Detailed.Momentum
			fullPatch, err := buildMomentumFrontierPatch(m, tx.Changes)
			if err != nil {
				return handleChunkErr(i, err)
			}

			// Evaluate spork mutations & fail-closed GotAllActiveSporksImplemented
			// BEFORE staging m into BatchCommitter so any unknown spork halts cleanly
			// at enforcementHeight - 1 without rolling back committed state!
			sporkChanged := patchTouchesSporkContract(fullPatch)
			if err := stagedSporkIdx.ApplyPatch(m.Height, fullPatch); err != nil {
				return handleChunkErr(i, err)
			}
			if ok, unknownID := stagedSporkIdx.GotAllActiveSporksImplemented(m.Height); !ok {
				// Rewind shadow spork index before flushing/rolling back preceding heights.
				_ = stagedSporkIdx.RollbackTo(m.Height - 1)
				return handleChunkErr(i, fmt.Errorf("%w: height=%d spork=%s", chain.ErrUnknownActiveSpork, m.Height, unknownID))
			}

			if err := bc.StageOwned(m.Height, m.Hash, fullPatch); err != nil {
				return handleChunkErr(i, err)
			}
			if err := stagedWitnesses.StageBlocks(tx.Detailed.AccountBlocks); err != nil {
				return handleChunkErr(i, err)
			}
			applyPatchToOverlay(stagingOv, fullPatch)
			stagedHist.appendPatch(m.Height, fullPatch)
			staged = append(staged, stagedMomentumCommit{
				mom:       m,
				detailed:  tx.Detailed,
				fullPatch: fullPatch,
				stagedSMT: tx.StagedSMT,
			})

			// Flush immediately at any spork activation or mutation boundary (spec/02 §4.2).
			if sporkChanged || sporkBoundaryAt(stagedSporkIdx, m.Height) {
				// A failed flush rejects every staged height, so the first failed
				// index is the first height of this stage, not i.
				stageStart := i + 1 - len(staged)
				if err := flushStage(); err != nil {
					return handleChunkErr(stageStart, err)
				}
				if i+1 < len(items) {
					if err := openStage(); err != nil {
						return handleChunkErr(i+1, err)
					}
				}
			}
		}

		// The final flush gets the same recovery as a mid-chunk flush: under
		// AtomicChunk an earlier spork-boundary flush must be rolled back and
		// its callbacks dropped.
		stageStart := len(items) - len(staged)
		if err := flushStage(); err != nil {
			return handleChunkErr(stageStart, err)
		}
		return nil
	}

	err := runLocked()

	// Unlock-Before-Callback Law (spec/02 §6): invoke listeners strictly outside
	// opMu and L1 AcquireInsert() (or return DeferredNotify when caller holds L1).
	notifyFn := makeNotify(&deferredEvents, committedMoms, p.onCommitted)
	if opts.SkipInsertLock {
		res.DeferredNotify = notifyFn
	} else if notifyFn != nil {
		notifyFn()
	}
	return res, err
}

func buildMomentumFrontierPatch(m *nom.Momentum, changes *storage.Patch) (*storage.Patch, error) {
	p := changes
	if p == nil {
		p = storage.NewPatch()
	}
	momBytes, err := m.SerializeProto()
	if err != nil {
		return nil, err
	}
	hhBytes := nom.SerializeHashHeightProto(m.Identifier())

	var hashKey [1 + types.HashSize]byte
	hashKey[0] = chain.PrefixHeightByHash
	copy(hashKey[1:], m.Hash[:])

	var heightVal [8]byte
	binary.BigEndian.PutUint64(heightVal[:], m.Height)

	var heightKey [9]byte
	heightKey[0] = chain.PrefixEntryByHeight
	copy(heightKey[1:9], heightVal[:])

	p.Put([]byte{chain.KeyFrontierIdentifier}, hhBytes)
	p.Put(hashKey[:], heightVal[:])
	p.Put(heightKey[:], momBytes)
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

var sporkStoragePrefix = func() []byte {
	k := make([]byte, 1+types.AddressSize+2)
	k[0] = chain.PrefixMomentumAccountStore
	copy(k[1:], types.SporkContract[:])
	k[1+types.AddressSize] = chain.PrefixAccountContractStorage
	k[1+types.AddressSize+1] = 0x01
	return k
}()

func patchTouchesSporkContract(p *storage.Patch) bool {
	if p == nil {
		return false
	}
	for _, e := range p.Entries() {
		if bytes.HasPrefix(e.Key, sporkStoragePrefix) {
			return true
		}
	}
	return false
}

func sporkBoundaryAt(idx *chain.SporkIndex, height uint64) bool {
	if idx == nil {
		return false
	}
	for _, rec := range idx.AllSporks() {
		if rec.Activated && (rec.EnforcementHeight == height || rec.EnforcementHeight == height+1) {
			return true
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// Read-Only KVReader Adapters for ReadAheadCache & Staging FlatOverlay
// -----------------------------------------------------------------------------

type nopCloser struct{}

func (nopCloser) Close() error { return nil }

var sharedNopCloser io.Closer = nopCloser{}

type readAheadKVReader struct {
	cache *ReadAheadCache
	base  storage.KVReader
}

func (r *readAheadKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	if r.cache != nil {
		if val, found, cached := r.cache.Get(key); cached {
			if !found {
				return nil, sharedNopCloser, storage.ErrNotFound
			}
			return val, sharedNopCloser, nil
		}
	}
	return r.base.Get(key)
}

func (r *readAheadKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	return r.base.NewIter(lower, upper)
}

type overlayKVReader struct {
	ov *storage.FlatOverlay
}

func (r *overlayKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	val, ok, err := r.ov.Get(key)
	if err != nil {
		return nil, nil, err
	}
	if !ok {
		return nil, sharedNopCloser, storage.ErrNotFound
	}
	return val, sharedNopCloser, nil
}

func (r *overlayKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	return r.ov.NewIter(lower, upper)
}

// -----------------------------------------------------------------------------
// O(1) Incremental Per-Height Staged History Overlay (P6-09)
// -----------------------------------------------------------------------------

type stagedVersion struct {
	height  uint64
	val     []byte
	deleted bool
}

// stagedHistory records per-key versioned mutations across a single coalesced
// Stage-4 chunk (<= 256 heights) so intra-chunk historical MomentumAcknowledged
// lookups run in O(1) per Get instead of O(k^2) patch replay (P6-09).
type stagedHistory struct {
	base    storage.KVReader
	byKey   map[string][]stagedVersion
	keyList []string
	dirty   bool
}

func newStagedHistory(base storage.KVReader) *stagedHistory {
	return &stagedHistory{
		base:  base,
		byKey: make(map[string][]stagedVersion, 256),
	}
}

func (sh *stagedHistory) appendPatch(height uint64, patch *storage.Patch) {
	if sh == nil || patch == nil {
		return
	}
	for _, e := range patch.Entries() {
		ks := string(e.Key)
		prev, exists := sh.byKey[ks]
		if !exists {
			sh.keyList = append(sh.keyList, ks)
			sh.dirty = true
		}
		var val []byte
		if !e.Deleted {
			val = e.Value
		}
		sh.byKey[ks] = append(prev, stagedVersion{
			height:  height,
			val:     val,
			deleted: e.Deleted,
		})
	}
}

func (sh *stagedHistory) lookupAt(key []byte, maxHeight uint64) (val []byte, found bool, overridden bool) {
	versions, ok := sh.byKey[string(key)]
	if !ok || len(versions) == 0 {
		return nil, false, false
	}
	if len(versions) <= 8 {
		for i := len(versions) - 1; i >= 0; i-- {
			if versions[i].height <= maxHeight {
				if versions[i].deleted {
					return nil, false, true
				}
				return versions[i].val, true, true
			}
		}
		return nil, false, false
	}
	lo, hi := 0, len(versions)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if versions[mid].height <= maxHeight {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	if lo == 0 {
		return nil, false, false
	}
	v := versions[lo-1]
	if v.deleted {
		return nil, false, true
	}
	return v.val, true, true
}

func (sh *stagedHistory) ensureSortedKeys() {
	if !sh.dirty {
		return
	}
	slices.Sort(sh.keyList)
	sh.dirty = false
}

type stagedSnapshotKVReader struct {
	hist      *stagedHistory
	maxHeight uint64
}

func (r *stagedSnapshotKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	if r.hist != nil {
		if val, found, overridden := r.hist.lookupAt(key, r.maxHeight); overridden {
			if !found {
				return nil, sharedNopCloser, storage.ErrNotFound
			}
			return val, sharedNopCloser, nil
		}
	}
	return r.hist.base.Get(key)
}

func (r *stagedSnapshotKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	if r.hist == nil || len(r.hist.keyList) == 0 {
		return r.hist.base.NewIter(lower, upper)
	}
	r.hist.ensureSortedKeys()
	keys := r.hist.keyList
	lo := 0
	if len(lower) > 0 {
		lowerStr := string(lower)
		lo, _ = slices.BinarySearch(keys, lowerStr)
	}
	hi := len(keys)
	if upper != nil {
		upperStr := string(upper)
		hi, _ = slices.BinarySearch(keys, upperStr)
	}
	if lo >= hi {
		return r.hist.base.NewIter(lower, upper)
	}
	rangeOv := storage.NewFlatOverlay(r.hist.base, nil, nil)
	for i := lo; i < hi; i++ {
		k := keys[i]
		val, found, overridden := r.hist.lookupAt([]byte(k), r.maxHeight)
		if !overridden {
			continue
		}
		if !found {
			rangeOv.Delete([]byte(k))
		} else {
			rangeOv.Put([]byte(k), val)
		}
	}
	return rangeOv.NewIter(lower, upper)
}
