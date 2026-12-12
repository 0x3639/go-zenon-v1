package pillar

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"math"
	"runtime"
	"sync"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	pillar_contract "github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

// DefaultMaxAutoReceivesPerPass caps the number of embedded ContractReceive
// blocks generated per AutoReceiver pass when caller passes maxPerPass <= 0.
const DefaultMaxAutoReceivesPerPass = 80

// UpdatableContracts defines the exact canonical contract order scheduled by
// the Pillar ContractUpdater (spec/08 §2.3):
// Pillar -> Stake -> Sentinel -> Liquidity -> Accelerator.
var UpdatableContracts = [5]types.Address{
	types.PillarContract,
	types.StakeContract,
	types.SentinelContract,
	types.LiquidityContract,
	types.AcceleratorContract,
}

func isUpdatableContract(addr types.Address) bool {
	for _, c := range UpdatableContracts {
		if c == addr {
			return true
		}
	}
	return false
}

// -----------------------------------------------------------------------------
// Round-Robin Embedded Auto-Receive Generator
// -----------------------------------------------------------------------------

// AutoReceiverConfig configures an embedded-contract AutoReceiver.
type AutoReceiverConfig struct {
	MomentumPool *chain.MomentumPool
	AccountPool  *chain.AccountPool
	Supervisor   *supervisor.Supervisor
	EpochStats   engine.EpochStatsProvider
	StoreLoader  verifier.MomentumStoreLoader // optional; defaults to MomentumPool.GetMomentumStoreAt (#74)
	// OnGenerated is optionally called outside all internal locks whenever a new
	// ContractReceive block is inserted into AccountPool.
	OnGenerated func(block *nom.AccountBlock)
}

// AutoReceiver loops round-robin across all 12 embedded contract addresses
// (types.EmbeddedContractsList()), inspecting each contract's pending mailbox FIFO
// sequencer (SequencerFront) and invoking Supervisor.GenerateContractReceive
// (or chained GenerateEmbeddedReceive when uncommitted receives are already
// queued for that contract) to enqueue ready ContractReceive blocks into
// AccountPool (spec/08 §2.3).
type AutoReceiver struct {
	mp          *chain.MomentumPool
	ap          *chain.AccountPool
	sup         *supervisor.Supervisor
	epochStats  engine.EpochStatsProvider
	storeLoader verifier.MomentumStoreLoader
	onGenerated func(block *nom.AccountBlock)

	mu    sync.Mutex
	rrIdx int
}

// NewAutoReceiver constructs an AutoReceiver.
func NewAutoReceiver(cfg AutoReceiverConfig) (*AutoReceiver, error) {
	if cfg.MomentumPool == nil {
		return nil, ErrNilMomentumPool
	}
	if cfg.AccountPool == nil {
		return nil, ErrNilAccountPool
	}
	if cfg.Supervisor == nil {
		return nil, ErrNilSupervisor
	}
	return &AutoReceiver{
		mp:          cfg.MomentumPool,
		ap:          cfg.AccountPool,
		sup:         cfg.Supervisor,
		epochStats:  cfg.EpochStats,
		storeLoader: historicalStoreLoader(cfg.MomentumPool, cfg.StoreLoader),
		onGenerated: cfg.OnGenerated,
	}, nil
}

// NextContractIndex returns the next embedded contract index (0..len-1) in the
// round-robin rotation.
func (ar *AutoReceiver) NextContractIndex() int {
	ar.mu.Lock()
	idx := ar.rrIdx
	ar.mu.Unlock()
	return idx
}

// GenerateRoundRobin visits all 12 embedded contracts in fair round-robin order,
// generating at most 1 pending ContractReceive per visit before advancing the
// cursor to the next contract, until either ctx is cancelled, maxPerPass blocks
// have been generated, or a complete sweep of all 12 contracts produces zero
// new receives.
//
// If an admission cannot settle because of a momentum reorg window (fence wait
// budget or ctx exhausted: chain.ErrAccountPoolReorgInProgress) or admissions
// are halted after an unrecoverable reorg (chain.ErrAccountPoolAdmissionHalted),
// the pass stops and returns the receives generated so far together with that
// error instead of treating the contract as merely empty (LUP-196).
func (ar *AutoReceiver) activeEmbeddedContracts() []types.Address {
	if ar == nil || ar.mp == nil {
		return types.EmbeddedContractsList()
	}
	frontierStore, release := ar.mp.GetFrontierMomentumStore()
	if frontierStore == nil {
		return types.EmbeddedContractsList()
	}
	defer release()

	var params *common.ProtocolParams
	if ar.sup != nil {
		params = ar.sup.Params()
	}
	hh, err := frontierStore.Identifier()
	if err == nil && hh.Height > 0 {
		if incMask, mErr := frontierStore.SporkMaskAtHeight(hh.Height+1, params); mErr == nil {
			return types.EmbeddedContractsForSporkMask(incMask)
		}
	}
	return types.EmbeddedContractsForSporkMask(frontierStore.SporkMask())
}

func (ar *AutoReceiver) GenerateRoundRobin(ctx context.Context, maxPerPass int) ([]*nom.AccountBlock, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if maxPerPass <= 0 {
		maxPerPass = DefaultMaxAutoReceivesPerPass
	}

	contracts := ar.activeEmbeddedContracts()
	totalContracts := len(contracts)
	if totalContracts == 0 {
		return nil, nil
	}
	var generated []*nom.AccountBlock
	consecutiveEmpty := 0

	for len(generated) < maxPerPass && consecutiveEmpty < totalContracts {
		if err := ctx.Err(); err != nil {
			return generated, err
		}

		ar.mu.Lock()
		idx := ar.rrIdx % totalContracts
		ar.rrIdx = (idx + 1) % totalContracts
		ar.mu.Unlock()

		contractAddr := contracts[idx]
		blk, inserted, err := ar.generateNextForContract(ctx, contractAddr)
		if err != nil {
			if errors.Is(err, chain.ErrAccountPoolReorgInProgress) || errors.Is(err, chain.ErrAccountPoolAdmissionHalted) {
				// The fence, not the contract, blocked this admission: report
				// the partial pass and the (retryable or terminal) verdict.
				return generated, err
			}
			// Skip stalled/failing contract for this visit and continue fair rotation.
			consecutiveEmpty++
			continue
		}
		if !inserted || blk == nil {
			consecutiveEmpty++
			continue
		}

		consecutiveEmpty = 0
		generated = append(generated, blk)
		if ar.onGenerated != nil {
			ar.onGenerated(blk.Copy())
		}
	}

	return generated, nil
}

// generateNextForContract generates and admits the next FIFO ContractReceive
// for contractAddr inside AccountPool.AdmitAccountBlockTransaction, so the
// receive is never generated from transient momentum-reorg state nor reported
// generated and then discarded by a failed reorg restore (LUP-196).
func (ar *AutoReceiver) generateNextForContract(ctx context.Context, contractAddr types.Address) (*nom.AccountBlock, bool, error) {
	var generated *nom.AccountBlock
	err := ar.ap.AdmitAccountBlockTransaction(ctx, func(admit chain.AdmitFunc) error {
		blk, err := ar.generateNextForContractFenced(contractAddr, admit)
		generated = blk
		return err
	})
	if err != nil || generated == nil {
		return nil, false, err
	}
	return generated, true, nil
}

func (ar *AutoReceiver) generateNextForContractFenced(contractAddr types.Address, admit chain.AdmitFunc) (*nom.AccountBlock, error) {
	frontierStore, releaseFrontier := ar.mp.GetFrontierMomentumStore()
	if frontierStore == nil {
		return nil, chain.ErrMomentumPoolClosed
	}
	defer releaseFrontier()

	frontierMom, err := frontierStore.FrontierHeader()
	if err != nil || frontierMom == nil {
		return nil, err
	}

	acctStore, releaseAS := ar.ap.GetFrontierAccountStore(contractAddr)
	if acctStore == nil {
		releaseAS()
		return nil, nil
	}
	defer releaseAS()

	cursor, err := acctStore.SequencerCursor()
	if err != nil {
		return nil, err
	}
	frontHdr, err := frontierStore.GetAccountMailbox(contractAddr).SequencerFront(cursor)
	if err != nil || frontHdr == nil {
		return nil, err
	}

	// Route both first-in-pool and chained receives through Supervisor.GenerateContractReceive,
	// which layers PrepareStep0AuthOverlay for AuthRegistryContract (#14) underneath
	// AccountPool's uncommitted chain (F-02, H-3).
	vctx := verifier.NewStoreContext(frontierStore, ar.mp, ar.ap, ar.sup.Params()).
		WithInclusionHeight(frontierMom.Height + 1)
	if ar.storeLoader != nil {
		vctx = vctx.WithMomentumStoreLoader(ar.storeLoader)
	}
	tx, _, fatalErr := ar.sup.GenerateContractReceive(vctx, contractAddr, frontHdr.Hash, types.ZeroHashHeight, ar.storeLoader)
	if fatalErr != nil || tx == nil || tx.Block == nil {
		return nil, fatalErr
	}

	isDP := frontierMom.Height > 1 && frontierStore.IsSporkActive(types.Hash(ar.sup.Params().Config().DynamicPlasmaSporkID))
	pF, pW := pow.ActivePrices(frontierMom.Version, frontierMom.NextFusionPrice, frontierMom.NextWorkPrice)

	if err := admit(tx, isDP, pF, pW); err != nil {
		if errors.Is(err, chain.ErrBlockAlreadyInPool) {
			return nil, nil
		}
		return nil, err
	}
	return tx.Block, nil
}

// -----------------------------------------------------------------------------
// Dynamic Plasma Contract Auto-Updater
// -----------------------------------------------------------------------------

// ComputeUpdatePlasma computes the minimum Dynamic Plasma floor and target
// desired fusion plasma for a coinbase Update() send block (spec/08 §2.3):
//   - Pre-DP:  floor = basePlasma; desired = min(basePlasma, availableFusion, maxBlock).
//   - Post-DP: floor = ceil(basePlasma * nextFusionPrice / 1000);
//     desired = min(2 * floor, availableFusion, maxBlock).
func ComputeUpdatePlasma(basePlasma, nextFusionPrice, availableFusion uint64, isDP bool) (floor uint64, desired uint64) {
	maxBlock := pow.MaxPlasmaForAccountBlock(isDP)
	capLimit := maxBlock
	if availableFusion < capLimit {
		capLimit = availableFusion
	}

	if !isDP {
		floor = basePlasma
		desired = basePlasma
		if desired > capLimit {
			desired = capLimit
		}
		return floor, desired
	}

	if nextFusionPrice < pow.MinResourcePrice {
		nextFusionPrice = pow.MinResourcePrice
	}

	// Exact ceiling division floor = ceil(basePlasma * nextFusionPrice / 1000) in Uint256.
	prod, _ := common.FromUint64(basePlasma).Mul(common.FromUint64(nextFusionPrice))
	num, _ := prod.Add(common.FromUint64(pow.PriceScaleFactor - 1))
	q, _, _ := num.DivMod(common.FromUint64(pow.PriceScaleFactor))
	if v, ok := q.Uint64(); ok {
		floor = v
	} else {
		floor = math.MaxUint64
	}

	if floor > math.MaxUint64/2 {
		desired = math.MaxUint64
	} else {
		desired = 2 * floor
	}
	if desired > capLimit {
		desired = capLimit
	}
	return floor, desired
}

// ContractUpdaterConfig configures a Dynamic Plasma ContractUpdater.
type ContractUpdaterConfig struct {
	MomentumPool   *chain.MomentumPool
	AccountPool    *chain.AccountPool
	Supervisor     *supervisor.Supervisor
	CoinbaseKey    *wallet.KeyPair
	CoinbaseSigner wallet.BlockSigner // optional PQ / polymorphic signer; defaults to CoinbaseKey when nil
	Params         *common.ProtocolParams
	StoreLoader    verifier.MomentumStoreLoader // optional; defaults to MomentumPool.GetMomentumStoreAt (#74)
	// OnGenerated is optionally called outside all locks when an Update() or
	// SetMaxProtocolVersion() send block is inserted into or replaces an
	// underpriced block in AccountPool.
	OnGenerated func(block *nom.AccountBlock)
}

// UpdateRunResult summarizes one ContractUpdater.Run execution.
type UpdateRunResult struct {
	Replaced  *nom.AccountBlock   // non-nil if the lowest underpriced coinbase Update() was replaced
	Scheduled []*nom.AccountBlock // newly scheduled Update() send blocks in UpdatableContracts order
}

type attestPoWTarget struct {
	chainID  uint64
	addr     types.Address
	prevHash types.Hash
	useV2    bool
}

// ContractUpdater schedules coinbase Update() calls across UpdatableContracts
// in exact spec order [Pillar, Stake, Sentinel, Liquidity, Accelerator], using
// Dynamic Plasma 2x headroom (floor = ceil(base * NextFusionPrice / 1000),
// desired = min(2 * floor, available, maxBlock)) and replacing the lowest
// underpriced uncommitted coinbase Update() block when prices rise (spec/08 §2.3).
type ContractUpdater struct {
	mp          *chain.MomentumPool
	ap          *chain.AccountPool
	sup         *supervisor.Supervisor
	coinbase    *wallet.KeyPair
	signer      wallet.BlockSigner
	params      *common.ProtocolParams
	storeLoader verifier.MomentumStoreLoader
	onGenerated func(block *nom.AccountBlock)
	runMu       sync.Mutex // serializes Run() and SetCoinbaseSigner()

	// afterPlanSnapshot is a test seam invoked right after Run pins its
	// planning frontier snapshot (nil in production).
	afterPlanSnapshot func()

	// Off-slot resumable background PoW state for unfused SetMaxProtocolVersion
	// attestations so PoW search never blocks or stalls slot production (H-1).
	powMu         sync.Mutex
	powWG         sync.WaitGroup
	powClosed     bool
	powRunning    bool
	powGen        uint64
	powCancel     context.CancelFunc
	powDoneCh     chan struct{}
	powTarget     attestPoWTarget
	powNextCtr    atomic.Uint64
	powSearchDiff uint64
	powSolved     bool
	powSolvedDiff uint64
	powNonce      nom.Nonce
	powEquiX      []byte
}

// NewContractUpdater constructs a ContractUpdater.
func NewContractUpdater(cfg ContractUpdaterConfig) (*ContractUpdater, error) {
	if cfg.MomentumPool == nil {
		return nil, ErrNilMomentumPool
	}
	if cfg.AccountPool == nil {
		return nil, ErrNilAccountPool
	}
	if cfg.Supervisor == nil {
		return nil, ErrNilSupervisor
	}
	signer := cfg.CoinbaseSigner
	if signer == nil && cfg.CoinbaseKey != nil {
		signer = cfg.CoinbaseKey
	}
	if signer == nil || !signer.Valid() {
		return nil, ErrNilProducerKey
	}
	params := cfg.Params
	if params == nil {
		params = cfg.Supervisor.Params()
	}
	return &ContractUpdater{
		mp:          cfg.MomentumPool,
		ap:          cfg.AccountPool,
		sup:         cfg.Supervisor,
		coinbase:    cfg.CoinbaseKey,
		signer:      signer,
		params:      params,
		storeLoader: historicalStoreLoader(cfg.MomentumPool, cfg.StoreLoader),
		onGenerated: cfg.OnGenerated,
	}, nil
}

func (cu *ContractUpdater) coinbaseAddress() types.Address {
	if cu.signer != nil {
		return cu.signer.SignerAddress()
	}
	if cu.coinbase != nil {
		return cu.coinbase.Address
	}
	return types.ZeroAddress
}

// SetCoinbaseSigner replaces the coinbase BlockSigner for an in-place rotated
// Pillar address (matching coinbaseAddress()), serializing safely against Run().
func (cu *ContractUpdater) SetCoinbaseSigner(signer wallet.BlockSigner) error {
	if cu == nil {
		return nil
	}
	if signer == nil || !signer.Valid() {
		return ErrNilProducerKey
	}
	cu.runMu.Lock()
	defer cu.runMu.Unlock()
	if addr := cu.coinbaseAddress(); addr != types.ZeroAddress && signer.SignerAddress() != addr {
		return ErrNilProducerKey
	}
	cu.StopBackgroundPoW()
	cu.signer = signer
	if kp, ok := signer.(*wallet.KeyPair); ok {
		cu.coinbase = kp
	} else {
		cu.coinbase = nil
	}
	return nil
}

// StopBackgroundPoW cancels any in-flight background PoW search and blocks until
// all background workers exit cleanly, WITHOUT permanently disabling future PoW
// searches if the worker is subsequently restarted.
func (cu *ContractUpdater) StopBackgroundPoW() {
	if cu == nil {
		return
	}
	cu.powMu.Lock()
	cancel := cu.powCancel
	cu.powCancel = nil
	cu.powMu.Unlock()
	if cancel != nil {
		cancel()
	}
	cu.powWG.Wait()
}

// Close permanently shuts down background PoW workers on this ContractUpdater.
// Safe to call multiple times.
func (cu *ContractUpdater) Close() {
	if cu == nil {
		return
	}
	cu.powMu.Lock()
	cu.powClosed = true
	cancel := cu.powCancel
	cu.powCancel = nil
	cu.powMu.Unlock()
	if cancel != nil {
		cancel()
	}
	cu.powWG.Wait()
}

// WaitBackgroundPoW waits for any currently active background attestation PoW
// search to finish (or ctx cancellation). Returns nil immediately when idle.
func (cu *ContractUpdater) WaitBackgroundPoW(ctx context.Context) error {
	if cu == nil {
		return nil
	}
	if ctx == nil {
		ctx = context.Background()
	}
	cu.powMu.Lock()
	doneCh := cu.powDoneCh
	running := cu.powRunning
	cu.powMu.Unlock()
	if !running || doneCh == nil {
		return nil
	}
	select {
	case <-doneCh:
		return nil
	case <-ctx.Done():
		return ctx.Err()
	}
}

func (cu *ContractUpdater) pollOrStartAttestPoW(
	target attestPoWTarget,
	floorDiff, desiredDiff uint64,
) (nom.Nonce, []byte, uint64, bool) {
	if floorDiff == 0 {
		return nom.Nonce{}, nil, 0, true
	}
	if desiredDiff < floorDiff {
		desiredDiff = floorDiff
	}
	cu.powMu.Lock()
	if cu.powClosed {
		cu.powMu.Unlock()
		return nom.Nonce{}, nil, 0, false
	}
	if cu.powSolved && cu.powTarget == target && cu.powSolvedDiff >= floorDiff {
		nonce := cu.powNonce
		equix := append([]byte(nil), cu.powEquiX...)
		solvedDiff := cu.powSolvedDiff
		cu.powSolved = false
		cu.powMu.Unlock()
		return nonce, equix, solvedDiff, true
	}
	if cu.powRunning && cu.powTarget == target && cu.powSearchDiff >= floorDiff {
		cu.powMu.Unlock()
		return nom.Nonce{}, nil, 0, false
	}

	prevCancel := cu.powCancel
	if cu.powTarget != target {
		cu.powTarget = target
		cu.powNextCtr.Store(0)
		cu.powSolved = false
		cu.powSolvedDiff = 0
	}
	cu.powGen++
	gen := cu.powGen
	cu.powSearchDiff = desiredDiff
	cu.powRunning = true
	mineCtx, cancel := context.WithCancel(context.Background())
	doneCh := make(chan struct{})
	cu.powCancel = cancel
	cu.powDoneCh = doneCh
	cu.powWG.Add(1)
	cu.powMu.Unlock()

	if prevCancel != nil {
		prevCancel()
	}

	go cu.runBackgroundAttestPoW(mineCtx, cancel, doneCh, gen, target, desiredDiff)
	return nom.Nonce{}, nil, 0, false
}

func (cu *ContractUpdater) runBackgroundAttestPoW(
	ctx context.Context,
	cancel context.CancelFunc,
	doneCh chan struct{},
	gen uint64,
	target attestPoWTarget,
	difficulty uint64,
) {
	defer cu.powWG.Done()
	defer close(doneCh)
	defer cancel()

	workers := runtime.GOMAXPROCS(0) / 2
	if workers < 1 {
		workers = 1
	} else if workers > 4 {
		workers = 4
	}

	var (
		foundOnce sync.Once
		found     bool
		winNonce  nom.Nonce
		winEquiX  []byte
		wg        sync.WaitGroup
	)

	recordWin := func(n nom.Nonce, eq []byte) {
		foundOnce.Do(func() {
			found = true
			winNonce = n
			winEquiX = eq
			cancel()
		})
	}

	if target.useV2 {
		for w := 0; w < workers; w++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				heap := pow.NewEquiXSolverHeap()
				for {
					if ctx.Err() != nil {
						return
					}
					ctr := cu.powNextCtr.Add(1) - 1
					var nonce nom.Nonce
					binary.LittleEndian.PutUint64(nonce.Data[:], ctr)
					challenge := pow.DeriveEquiXChallenge(target.chainID, target.addr, target.prevHash, nonce)
					sols := pow.EquiXSolve(challenge[:], heap)
					for _, sol := range sols {
						if pow.CheckEquiXEffort(challenge, sol, difficulty) {
							out := make([]byte, crypto.EquiXSolutionSize)
							copy(out, sol[:])
							recordWin(nonce, out)
							return
						}
					}
				}
			}()
		}
	} else {
		powTarget := pow.GetTargetByDifficulty(difficulty)
		dataHash := pow.GetDataHash(target.addr, target.prevHash)
		const chunk = uint64(4096)
		for w := 0; w < workers; w++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				var buf [pow.NonceSize + types.HashSize]byte
				copy(buf[pow.NonceSize:], dataHash[:])
				for {
					if ctx.Err() != nil {
						return
					}
					start := cu.powNextCtr.Add(chunk) - chunk
					end := start + chunk
					for ctr := start; ctr < end; ctr++ {
						binary.LittleEndian.PutUint64(buf[:pow.NonceSize], ctr)
						digest := crypto.SHA3256(buf[:])
						if binary.LittleEndian.Uint64(digest[:8]) >= powTarget {
							var nonce nom.Nonce
							copy(nonce.Data[:], buf[:pow.NonceSize])
							recordWin(nonce, nil)
							return
						}
					}
				}
			}()
		}
	}

	wg.Wait()

	cu.powMu.Lock()
	if cu.powGen == gen {
		cu.powRunning = false
		if found && cu.powTarget == target {
			cu.powSolved = true
			cu.powSolvedDiff = difficulty
			cu.powNonce = winNonce
			cu.powEquiX = winEquiX
		}
	}
	cu.powMu.Unlock()
}

// Run checks for underpriced uncommitted coinbase Update() blocks (replacing the
// lowest-height underpriced one when DynamicPlasmaSpork is active) and then
// schedules due Update() calls in exact UpdatableContracts order.
//
// The whole run is fenced by one AccountPool AdmissionTicket taken BEFORE the
// frontier snapshot it plans against: if a momentum reorg window opens during
// the run, every later insert is refused and Run returns
// chain.ErrAccountPoolReorgInProgress, so no Update() block built from
// transient reorg state is admitted, and none reported as scheduled is
// silently discarded by a failed reorg restore (LUP-196). The ticket is also
// re-validated before Run reports completion, so a run whose planning reads
// overlapped a window never reports a (possibly wrong) completed or no-op
// result: it returns the blocks admitted so far plus the retryable error, and
// the next run retries.
func (cu *ContractUpdater) Run(ctx context.Context) (*UpdateRunResult, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	cu.runMu.Lock()
	defer cu.runMu.Unlock()

	// Holds no locks or views while (briefly) waiting out an open reorg window.
	ticket, err := cu.ap.AwaitAdmissionTicket(ctx)
	if err != nil {
		return nil, err
	}

	frontierStore, releaseFrontier := cu.mp.GetFrontierMomentumStore()
	if frontierStore == nil {
		return nil, chain.ErrMomentumPoolClosed
	}
	defer releaseFrontier()
	if cu.afterPlanSnapshot != nil {
		cu.afterPlanSnapshot()
	}

	frontierMom, err := frontierStore.FrontierHeader()
	if err != nil {
		return nil, err
	}
	if frontierMom == nil {
		return nil, ErrEmptyChain
	}

	isDP := frontierMom.Height > 1 && frontierStore.IsSporkActive(types.Hash(cu.params.Config().DynamicPlasmaSporkID))
	pF, pW := pow.ActivePrices(frontierMom.Version, frontierMom.NextFusionPrice, frontierMom.NextWorkPrice)
	sporkMask := frontierStore.SporkMask()
	coinbaseAddr := cu.coinbaseAddress()

	// If coinbaseAddr cannot yet author transactions at frontierStore's MA spork era
	// (e.g. a pure-PQ 0x02 signer before Spork #10 is enforced at frontierMom.Height),
	// return a clean no-op until the required spork activates.
	useV2 := (sporkMask & uint64(pow.SporkBitPQAccounts)) != 0
	if !useV2 && (cu.signer.AlgID() != crypto.AlgEd25519 || coinbaseAddr[0] == types.PQUserAddrByte) {
		if err := cu.ap.ValidateAdmissionTicket(ticket); err != nil {
			return &UpdateRunResult{}, err
		}
		return &UpdateRunResult{}, nil
	}
	if ok, err := cu.signerMatchesActiveAuth(frontierStore, frontierMom.Height+1); err != nil {
		return nil, err
	} else if !ok {
		if err := cu.ap.ValidateAdmissionTicket(ticket); err != nil {
			return &UpdateRunResult{}, err
		}
		return &UpdateRunResult{}, nil
	}

	fusedQsr, err := readBeneficiaryFusedQsr(frontierStore, coinbaseAddr)
	if err != nil {
		return nil, err
	}
	baselineChainPlasma, err := frontierStore.GetAccountStore(coinbaseAddr).ChainPlasma()
	if err != nil {
		return nil, err
	}

	res := &UpdateRunResult{}
	updateData := abi_common.PackUpdate()
	uncommitted := cu.ap.GetUncommittedAccountBlocksByAddress(coinbaseAddr)

	// Step 1: Under DynamicPlasma, locate and replace the lowest-height underpriced
	// uncommitted coinbase Update() block when prices have risen above its bid.
	if isDP {
		for _, blk := range uncommitted {
			if err := ctx.Err(); err != nil {
				return res, err
			}
			if !isCoinbaseUpdateBlock(blk, updateData) {
				continue
			}
			basePlasma, err := pow.GetBasePlasmaForAccountBlock(blk, sporkMask)
			if err != nil {
				continue
			}
			if pow.ValidPrice(blk.FusedPlasma, blk.Difficulty, basePlasma, pF, pW, true) {
				continue
			}

			// Found the lowest-height underpriced uncommitted coinbase Update() block.
			prevHH := blk.Previous()
			probe, err := cu.buildProbeBlock(frontierStore, prevHH, blk.ToAddress, updateData, useV2, false)
			if err != nil {
				return res, err
			}
			repBasePlasma, err := pow.GetBasePlasmaForAccountBlock(probe, sporkMask)
			if err != nil {
				continue
			}
			avail, err := cu.availableFusionAt(frontierStore, prevHH, fusedQsr, baselineChainPlasma, true)
			if err != nil {
				return res, err
			}
			floor, desired := ComputeUpdatePlasma(repBasePlasma, pF, avail, true)
			if desired < floor {
				// Insufficient available fused plasma to cover the new price floor;
				// do not inject an underpriced replacement.
				break
			}

			replaced, err := cu.buildAndSubmitCoinbaseSend(
				ctx,
				ticket,
				frontierStore,
				frontierMom,
				blk.ToAddress,
				updateData,
				prevHH,
				desired,
				0,
				useV2,
				true,
				pF,
				pW,
			)
			if err != nil {
				return res, err
			}
			res.Replaced = replaced
			if cu.onGenerated != nil {
				cu.onGenerated(replaced.Copy())
			}
			// Refresh uncommitted chain because AccountPool evicted entries above replaced.
			uncommitted = cu.ap.GetUncommittedAccountBlocksByAddress(coinbaseAddr)
			break
		}
	}

	// Build set of contracts already targeted by an uncommitted coinbase Update(),
	// and check whether a SetMaxProtocolVersion attestation is already queued.
	pendingTargets := make(map[types.Address]struct{}, len(UpdatableContracts))
	hasPendingVerAttest := false
	for _, blk := range uncommitted {
		if isCoinbaseUpdateBlock(blk, updateData) {
			pendingTargets[blk.ToAddress] = struct{}{}
		}
		if isSetMaxProtocolVersionBlock(blk) {
			hasPendingVerAttest = true
		}
	}

	// Resolve coinbase's current frontier (committed + uncommitted) for appending.
	curFrontier, err := cu.coinbaseFrontier(frontierStore, uncommitted)
	if err != nil {
		return res, err
	}

	// Step 1.5 (D-2): Once StateRootSpork (#9) is active at frontierStore, automatically
	// attest Pillar.SetMaxProtocolVersion(params.EffectiveMaxProtocolVersion()) from the
	// hot BlockProducingAddress whenever on-chain MaxVersion < targetVer.
	if !hasPendingVerAttest && (sporkMask&uint64(pow.SporkBitStateRoot)) != 0 {
		targetVer := cu.params.EffectiveMaxProtocolVersion()
		if needsAttest, aErr := cu.needsProtocolVersionAttestation(frontierStore, targetVer); aErr == nil && needsAttest {
			verData, pErr := pillar_contract.ABI().PackMethod("SetMaxProtocolVersion", targetVer)
			if pErr == nil {
				probe, prErr := cu.buildProbeBlock(frontierStore, curFrontier, types.PillarContract, verData, useV2, false)
				if prErr == nil {
					if basePlasma, bErr := pow.GetBasePlasmaForAccountBlock(probe, sporkMask); bErr == nil {
						avail, avErr := cu.availableFusionAt(frontierStore, curFrontier, fusedQsr, baselineChainPlasma, isDP)
						if avErr != nil {
							return res, avErr
						}
						floor, desired := ComputeUpdatePlasma(basePlasma, pF, avail, isDP)
						var fused uint64
						var diff uint64
						var preNonce nom.Nonce
						var preEquiX []byte
						canSubmit := false
						if desired >= floor {
							fused = desired
							canSubmit = true
						} else if powProbe, pwErr := cu.buildProbeBlock(frontierStore, curFrontier, types.PillarContract, verData, useV2, true); pwErr == nil {
							if powBase, pbErr := pow.GetBasePlasmaForAccountBlock(powProbe, sporkMask); pbErr == nil {
								maxPoW := pow.MaxPoWPlasmaForAccountBlock(isDP)
								floorPoW, desiredPoW := ComputeUpdatePlasma(powBase, pW, maxPoW, isDP)
								if floorPoW <= maxPoW && floorPoW <= math.MaxUint64/pow.PoWDifficultyPerPlasma {
									floorDiff := floorPoW * pow.PoWDifficultyPerPlasma
									headroomPoW := floorPoW + floorPoW/4 // 1.25x headroom (> +12.5% max 1-slot NextWorkPrice step)
									if headroomPoW > desiredPoW {
										headroomPoW = desiredPoW
									}
									if headroomPoW < floorPoW || headroomPoW > math.MaxUint64/pow.PoWDifficultyPerPlasma {
										headroomPoW = floorPoW
									}
									desiredDiff := headroomPoW * pow.PoWDifficultyPerPlasma
									chainID := frontierMom.ChainIdentifier
									if chainID == 0 {
										chainID = cu.params.Config().ChainIdentifier
									}
									preNonce, preEquiX, diff, canSubmit = cu.pollOrStartAttestPoW(attestPoWTarget{
										chainID:  chainID,
										addr:     coinbaseAddr,
										prevHash: curFrontier.Hash,
										useV2:    useV2,
									}, floorDiff, desiredDiff)
								}
							}
						}
						if canSubmit {
							attested, subErr := cu.buildAndSubmitCoinbaseSendWithPremined(
								ctx,
								ticket,
								frontierStore,
								frontierMom,
								types.PillarContract,
								verData,
								curFrontier,
								fused,
								diff,
								diff > 0,
								preNonce,
								preEquiX,
								useV2,
								isDP,
								pF,
								pW,
							)
							if subErr != nil {
								if errors.Is(subErr, chain.ErrAccountPoolReorgInProgress) || errors.Is(subErr, chain.ErrAccountPoolAdmissionHalted) || ctx.Err() != nil {
									return res, subErr
								}
							} else if attested != nil {
								res.Scheduled = append(res.Scheduled, attested)
								curFrontier = attested.Identifier()
								if cu.onGenerated != nil {
									cu.onGenerated(attested.Copy())
								}
							}
						}
					}
				}
			}
		}
	}

	// Step 2: Schedule due Update() calls in exact UpdatableContracts order.
	for _, target := range UpdatableContracts {
		if err := ctx.Err(); err != nil {
			return res, err
		}
		if _, alreadyPending := pendingTargets[target]; alreadyPending {
			continue
		}
		due, err := cu.contractNeedsUpdate(frontierStore, frontierMom, target)
		if err != nil || !due {
			continue
		}

		// Compute canonical base plasma for target.Update() under active spork mask
		// (including WitnessPlasma when authoring AccountBlock v2!).
		probe, err := cu.buildProbeBlock(frontierStore, curFrontier, target, updateData, useV2, false)
		if err != nil {
			continue
		}
		basePlasma, err := pow.GetBasePlasmaForAccountBlock(probe, sporkMask)
		if err != nil {
			continue
		}

		avail, err := cu.availableFusionAt(frontierStore, curFrontier, fusedQsr, baselineChainPlasma, isDP)
		if err != nil {
			return res, err
		}
		floor, desired := ComputeUpdatePlasma(basePlasma, pF, avail, isDP)
		if desired < floor {
			// Not enough remaining fused plasma for this contract; try next or stop.
			continue
		}

		created, err := cu.buildAndSubmitCoinbaseSend(
			ctx,
			ticket,
			frontierStore,
			frontierMom,
			target,
			updateData,
			curFrontier,
			desired,
			0,
			useV2,
			isDP,
			pF,
			pW,
		)
		if err != nil {
			if errors.Is(err, chain.ErrAccountPoolReorgInProgress) || errors.Is(err, chain.ErrAccountPoolAdmissionHalted) {
				// The planning snapshot is stale (retry next run) or
				// admissions are halted: stop now.
				return res, err
			}
			continue
		}

		res.Scheduled = append(res.Scheduled, created)
		pendingTargets[target] = struct{}{}
		curFrontier = created.Identifier()
		if cu.onGenerated != nil {
			cu.onGenerated(created.Copy())
		}
	}

	// Every skip/no-op verdict above was reached from reads taken under
	// ticket: only report the run as complete if no reorg window overlapped it.
	if err := cu.ap.ValidateAdmissionTicket(ticket); err != nil {
		return res, err
	}
	return res, nil
}

func isCoinbaseUpdateBlock(blk *nom.AccountBlock, updateData []byte) bool {
	return blk != nil &&
		blk.BlockType == nom.BlockTypeUserSend &&
		isUpdatableContract(blk.ToAddress) &&
		bytes.Equal(blk.Data, updateData)
}

func isSetMaxProtocolVersionBlock(blk *nom.AccountBlock) bool {
	return blk != nil &&
		blk.BlockType == nom.BlockTypeUserSend &&
		blk.ToAddress == types.PillarContract &&
		len(blk.Data) >= 4 &&
		bytes.Equal(blk.Data[:4], pillar_contract.SelectorSetMaxProtocolVersion[:])
}

func isSetMaxProtocolVersionAtLeast(blk *nom.AccountBlock, targetVer uint16) bool {
	if !isSetMaxProtocolVersionBlock(blk) {
		return false
	}
	var maxVer uint16
	if err := pillar_contract.ABI().UnpackMethod(&maxVer, "SetMaxProtocolVersion", blk.Data); err != nil {
		return false
	}
	return maxVer >= targetVer
}

func (cu *ContractUpdater) coinbaseFrontier(
	frontierStore *chain.MomentumStore,
	uncommitted []*nom.AccountBlock,
) (types.HashHeight, error) {
	if len(uncommitted) > 0 {
		return uncommitted[len(uncommitted)-1].Identifier(), nil
	}
	return frontierStore.GetAccountStore(cu.coinbaseAddress()).Identifier()
}

func (cu *ContractUpdater) availableFusionAt(
	frontierStore *chain.MomentumStore,
	prevHH types.HashHeight,
	fusedQsr common.Uint256,
	baselineChainPlasma common.Uint256,
	isDP bool,
) (uint64, error) {
	addr := cu.coinbaseAddress()
	as, releaseAS, err := cu.ap.GetAccountStore(addr, prevHH)
	if err != nil {
		return 0, err
	}
	var curChainPlasma common.Uint256
	if as != nil {
		curChainPlasma, err = as.ChainPlasma()
		releaseAS()
		if err != nil {
			return 0, err
		}
	} else {
		releaseAS()
		curChainPlasma, err = frontierStore.GetAccountStore(addr).ChainPlasma()
		if err != nil {
			return 0, err
		}
	}

	var usedSinceMA common.Uint256
	if curChainPlasma.Cmp(baselineChainPlasma) > 0 {
		usedSinceMA, _ = curChainPlasma.Sub(baselineChainPlasma)
	}
	return pow.AvailableFusionPlasma(fusedQsr, usedSinceMA, isDP), nil
}

func (cu *ContractUpdater) signerMatchesActiveAuth(frontierStore *chain.MomentumStore, incHeight uint64) (bool, error) {
	addr := cu.coinbaseAddress()
	rec, hasRec, err := frontierStore.EffectiveAuthRecordAt(addr, incHeight)
	if err != nil {
		return false, err
	}
	if hasRec && rec.HasActiveKey() {
		return bytes.Equal(rec.ActivePubKeyWire(), cu.signer.PublicKeyWire()), nil
	}
	return true, nil
}

func (cu *ContractUpdater) shouldOmitV2PublicKey(
	frontierStore *chain.MomentumStore,
	prevHH types.HashHeight,
	incHeight uint64,
) (bool, error) {
	addr := cu.coinbaseAddress()
	rec, hasRec, err := frontierStore.EffectiveAuthRecordAt(addr, incHeight)
	if err != nil {
		return false, err
	}
	if hasRec && rec.HasActiveKey() {
		return true, nil
	}
	if prevHH.Height == 0 {
		return false, nil
	}
	as, releaseAS, err := cu.ap.GetAccountStore(addr, prevHH)
	if err != nil {
		return false, err
	}
	if as != nil {
		_, hasCached, cErr := as.GetCachedPublicKey()
		releaseAS()
		return hasCached, cErr
	}
	releaseAS()
	_, hasCached, cErr := frontierStore.GetAccountStore(addr).GetCachedPublicKey()
	return hasCached, cErr
}

func (cu *ContractUpdater) buildProbeBlock(
	frontierStore *chain.MomentumStore,
	prevHH types.HashHeight,
	target types.Address,
	data []byte,
	useV2 bool,
	withPoW bool,
) (*nom.AccountBlock, error) {
	cfg := cu.params.Config()
	if !useV2 {
		return &nom.AccountBlock{
			Version:   cfg.AccountBlockVersion,
			BlockType: nom.BlockTypeUserSend,
			Address:   cu.coinbaseAddress(),
			ToAddress: target,
			Data:      data,
		}, nil
	}
	v2 := cfg.AccountBlockVersionV2
	if v2 == 0 {
		v2 = 2
	}
	var incH uint64
	if hh, err := frontierStore.Identifier(); err == nil && hh.Height > 0 {
		incH = hh.Height + 1
	}
	omitPK, err := cu.shouldOmitV2PublicKey(frontierStore, prevHH, incH)
	if err != nil {
		return nil, err
	}
	var pk []byte
	if !omitPK {
		pk = cu.signer.PublicKeyWire()
	}
	sigLen, ok := crypto.ExpectedWireSigSize(cu.signer.AlgID())
	if !ok {
		return nil, crypto.ErrUnsupportedPQAlg
	}
	var equix []byte
	var diff uint64
	if withPoW {
		diff = 1
		equix = make([]byte, crypto.EquiXSolutionSize)
	}
	sig := make([]byte, sigLen)
	sig[0] = cu.signer.AlgID()
	return &nom.AccountBlock{
		Version:       v2,
		BlockType:     nom.BlockTypeUserSend,
		Address:       cu.coinbaseAddress(),
		ToAddress:     target,
		Data:          data,
		Difficulty:    diff,
		PublicKey:     pk,
		Signature:     sig,
		EquiXSolution: equix,
	}, nil
}

func (cu *ContractUpdater) needsProtocolVersionAttestation(
	frontierStore *chain.MomentumStore,
	targetVer uint16,
) (bool, error) {
	if targetVer < common.ProtocolVersionPhase10 {
		return false, nil
	}
	addr := cu.coinbaseAddress()
	prodKey := pillar_contract.ProducingPillarNameKey(addr)
	rawName, ok, err := frontierStore.GetAccountStore(types.PillarContract).GetStorage(prodKey[:])
	if err != nil || !ok || len(rawName) == 0 {
		return false, err
	}
	var name string
	if err := pillar_contract.ABI().UnpackVariable(&name, "producingPillarName", rawName); err != nil {
		return false, err
	}
	infoKey := pillar_contract.PillarInfoKey(name)
	rawInfo, ok, err := frontierStore.GetAccountStore(types.PillarContract).GetStorage(infoKey[:])
	if err != nil || !ok || len(rawInfo) == 0 {
		return false, err
	}
	info := &pillar_contract.PillarInfo{}
	if err := pillar_contract.ABI().UnpackVariable(info, "pillarInfo", rawInfo); err != nil {
		return false, err
	}
	if !info.IsActive() || info.BlockProducingAddress != addr {
		return false, nil
	}
	pv, hasPV, err := pillar_contract.GetPillarProtocolVersionFromStore(frontierStore, name)
	if err != nil {
		return false, err
	}
	if hasPV && pv != nil && pv.MaxVersion >= targetVer {
		return false, nil
	}
	// Do not re-send while a recently confirmed SetMaxProtocolVersion(>= targetVer)
	// send from coinbase is already sitting in PillarContract's unreceived mailbox (H-1).
	coinbaseAS := frontierStore.GetAccountStore(addr)
	pillarAS := frontierStore.GetAccountStore(types.PillarContract)
	if hh, idErr := coinbaseAS.Identifier(); idErr == nil && hh.Height > 0 {
		minH := uint64(1)
		if hh.Height > 32 {
			minH = hh.Height - 32
		}
		for h := hh.Height; h >= minH; h-- {
			b, bErr := coinbaseAS.ByHeight(h)
			if bErr != nil || b == nil {
				break
			}
			if isSetMaxProtocolVersionAtLeast(b, targetVer) {
				received, rErr := pillarAS.IsReceived(b.Hash)
				if rErr == nil && !received {
					return false, nil
				}
			}
			if h == 1 {
				break
			}
		}
	}
	return true, nil
}

func (cu *ContractUpdater) contractNeedsUpdate(
	frontierStore *chain.MomentumStore,
	frontierMom *nom.Momentum,
	target types.Address,
) (bool, error) {
	cfg := cu.params.Config()

	if target == types.AcceleratorContract {
		if !frontierStore.IsSporkActive(types.Hash(cfg.AcceleratorSporkID)) {
			return false, nil
		}
		genesisTs := cfg.GenesisTimestampSec
		if m1, err := frontierStore.ByHeight(1); err == nil && m1 != nil && m1.TimestampUnix > 0 {
			genesisTs = int64(m1.TimestampUnix)
		}
		if genesisTs+cfg.AcceleratorDurationSec < int64(frontierMom.TimestampUnix) {
			return false, nil
		}
	}

	minGap := cfg.UpdateMinMomentumHeightDiff
	if minGap == 0 {
		minGap = abi_common.UpdateMinMomentumHeightDiff
	}

	lastUpdateHeight, err := readContractLastUpdateHeight(frontierStore, target)
	if err != nil {
		return false, err
	}
	if frontierMom.Height < lastUpdateHeight || frontierMom.Height-lastUpdateHeight < minGap {
		return false, nil
	}
	return true, nil
}

func (cu *ContractUpdater) buildAndSubmitCoinbaseSend(
	ctx context.Context,
	ticket chain.AdmissionTicket,
	frontierStore *chain.MomentumStore,
	frontierMom *nom.Momentum,
	target types.Address,
	data []byte,
	prevHH types.HashHeight,
	fusedPlasma uint64,
	difficulty uint64,
	useV2 bool,
	isDP bool,
	pF, pW uint64,
) (*nom.AccountBlock, error) {
	return cu.buildAndSubmitCoinbaseSendWithPremined(
		ctx,
		ticket,
		frontierStore,
		frontierMom,
		target,
		data,
		prevHH,
		fusedPlasma,
		difficulty,
		false,
		nom.Nonce{},
		nil,
		useV2,
		isDP,
		pF,
		pW,
	)
}

func (cu *ContractUpdater) buildAndSubmitCoinbaseSendWithPremined(
	ctx context.Context,
	ticket chain.AdmissionTicket,
	frontierStore *chain.MomentumStore,
	frontierMom *nom.Momentum,
	target types.Address,
	data []byte,
	prevHH types.HashHeight,
	fusedPlasma uint64,
	difficulty uint64,
	hasPremined bool,
	preNonce nom.Nonce,
	preEquiX []byte,
	useV2 bool,
	isDP bool,
	pF, pW uint64,
) (*nom.AccountBlock, error) {
	cfg := cu.params.Config()
	chainID := frontierMom.ChainIdentifier
	if chainID == 0 {
		chainID = cfg.ChainIdentifier
	}
	coinbaseAddr := cu.coinbaseAddress()
	version := cfg.AccountBlockVersion
	var pubKey []byte
	nonce := preNonce
	var equixSol []byte
	if len(preEquiX) > 0 {
		equixSol = append([]byte(nil), preEquiX...)
	}

	if useV2 {
		version = cfg.AccountBlockVersionV2
		if version == 0 {
			version = 2
		}
		omitPK, err := cu.shouldOmitV2PublicKey(frontierStore, prevHH, frontierMom.Height+1)
		if err != nil {
			return nil, err
		}
		if !omitPK {
			pubKey = cu.signer.PublicKeyWire()
		}
		if difficulty > 0 && !hasPremined {
			var mErr error
			nonce, equixSol, mErr = pow.MineEquiXPoW(ctx, chainID, coinbaseAddr, prevHH.Hash, difficulty)
			if mErr != nil {
				return nil, mErr
			}
		}
	} else {
		pubKey = cu.signer.PublicKeyV1()
		if difficulty > 0 && !hasPremined {
			var mErr error
			nonce, mErr = pow.MinePoWNonce(ctx, coinbaseAddr, prevHH.Hash, difficulty)
			if mErr != nil {
				return nil, mErr
			}
		}
	}

	blk := &nom.AccountBlock{
		Version:              version,
		ChainIdentifier:      chainID,
		BlockType:            nom.BlockTypeUserSend,
		PreviousHash:         prevHH.Hash,
		Height:               prevHH.Height + 1,
		MomentumAcknowledged: frontierMom.Identifier(),
		Address:              coinbaseAddr,
		ToAddress:            target,
		TokenStandard:        types.ZnnTokenStandard,
		Amount:               common.ZeroUint256(),
		Data:                 append([]byte(nil), data...),
		FusedPlasma:          fusedPlasma,
		Difficulty:           difficulty,
		Nonce:                nonce,
		PublicKey:            pubKey,
		EquiXSolution:        equixSol,
	}
	blk.Hash = blk.ComputeHash()
	var sig []byte
	var err error
	if useV2 {
		sig, err = cu.signer.SignBound(crypto.DomainAccountBlockV2, blk.Hash[:])
	} else {
		sig, err = cu.signer.SignV1(blk.Hash[:])
	}
	if err != nil {
		return nil, err
	}
	blk.Signature = sig

	vctx := verifier.NewStoreContext(frontierStore, cu.mp, cu.ap, cu.params)
	if cu.storeLoader != nil {
		vctx = vctx.WithMomentumStoreLoader(cu.storeLoader)
	}

	contractReceiveRules := vmerr.ContractReceiveRulesActiveWithParams(cu.params, frontierMom.Height+1)
	tx, err := cu.sup.ApplyBlock(vctx, blk, supervisor.ApplyOptions{
		StrictPoW:            true,
		ContractReceiveRules: contractReceiveRules,
		External:             true,
		StoreLoader:          cu.storeLoader,
		MomentumStore:        frontierStore,
	})
	if err != nil {
		return nil, err
	}

	if err := cu.ap.AddAccountBlockTransactionWithTicket(ticket, tx, isDP, pF, pW); err != nil {
		return nil, err
	}
	return tx.Block, nil
}

func readBeneficiaryFusedQsr(ms *chain.MomentumStore, beneficiary types.Address) (common.Uint256, error) {
	k := plasma.FusedAmountKey(beneficiary)
	raw, ok, err := ms.GetAccountStore(types.PlasmaContract).GetStorage(k[:])
	if err != nil || !ok || len(raw) == 0 {
		return common.ZeroUint256(), err
	}
	if len(raw) == 32 {
		var b32 [32]byte
		copy(b32[:], raw)
		return common.FromBytes32(b32), nil
	}
	return common.FromBytes(raw)
}

func readContractLastUpdateHeight(ms *chain.MomentumStore, contract types.Address) (uint64, error) {
	k := abi_common.LastUpdateKey()
	raw, ok, err := ms.GetAccountStore(contract).GetStorage(k[:])
	if err != nil || !ok || len(raw) == 0 {
		return 0, err
	}
	var lu abi_common.LastUpdate
	if err := abi_common.CommonABI().UnpackVariable(&lu, "lastUpdate", raw); err != nil {
		return 0, err
	}
	return lu.Height, nil
}
