package verifier

import (
	"bytes"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"fmt"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

var (
	selAuthRescueWithPoKoS            = [4]byte{0x60, 0xc3, 0xb4, 0x70}
	selAuthUpgradeHybridToPureMLDSA44 = [4]byte{0xe2, 0x04, 0x3a, 0x81}
)

// PreverifyFlags is a bitmask recording which stateless cryptographic checks
// were pre-computed in Stage 2 parallel pre-verification (spec/02 §4.2).
type PreverifyFlags uint8

const (
	// PreverifyHash indicates ComputeHash() == Hash was evaluated.
	PreverifyHash PreverifyFlags = 1 << iota
	// PreverifySig indicates classical v1 Ed25519 signature verification over Hash was evaluated.
	PreverifySig
	// PreverifyPoW indicates PoW (v1 SHA3-256 or v2 Equi-X) was evaluated.
	PreverifyPoW
	// PreverifyAuthSig indicates v2 BoundSigningDigest PQ/cached-key signature verification was evaluated.
	PreverifyAuthSig
)

// PreverifiedBlock caches Stage-2 stateless cryptographic verdicts bound to an
// exact *nom.AccountBlock pointer and immutable snapshots of every input each
// verdict depends on (the full ComputeHash preimage fields, PublicKey and
// Signature, and the PoW fields), so Stage-4 sequential verification skips
// redundant SHA3-256, Ed25519, and PoW math while preserving exact
// spec/05 §3.1–§3.2 error precedence and preventing cache poisoning via
// copies or in-place mutations.
//
// The snapshots catch changes made between calls, not during one. While
// PreverifyAccountBlock runs, and while any verification call that consults
// this PreverifiedBlock runs, callers must keep the block, the slices it
// references (Data, PublicKey, Signature, DescendantBlocks), and each
// descendant block (its Hash in particular) unchanged. A concurrent write
// during either call is a data race, and the cached verdict may then
// describe bytes other than the ones being verified.
type PreverifiedBlock struct {
	Block     *nom.AccountBlock
	BlockHash types.Hash
	ValidMask PreverifyFlags
	HashOK    bool
	SigOK     bool
	PoWOK     bool

	// hashSnap is set only by PreverifyAccountBlock alongside PreverifyHash;
	// a PreverifiedBlock built any other way never reuses HashOK.
	hashSnap      *accountBlockHashSnapshot
	pubKeySnap    []byte
	sigSnap       []byte
	authTupleSnap [32]byte
	versionSnap   uint64
	chainIDSnap   uint64
	addrSnap      types.Address
	prevHashSnap  types.Hash
	diffSnap      uint64
	nonceSnap     nom.Nonce
	equiXSnap     []byte
}

// accountBlockHashInputs holds the fixed-width AccountBlock fields that enter
// the ComputeHash preimage (spec/03 §2.3). It is comparable, so matchesHash
// checks all of them with a single ==.
type accountBlockHashInputs struct {
	version              uint64
	chainIdentifier      uint64
	blockType            uint64
	previousHash         types.Hash
	height               uint64
	momentumAcknowledged types.HashHeight
	address              types.Address
	toAddress            types.Address
	amount               common.Uint256
	tokenStandard        types.ZenonTokenStandard
	fromBlockHash        types.Hash
	fusedPlasma          uint64
	difficulty           uint64
	nonce                nom.Nonce
}

func accountBlockHashInputsOf(block *nom.AccountBlock) accountBlockHashInputs {
	return accountBlockHashInputs{
		version:              block.Version,
		chainIdentifier:      block.ChainIdentifier,
		blockType:            block.BlockType,
		previousHash:         block.PreviousHash,
		height:               block.Height,
		momentumAcknowledged: block.MomentumAcknowledged,
		address:              block.Address,
		toAddress:            block.ToAddress,
		amount:               block.Amount,
		tokenStandard:        block.TokenStandard,
		fromBlockHash:        block.FromBlockHash,
		fusedPlasma:          block.FusedPlasma,
		difficulty:           block.Difficulty,
		nonce:                block.Nonce,
	}
}

// accountBlockHashSnapshot is a deep copy of every AccountBlock field that
// enters ComputeHash, taken when HashOK was computed. If a hashed field is
// later changed in place without a matching Hash update, matchesHash misses
// and verification recomputes the hash instead of trusting a stale verdict.
//
// Hash is bound separately through PreverifiedBlock.BlockHash. BasePlasma,
// TotalPlasma, ChangesHash, PublicKey, and Signature are not in the preimage
// and cannot change the ComputeHash result, so they are not captured here.
type accountBlockHashSnapshot struct {
	fixed accountBlockHashInputs
	// descendantHashes records DescendantBlocks exactly as ComputeHash reads
	// them: one Hash per element, in order, with a nil element recorded as
	// types.ZeroHash.
	descendantHashes []types.Hash
	// data is a private copy of Data. ComputeHash hashes nil and empty Data
	// identically, and bytes.Equal treats them as equal too.
	data []byte
}

func newAccountBlockHashSnapshot(block *nom.AccountBlock) *accountBlockHashSnapshot {
	s := &accountBlockHashSnapshot{
		fixed: accountBlockHashInputsOf(block),
		data:  bytes.Clone(block.Data),
	}
	if len(block.DescendantBlocks) > 0 {
		s.descendantHashes = make([]types.Hash, len(block.DescendantBlocks))
		for i, d := range block.DescendantBlocks {
			if d != nil {
				s.descendantHashes[i] = d.Hash
			}
		}
	}
	return s
}

func (s *accountBlockHashSnapshot) matches(block *nom.AccountBlock) bool {
	if s == nil || block == nil {
		return false
	}
	if s.fixed != accountBlockHashInputsOf(block) {
		return false
	}
	if len(s.descendantHashes) != len(block.DescendantBlocks) {
		return false
	}
	for i, d := range block.DescendantBlocks {
		var h types.Hash
		if d != nil {
			h = d.Hash
		}
		if h != s.descendantHashes[i] {
			return false
		}
	}
	return bytes.Equal(s.data, block.Data)
}

func (pv *PreverifiedBlock) matchesHash(block *nom.AccountBlock) bool {
	return pv != nil && block != nil &&
		pv.Block == block &&
		pv.BlockHash == block.Hash &&
		pv.ValidMask&PreverifyHash != 0 &&
		pv.hashSnap.matches(block)
}

func (pv *PreverifiedBlock) matchesSig(block *nom.AccountBlock) bool {
	return pv != nil && block != nil &&
		pv.Block == block &&
		pv.BlockHash == block.Hash &&
		pv.ValidMask&PreverifySig != 0 &&
		block.Version < 2 &&
		bytes.Equal(pv.pubKeySnap, block.PublicKey) &&
		bytes.Equal(pv.sigSnap, block.Signature)
}

func (pv *PreverifiedBlock) matchesAuthSig(block *nom.AccountBlock, effectivePubWire []byte, isPostSunset bool) bool {
	return pv != nil && block != nil &&
		pv.Block == block &&
		pv.BlockHash == block.Hash &&
		pv.ValidMask&PreverifyAuthSig != 0 &&
		block.Version >= 2 &&
		bytes.Equal(pv.pubKeySnap, block.PublicKey) &&
		bytes.Equal(pv.sigSnap, block.Signature) &&
		pv.authTupleSnap == ComputePreverifyAuthTuple(block, effectivePubWire, isPostSunset)
}

func (pv *PreverifiedBlock) matchesPoW(block *nom.AccountBlock) bool {
	if pv == nil || block == nil ||
		pv.Block != block ||
		pv.BlockHash != block.Hash ||
		pv.ValidMask&PreverifyPoW == 0 ||
		pv.addrSnap != block.Address ||
		pv.prevHashSnap != block.PreviousHash ||
		pv.diffSnap != block.Difficulty ||
		pv.nonceSnap != block.Nonce {
		return false
	}
	if block.Version >= 2 {
		return pv.versionSnap == block.Version &&
			pv.chainIDSnap == block.ChainIdentifier &&
			bytes.Equal(pv.equiXSnap, block.EquiXSolution)
	}
	return pv.versionSnap < 2
}

func isPostSunsetHybridUpgradeEscape(block *nom.AccountBlock) bool {
	if block == nil || block.BlockType != nom.BlockTypeUserSend || block.ToAddress != types.AuthRegistryContract || len(block.Data) < 4 {
		return false
	}
	var sel [4]byte
	copy(sel[:], block.Data[:4])
	return sel == selAuthUpgradeHybridToPureMLDSA44
}

// ComputePreverifyAuthTuple computes a collision-free length-framed SHA3-256
// commitment over every input governing AccountBlock v2 BoundSigningDigest
// verification (DomainAccountBlockV2, Version, BlockType, Address, ToAddress,
// 4-byte method selector, isPostSunset, resolved effectivePubWire, Block.Hash,
// inline Block.PublicKey, and Block.Signature; F-08).
func ComputePreverifyAuthTuple(block *nom.AccountBlock, effectivePubWire []byte, isPostSunset bool) [32]byte {
	var out [32]byte
	if block == nil {
		return out
	}
	h := sha3.New256()
	var buf [16]byte
	writeLP := func(b []byte) {
		binary.BigEndian.PutUint32(buf[:4], uint32(len(b)))
		_, _ = h.Write(buf[:4])
		_, _ = h.Write(b)
	}
	writeLP([]byte(crypto.DomainAccountBlockV2))
	binary.BigEndian.PutUint64(buf[:8], block.Version)
	binary.BigEndian.PutUint64(buf[8:16], block.BlockType)
	_, _ = h.Write(buf[:16])
	_, _ = h.Write(block.Address[:])
	_, _ = h.Write(block.ToAddress[:])
	if len(block.Data) >= 4 {
		_, _ = h.Write([]byte{1})
		_, _ = h.Write(block.Data[:4])
	} else {
		_, _ = h.Write([]byte{0, 0, 0, 0, 0})
	}
	if isPostSunset {
		_, _ = h.Write([]byte{1})
	} else {
		_, _ = h.Write([]byte{0})
	}
	writeLP(effectivePubWire)
	_, _ = h.Write(block.Hash[:])
	writeLP(block.PublicKey)
	writeLP(block.Signature)
	h.Sum(out[:0])
	return out
}

// PreverifyAccountBlock computes stateless hash, signature, and PoW verdicts
// for block completely outside DB locks (spec/02 §4.2). Safe to run concurrently
// across GOMAXPROCS workers.
func PreverifyAccountBlock(block *nom.AccountBlock) *PreverifiedBlock {
	return PreverifyAccountBlockWithView(block, nil, 0, false, nil)
}

// PreverifyAccountBlockWithView computes Stage-2 parallel hash, PoW (v1 SHA3-256
// and v2 Equi-X), and signature (v1 Ed25519 and v2 BoundSigningDigest PQ, resolving
// cached [0x09] and AuthRegistry[0x01] keys lock-free from view and caching
// parsed PQ verifier keys in keyCache) completely outside DB locks (F-08).
func PreverifyAccountBlockWithView(
	block *nom.AccountBlock,
	view *storage.FrontierView,
	incHeight uint64,
	isPostSunset bool,
	keyCache *chain.ActiveKeyCache,
) *PreverifiedBlock {
	if block == nil {
		return nil
	}
	pv := &PreverifiedBlock{
		Block:        block,
		BlockHash:    block.Hash,
		pubKeySnap:   append([]byte(nil), block.PublicKey...),
		sigSnap:      append([]byte(nil), block.Signature...),
		versionSnap:  block.Version,
		chainIDSnap:  block.ChainIdentifier,
		addrSnap:     block.Address,
		prevHashSnap: block.PreviousHash,
		diffSnap:     block.Difficulty,
		nonceSnap:    block.Nonce,
		equiXSnap:    append([]byte(nil), block.EquiXSolution...),
	}
	if block.Hash != types.ZeroHash {
		pv.hashSnap = newAccountBlockHashSnapshot(block)
		pv.HashOK = block.ComputeHash() == block.Hash
		pv.ValidMask |= PreverifyHash
	}
	if !types.IsEmbeddedAddress(block.Address) {
		if block.Version < 2 {
			if len(block.PublicKey) > 0 && len(block.Signature) > 0 {
				pv.SigOK = len(block.PublicKey) == 32 && crypto.VerifyEd25519(block.PublicKey, block.Hash[:], block.Signature)
				pv.ValidMask |= PreverifySig
			}
			if block.Difficulty > 0 && block.Difficulty < (uint64(1)<<63) {
				pv.PoWOK = pow.CheckPoWNonce(block)
				pv.ValidMask |= PreverifyPoW
			}
		} else {
			if len(block.Signature) > 0 {
				var effectivePub []byte
				if len(block.PublicKey) > 0 {
					effectivePub = pv.pubKeySnap
				} else if view != nil {
					if rec, hasRec, err := chain.ReadEffectiveAuthRecordFromReader(view, block.Address, incHeight); err == nil && hasRec && rec.HasActiveKey() {
						effectivePub = rec.ActivePubKeyWire()
					} else if cached, hasCached, cErr := chain.ReadCachedPublicKeyFromReader(view, block.Address); cErr == nil && hasCached {
						effectivePub = cached
					}
				}
				if len(effectivePub) > 0 {
					var parsedKey *crypto.ParsedPQPublicKey
					var pErr error
					if keyCache != nil {
						parsedKey, pErr = keyCache.GetOrParse(block.Address, effectivePub)
					} else {
						parsedKey, pErr = crypto.ParsePQPublicKey(effectivePub)
					}
					if pErr == nil && parsedKey != nil {
						if isPostSunset && parsedKey.AlgID() == crypto.AlgHybridEdMLDSA44 && isPostSunsetHybridUpgradeEscape(block) {
							pv.SigOK = parsedKey.VerifyHybridMLDSAHalfBound(crypto.DomainAccountBlockV2, pv.BlockHash[:], pv.sigSnap)
						} else {
							pv.SigOK = parsedKey.VerifyBound(crypto.DomainAccountBlockV2, pv.BlockHash[:], pv.sigSnap)
						}
					} else {
						pv.SigOK = false
					}
					pv.authTupleSnap = ComputePreverifyAuthTuple(block, effectivePub, isPostSunset)
					pv.ValidMask |= PreverifyAuthSig
				}
			}
			if block.Difficulty > 0 && len(pv.equiXSnap) == crypto.EquiXSolutionSize {
				pv.PoWOK = pow.CheckEquiXPoW(block)
				pv.ValidMask |= PreverifyPoW
			}
		}
	}
	return pv
}

// MomentumStoreLoader resolves a read-only MomentumStore at an arbitrary
// canonical (Hash, Height) together with its release function.
type MomentumStoreLoader func(hh types.HashHeight) (*chain.MomentumStore, func(), error)

// Context provides read-only chain state, protocol parameters, and optional
// Stage-2 pre-verification caches to the AccountBlock and Momentum verifiers.
type Context struct {
	momentumPool    *chain.MomentumPool
	accountPool     *chain.AccountPool
	pinnedStore     *chain.MomentumStore
	storeLoader     MomentumStoreLoader
	params          *common.ProtocolParams
	inclusionHeight uint64

	preverifiedBlocks map[*nom.AccountBlock]*PreverifiedBlock
	preverifiedMom    *PreverifiedMomentum
}

// NewPoolContext constructs a verifier Context backed by a live MomentumPool
// and AccountPool. params defaults to common.AlphanetParams() when nil.
func NewPoolContext(mp *chain.MomentumPool, ap *chain.AccountPool, params *common.ProtocolParams) *Context {
	if params == nil {
		params = defaultAlphanetParams
	}
	return &Context{
		momentumPool: mp,
		accountPool:  ap,
		params:       params,
	}
}

// NewStoreContext constructs a verifier Context anchored to a pinned
// MomentumStore snapshot or momentum staging overlay. mp and ap may be nil;
// when ap is nil, AccountStoreAt resolves directly from ms.
func NewStoreContext(
	ms *chain.MomentumStore,
	mp *chain.MomentumPool,
	ap *chain.AccountPool,
	params *common.ProtocolParams,
) *Context {
	if params == nil {
		params = defaultAlphanetParams
	}
	return &Context{
		momentumPool: mp,
		accountPool:  ap,
		pinnedStore:  ms,
		params:       params,
	}
}

// Params returns the immutable ProtocolParams configured on ctx.
func (c *Context) Params() *common.ProtocolParams {
	if c == nil || c.params == nil {
		return defaultAlphanetParams
	}
	return c.params
}

// AccountPool returns the AccountPool configured on ctx (may be nil).
func (c *Context) AccountPool() *chain.AccountPool {
	if c == nil {
		return nil
	}
	return c.accountPool
}

// HasStoreLoader reports whether ctx can resolve historical MomentumStores
// beyond pinnedStore (via an explicit storeLoader or momentumPool).
func (c *Context) HasStoreLoader() bool {
	return c != nil && (c.storeLoader != nil || c.momentumPool != nil)
}

// WithMomentumStoreLoader returns a shallow copy of ctx with a custom
// historical MomentumStoreLoader.
func (c *Context) WithMomentumStoreLoader(loader MomentumStoreLoader) *Context {
	if c == nil {
		return &Context{storeLoader: loader, params: common.AlphanetParams()}
	}
	cp := *c
	cp.storeLoader = loader
	return &cp
}

// WithPreverified returns a shallow copy of ctx with pre-verified block
// verdicts attached for Stage-2 -> Stage-4 handoff.
func (c *Context) WithPreverified(blocks ...*PreverifiedBlock) *Context {
	var cp Context
	if c != nil {
		cp = *c
	} else {
		cp.params = common.AlphanetParams()
	}
	m := make(map[*nom.AccountBlock]*PreverifiedBlock, len(cp.preverifiedBlocks)+len(blocks))
	for k, v := range cp.preverifiedBlocks {
		m[k] = v
	}
	for _, pv := range blocks {
		if pv != nil && pv.Block != nil {
			m[pv.Block] = pv
		}
	}
	cp.preverifiedBlocks = m
	return &cp
}

// InclusionHeight returns the explicit inclusion momentum height configured on ctx (or 0 when unset).
func (c *Context) InclusionHeight() uint64 {
	if c == nil {
		return 0
	}
	return c.inclusionHeight
}

// WithInclusionHeight returns a shallow copy of ctx evaluating H_inc-gated
// consensus rules (Spork #10 PQAccounts, Spork #14 LegacyCryptoSunset, Step-0
// AuthRegistry promotions) at exact momentum height h.
func (c *Context) WithInclusionHeight(h uint64) *Context {
	var cp Context
	if c != nil {
		cp = *c
	} else {
		cp.params = defaultAlphanetParams
	}
	cp.inclusionHeight = h
	return &cp
}

// WithMomentumStore returns a shallow copy of ctx bound to pinnedStore while
// preserving all other context fields (including any attached storeLoader and
// preverified verdicts) without re-cloning the preverified block map.
func (c *Context) WithMomentumStore(ms *chain.MomentumStore) *Context {
	var cp Context
	if c != nil {
		cp = *c
	} else {
		cp.params = defaultAlphanetParams
	}
	cp.pinnedStore = ms
	return &cp
}

// WithPreverifiedMomentum returns a shallow copy of ctx with a Stage-2
// PreverifiedMomentum (and its nested block verdicts) attached.
func (c *Context) WithPreverifiedMomentum(pm *PreverifiedMomentum) *Context {
	var cp Context
	if c != nil {
		cp = *c
	} else {
		cp.params = common.AlphanetParams()
	}
	cp.preverifiedMom = pm
	if pm != nil && len(pm.Blocks) > 0 {
		m := make(map[*nom.AccountBlock]*PreverifiedBlock, len(cp.preverifiedBlocks)+len(pm.Blocks))
		for k, v := range cp.preverifiedBlocks {
			m[k] = v
		}
		for k, v := range pm.Blocks {
			if k != nil && v != nil && v.Block == k {
				m[k] = v
			}
		}
		cp.preverifiedBlocks = m
	}
	return &cp
}

func (c *Context) preverifiedBlock(block *nom.AccountBlock) *PreverifiedBlock {
	if c == nil || block == nil || len(c.preverifiedBlocks) == 0 {
		return nil
	}
	pv := c.preverifiedBlocks[block]
	if pv != nil && pv.Block == block && pv.BlockHash == block.Hash {
		return pv
	}
	return nil
}

// FrontierStore acquires the frontier MomentumStore snapshot and its release fn.
func (c *Context) FrontierStore() (*chain.MomentumStore, func(), error) {
	if c == nil {
		return nil, func() {}, chain.ErrNilStore
	}
	if c.pinnedStore != nil {
		return c.pinnedStore, func() {}, nil
	}
	if c.momentumPool != nil {
		ms, release := c.momentumPool.GetFrontierMomentumStore()
		if ms == nil {
			return nil, func() {}, chain.ErrMomentumPoolClosed
		}
		return ms, release, nil
	}
	return nil, func() {}, chain.ErrNilStore
}

// MomentumStoreAt resolves the read-only MomentumStore at canonical hh.
func (c *Context) MomentumStoreAt(hh types.HashHeight) (*chain.MomentumStore, func(), error) {
	if c == nil {
		return nil, func() {}, chain.ErrNilStore
	}
	if hh.Height == 0 || hh.Hash == types.ZeroHash {
		return nil, func() {}, chain.ErrMomentumNotFound
	}
	if c.pinnedStore != nil {
		id, err := c.pinnedStore.Identifier()
		if err != nil {
			return nil, func() {}, err
		}
		if id == hh {
			return c.pinnedStore, func() {}, nil
		}
	}
	if c.storeLoader != nil {
		return c.storeLoader(hh)
	}
	if c.momentumPool != nil {
		return c.momentumPool.GetMomentumStoreAt(hh)
	}
	return nil, func() {}, chain.ErrMomentumNotFound
}

// AccountStoreAt resolves the read-only AccountStore positioned at (addr, hh).
// Returns (nil, noop, nil) if hh does not match addr's frontier or uncommitted chain.
func (c *Context) AccountStoreAt(
	frontierStore *chain.MomentumStore,
	addr types.Address,
	hh types.HashHeight,
) (*chain.AccountStore, func(), error) {
	return c.AccountStoreAtOverBase(frontierStore, addr, hh, nil, nil)
}

// AccountStoreAtOverBase resolves the read-only AccountStore at (addr, hh),
// layering any uncommitted AccountPool entries over an optional custom committed
// base reader (such as a Step-0 AuthRegistryContract overlay; H-3).
func (c *Context) AccountStoreAtOverBase(
	frontierStore *chain.MomentumStore,
	addr types.Address,
	hh types.HashHeight,
	baseReader storage.KVReader,
	basePrefix []byte,
) (*chain.AccountStore, func(), error) {
	if c != nil && c.accountPool != nil {
		as, release, err := c.accountPool.GetAccountStoreOverBase(addr, hh, baseReader, basePrefix)
		if err != nil {
			return nil, func() {}, err
		}
		if as != nil {
			return as, release, nil
		}
		release()
	}
	if frontierStore != nil {
		as := frontierStore.GetAccountStore(addr)
		curHH, err := as.Identifier()
		if err != nil {
			return nil, func() {}, err
		}
		if curHH == hh {
			return as, func() {}, nil
		}
	}
	return nil, func() {}, nil
}

// accountBlockContext holds resolved read-only stores for a single account
// block verification pass (spec/05 §3.1 #2).
type accountBlockContext struct {
	frontierStore    *chain.MomentumStore
	releaseFrontier  func()
	frontierMomentum *nom.Momentum
	frontierHH       types.HashHeight
	accountStore     *chain.AccountStore
	releaseAccount   func()
}

func (ac *accountBlockContext) release() {
	if ac == nil {
		return
	}
	if ac.releaseAccount != nil {
		ac.releaseAccount()
		ac.releaseAccount = nil
	}
	if ac.releaseFrontier != nil {
		ac.releaseFrontier()
		ac.releaseFrontier = nil
	}
}

func (ac *accountBlockContext) expectedChainID(params *common.ProtocolParams) uint64 {
	if ac != nil && ac.frontierMomentum != nil && ac.frontierMomentum.ChainIdentifier != 0 {
		return ac.frontierMomentum.ChainIdentifier
	}
	return params.ChainIdentifier()
}

// getAccountBlockContext implements exact spec/05 §3.1 #2 (getContext).
func getAccountBlockContext(ctx *Context, block *nom.AccountBlock) (*accountBlockContext, error) {
	if block == nil {
		return nil, vmerr.InternalError(nom.ErrNilAccountBlock)
	}
	if ctx == nil {
		return nil, vmerr.InternalError(chain.ErrNilStore)
	}

	if block.Height == 0 {
		return nil, vmerr.ErrABMHeightMissing
	}
	if block.Height == 1 && block.PreviousHash != types.ZeroHash {
		return nil, vmerr.ErrABPrevHashMustBeZero
	}
	if block.Height != 1 && block.PreviousHash == types.ZeroHash {
		return nil, vmerr.ErrABPrevHashMissing
	}
	if block.MomentumAcknowledged == types.ZeroHashHeight {
		return nil, vmerr.ErrABMAMustNotBeZero
	}

	frontierStore, releaseFrontier, err := ctx.FrontierStore()
	if err != nil {
		return nil, vmerr.InternalError(err)
	}

	ac := &accountBlockContext{
		frontierStore:   frontierStore,
		releaseFrontier: releaseFrontier,
	}

	frontierHH, err := frontierStore.Identifier()
	if err != nil {
		ac.release()
		return nil, vmerr.InternalError(err)
	}
	ac.frontierHH = frontierHH

	if frontierHH.Height > 0 {
		fm, err := frontierStore.FrontierHeader()
		if err != nil {
			ac.release()
			return nil, vmerr.InternalError(err)
		}
		ac.frontierMomentum = fm
	}

	if types.IsEmbeddedAddress(block.Address) {
		canonical, err := frontierStore.IsCanonical(block.MomentumAcknowledged)
		if err != nil {
			ac.release()
			return nil, vmerr.InternalError(err)
		}
		if !canonical {
			ac.release()
			return nil, vmerr.ErrABMAMissing
		}
	}

	// For any block carrying DescendantBlocks (d_0 .. d_{k-1} at heights
	// prevHeight+1 .. prevHeight+k and parent at prevHeight+k+1; spec/05 §4 #6,
	// P7-41), always anchor AccountStoreAt strictly at d_0.Previous() so both
	// ContractReceive linkage and chained non-ContractReceive descendant blocks
	// resolve against the first descendant's predecessor without panicking on nil.
	linkPrevHH := block.Previous()
	if len(block.DescendantBlocks) > 0 {
		first := block.DescendantBlocks[0]
		if block.BlockType == nom.BlockTypeContractReceive {
			if first == nil || first.Height == 0 {
				ac.release()
				return nil, vmerr.DescendantVerifyError(vmerr.ErrABMHeightMissing)
			}
			if first.Height == 1 && first.PreviousHash != types.ZeroHash {
				ac.release()
				return nil, vmerr.DescendantVerifyError(vmerr.ErrABPrevHashMustBeZero)
			}
			if first.Height != 1 && first.PreviousHash == types.ZeroHash {
				ac.release()
				return nil, vmerr.DescendantVerifyError(vmerr.ErrABPrevHashMissing)
			}
		} else if first == nil || first.Height == 0 {
			ac.release()
			return nil, vmerr.ErrABPreviousMissing
		}
		linkPrevHH = first.Previous()
	}

	as, releaseAccount, err := ctx.AccountStoreAt(frontierStore, block.Address, linkPrevHH)
	if err != nil {
		ac.release()
		return nil, vmerr.InternalError(err)
	}

	if as == nil {
		globalStore := frontierStore.GetAccountStore(block.Address)
		globalFrontier, err := globalStore.Frontier()
		if err != nil {
			ac.release()
			return nil, vmerr.InternalError(err)
		}
		if globalFrontier != nil && globalFrontier.Height > linkPrevHH.Height {
			if linkPrevHH.Hash != types.ZeroHash {
				byHash, err := globalStore.ByHash(linkPrevHH.Hash)
				if err != nil {
					ac.release()
					return nil, vmerr.InternalError(err)
				}
				if byHash != nil {
					ac.release()
					return nil, vmerr.ErrABPrevHasCementedOnTop
				}
			}
			ac.release()
			return nil, vmerr.ErrABPrevHeightExists
		}
		ac.release()
		return nil, vmerr.ErrABPreviousMissing
	}

	ac.accountStore = as
	ac.releaseAccount = releaseAccount
	return ac, nil
}

// VerifyAccountBlock verifies an AccountBlock following the exact spec/05 §3.1
// check order:
//   - strictPoW=true: standalone mempool admission (AccountBlock)
//   - strictPoW=false: in-momentum verification (AccountBlockInMomentum, PR #346)
func VerifyAccountBlock(ctx *Context, block *nom.AccountBlock, strictPoW bool) error {
	if block == nil {
		return vmerr.InternalError(nom.ErrNilAccountBlock)
	}
	if block.BlockType == nom.BlockTypeContractSend {
		return vmerr.ErrABTypeInvalidExternal
	}

	ac, err := getAccountBlockContext(ctx, block)
	if err != nil {
		return err
	}
	defer ac.release()

	v := accountBlockVerifier{
		ctx:       ctx,
		ac:        ac,
		params:    ctx.Params(),
		strictPoW: strictPoW,
	}
	return v.all(block)
}

// VerifyAccountBlockInMomentum verifies an AccountBlock inside a momentum
// (strictPoW = false, enabling PR #346 legacy PoW rules pre-DynamicPlasmaSpork).
func VerifyAccountBlockInMomentum(ctx *Context, block *nom.AccountBlock) error {
	return VerifyAccountBlock(ctx, block, false)
}

// VerifyAccountBlockTransaction verifies an executed AccountBlockTransaction
// following the exact spec/05 §3.2 check order:
//  1. Reject external BlockTypeContractSend (ErrABTypeInvalidExternal).
//  2. getContext(tx.Block).
//  3. hash().
//  4. signature() (non-panicking len(PublicKey)==32 && crypto.VerifyEd25519).
//  5. producer().
//  6. plasmaFields() (when contractReceiveRules == true).
//  7. descendantBlocks() (wrapping any descendant failure in DescendantVerifyError).
func VerifyAccountBlockTransaction(
	ctx *Context,
	tx *chain.AccountBlockTransaction,
	contractReceiveRules bool,
	strictPoW bool,
) error {
	if tx == nil || tx.Block == nil {
		return vmerr.InternalError(chain.ErrNilAccountTransaction)
	}
	block := tx.Block
	if block.BlockType == nom.BlockTypeContractSend {
		return vmerr.ErrABTypeInvalidExternal
	}

	ac, err := getAccountBlockContext(ctx, block)
	if err != nil {
		return err
	}
	defer ac.release()

	v := accountBlockVerifier{
		ctx:                  ctx,
		ac:                   ac,
		params:               ctx.Params(),
		strictPoW:            strictPoW,
		contractReceiveRules: contractReceiveRules,
	}

	if err := v.hash(block); err != nil {
		return err
	}
	if err := v.signature(block); err != nil {
		return err
	}
	if err := v.producer(block); err != nil {
		return err
	}
	if err := v.plasmaFields(block); err != nil {
		return err
	}
	return v.descendantBlocks(block)
}

// VerifyAccountBlockTransactionInMomentum verifies an executed
// AccountBlockTransaction inside a momentum at momentumHeight, enabling
// contractReceiveRules iff momentumHeight >= 14,567,887 (spec/05 §1.3, §3.2).
func VerifyAccountBlockTransactionInMomentum(
	ctx *Context,
	tx *chain.AccountBlockTransaction,
	momentumHeight uint64,
) error {
	var params *common.ProtocolParams
	if ctx != nil {
		params = ctx.Params()
	}
	return VerifyAccountBlockTransaction(
		ctx,
		tx,
		vmerr.ContractReceiveRulesActiveWithParams(params, momentumHeight),
		false,
	)
}

type accountBlockVerifier struct {
	ctx                  *Context
	ac                   *accountBlockContext
	params               *common.ProtocolParams
	strictPoW            bool
	contractReceiveRules bool

	incMaskResolved bool
	incMask         uint64
}

func (v *accountBlockVerifier) effectiveParams() *common.ProtocolParams {
	if v != nil && v.params != nil {
		return v.params
	}
	if v != nil && v.ctx != nil {
		return v.ctx.Params()
	}
	return defaultAlphanetParams
}

func (v *accountBlockVerifier) effectiveInclusionHeight() uint64 {
	if v.ctx != nil && v.ctx.inclusionHeight > 0 {
		return v.ctx.inclusionHeight
	}
	if v.ac != nil && v.ac.frontierHH.Height > 0 {
		return v.ac.frontierHH.Height + 1
	}
	return 0
}

func (v *accountBlockVerifier) getIncSporkMask() (uint64, error) {
	if v.incMaskResolved {
		return v.incMask, nil
	}
	incH := v.effectiveInclusionHeight()
	if incH <= 1 || v.ac == nil || v.ac.frontierStore == nil {
		v.incMaskResolved = true
		v.incMask = 0
		return 0, nil
	}
	mask, err := sporkMaskAtHeight(v.ac.frontierStore, incH, v.effectiveParams())
	if err != nil {
		return 0, err
	}
	v.incMaskResolved = true
	v.incMask = mask
	return mask, nil
}

// all executes the exact 12-step spec/05 §3.1 #3 verification sequence.
func (v *accountBlockVerifier) all(block *nom.AccountBlock) error {
	if err := v.version(block); err != nil {
		return err
	}
	if err := v.chainIdentifier(block); err != nil {
		return err
	}
	if err := v.blockType(block); err != nil {
		return err
	}
	if err := v.amounts(block); err != nil {
		return err
	}
	if err := v.pow(block); err != nil {
		return err
	}
	if err := v.previous(block); err != nil {
		return err
	}
	if err := v.momentumAcknowledged(block); err != nil {
		return err
	}
	if err := v.powSporkRules(block); err != nil {
		return err
	}
	if err := v.acknowledgementRecency(block); err != nil {
		return err
	}
	sendBlock, err := v.fromHash(block)
	if err != nil {
		return err
	}
	if err := v.sequencer(block, sendBlock); err != nil {
		return err
	}
	return v.receiveData(block)
}

// Step 1: version.
func (v *accountBlockVerifier) version(block *nom.AccountBlock) error {
	if block.Version == 0 {
		return vmerr.ErrABVersionMissing
	}
	incMask, err := v.getIncSporkMask()
	if err != nil {
		return vmerr.InternalError(err)
	}
	params := v.effectiveParams()
	v1 := params.Config().AccountBlockVersion
	v2 := params.Config().AccountBlockVersionV2
	if v2 == 0 {
		v2 = 2
	}
	isPQAtInc := (incMask & uint64(pow.SporkBitPQAccounts)) != 0
	isSunsetAtInc := (incMask & uint64(pow.SporkBitLegacyCryptoSunset)) != 0

	if !isPQAtInc {
		if block.Version != v1 {
			return vmerr.ErrABVersionInvalid
		}
		if len(block.ProofWitness) != 0 || len(block.EquiXSolution) != 0 {
			return vmerr.ErrABWitnessBoundsInvalid
		}
		return nil
	}

	if block.Version != v1 && block.Version != v2 {
		return vmerr.ErrABVersionInvalid
	}
	if block.Version == v1 {
		if isSunsetAtInc {
			return vmerr.ErrABLegacyCryptoDisabled
		}
		if len(block.ProofWitness) != 0 || len(block.EquiXSolution) != 0 {
			return vmerr.ErrABWitnessBoundsInvalid
		}
		if types.IsEmbeddedAddress(block.Address) || block.Address[0] == types.PQUserAddrByte {
			return vmerr.ErrABVersionInvalid
		}
		if v.ac != nil && v.ac.frontierStore != nil {
			rec, hasRec, rErr := v.ac.frontierStore.EffectiveAuthRecordAt(block.Address, v.effectiveInclusionHeight())
			if rErr != nil {
				return vmerr.InternalError(rErr)
			}
			if hasRec && rec.HasActiveKey() {
				return vmerr.ErrABVersionInvalid
			}
		}
		if v.ac != nil && v.ac.accountStore != nil {
			if _, hasCached, cErr := v.ac.accountStore.GetCachedPublicKey(); cErr != nil {
				return vmerr.InternalError(cErr)
			} else if hasCached {
				return vmerr.ErrABVersionInvalid
			}
		}
		return nil
	}
	return v.validateV2WitnessBounds(block)
}

func (v *accountBlockVerifier) validateV2WitnessBounds(block *nom.AccountBlock) error {
	if types.IsEmbeddedAddress(block.Address) {
		if len(block.ProofWitness) != 0 || len(block.EquiXSolution) != 0 {
			return vmerr.ErrABWitnessBoundsInvalid
		}
		return nil
	}
	if block.Difficulty > 0 {
		if len(block.EquiXSolution) != crypto.EquiXSolutionSize {
			return vmerr.ErrABWitnessBoundsInvalid
		}
	} else if len(block.EquiXSolution) != 0 {
		return vmerr.ErrABWitnessBoundsInvalid
	}
	if len(block.ProofWitness) > 0 {
		if len(block.ProofWitness) > crypto.MaxSingleProofWitnessBytes {
			return vmerr.ErrABWitnessBoundsInvalid
		}
		if block.BlockType != nom.BlockTypeUserSend ||
			block.ProofWitness[0] != crypto.AlgProofWHIRSha3V1 {
			return vmerr.ErrABProofWitnessInvalid
		}
		switch block.ToAddress {
		case types.AuthRegistryContract:
			if len(block.Data) < 4 {
				return vmerr.ErrABProofWitnessInvalid
			}
			var sel [4]byte
			copy(sel[:], block.Data[:4])
			if sel != selAuthRescueWithPoKoS {
				return vmerr.ErrABProofWitnessInvalid
			}
		case types.SettlementContract:
		default:
			return vmerr.ErrABProofWitnessInvalid
		}
	}
	return nil
}

// Step 2: chainIdentifier (preserves historical swap: emits ErrMChainIdentifier*).
func (v *accountBlockVerifier) chainIdentifier(block *nom.AccountBlock) error {
	if block.ChainIdentifier == 0 {
		return vmerr.ErrMChainIdentifierMissing
	}
	expected := v.ac.expectedChainID(v.params)
	if block.ChainIdentifier != expected {
		return fmt.Errorf("%w - expected %d but received %d", vmerr.ErrMChainIdentifierMismatch, expected, block.ChainIdentifier)
	}
	return nil
}

// Step 3: blockType.
func (v *accountBlockVerifier) blockType(block *nom.AccountBlock) error {
	switch block.BlockType {
	case 0:
		return vmerr.ErrABTypeMissing
	case nom.BlockTypeGenesisReceive:
		return vmerr.ErrABTypeMustNotBeGenesis
	case nom.BlockTypeUserSend, nom.BlockTypeUserReceive, nom.BlockTypeContractSend, nom.BlockTypeContractReceive:
	default:
		return vmerr.ErrABTypeUnsupported
	}

	if types.IsEmbeddedAddress(block.Address) {
		if block.BlockType != nom.BlockTypeContractSend && block.BlockType != nom.BlockTypeContractReceive {
			return vmerr.ErrABTypeMustBeContract
		}
		return nil
	}
	if block.BlockType != nom.BlockTypeUserSend && block.BlockType != nom.BlockTypeUserReceive {
		return vmerr.ErrABTypeMustBeUser
	}
	incMask, err := v.getIncSporkMask()
	if err != nil {
		return vmerr.InternalError(err)
	}
	if !types.IsAllowedUserSenderForSporkMask(block.Address, incMask) {
		return vmerr.ErrABUnsupportedAddressClass
	}
	return nil
}

// Step 4: amounts.
func (v *accountBlockVerifier) amounts(block *nom.AccountBlock) error {
	if block.IsSendBlock() {
		// Uint256 is unsigned; reject Amount >= 2^255 (MSB bit 255 set).
		if block.Amount[3]&(uint64(1)<<63) != 0 {
			return vmerr.ErrABAmountTooBig
		}
		if !block.Amount.IsZero() && block.TokenStandard == types.ZeroTokenStandard {
			return vmerr.ErrABZtsMissing
		}
		if block.FromBlockHash != types.ZeroHash {
			return vmerr.ErrABFromBlockHashMustBeZero
		}
		return nil
	}

	// Receive block (UserReceive / ContractReceive).
	if !block.Amount.IsZero() {
		return vmerr.ErrABAmountMustBeZero
	}
	if block.TokenStandard != types.ZeroTokenStandard {
		return vmerr.ErrABZtsMustBeZero
	}
	if block.ToAddress != types.ZeroAddress {
		return vmerr.ErrABToAddressMustBeZero
	}
	if block.FromBlockHash == types.ZeroHash {
		return vmerr.ErrABFromBlockHashMissing
	}
	return nil
}

// Step 5: pow.
func (v *accountBlockVerifier) pow(block *nom.AccountBlock) error {
	params := v.effectiveParams()
	if block.Version >= 2 {
		if types.IsEmbeddedAddress(block.Address) {
			if block.Difficulty != 0 {
				return vmerr.ErrABPoWInvalid
			}
			return nil
		}
		if block.Difficulty == 0 {
			if len(block.EquiXSolution) != 0 {
				return vmerr.ErrABWitnessBoundsInvalid
			}
			return nil
		}
		if block.Difficulty > params.Config().PostDPMaxDifficultyForAccountBlock {
			return vmerr.ErrABPoWInvalid
		}
		if len(block.EquiXSolution) != crypto.EquiXSolutionSize {
			return vmerr.ErrABWitnessBoundsInvalid
		}
		if pv := v.ctx.preverifiedBlock(block); pv.matchesPoW(block) {
			if !pv.PoWOK {
				return vmerr.ErrABPoWInvalid
			}
			return nil
		}
		if !pow.CheckEquiXPoW(block) {
			return vmerr.ErrABPoWInvalid
		}
		return nil
	}

	if block.Difficulty == 0 {
		return nil
	}
	if types.IsEmbeddedAddress(block.Address) {
		return vmerr.ErrABPoWInvalid
	}
	if v.strictPoW && block.Difficulty > params.Config().PostDPMaxDifficultyForAccountBlock {
		return vmerr.ErrABPoWInvalid
	}
	if block.Difficulty < (uint64(1) << 63) {
		if pv := v.ctx.preverifiedBlock(block); pv.matchesPoW(block) {
			if !pv.PoWOK {
				return vmerr.ErrABPoWInvalid
			}
			return nil
		}
		if !pow.CheckPoWNonce(block) {
			return vmerr.ErrABPoWInvalid
		}
	}
	return nil
}

// verifyDescendantContiguity enforces gap-free linkage
// accountStore.Identifier() -> d_0 -> ... -> d_{k-1} -> block
// for any ContractReceive carrying DescendantBlocks (spec/05 §4 #6).
func (v *accountBlockVerifier) verifyDescendantContiguity(block *nom.AccountBlock) error {
	if block.BlockType != nom.BlockTypeContractReceive || len(block.DescendantBlocks) == 0 {
		return nil
	}
	expectedPrev, err := v.ac.accountStore.Identifier()
	if err != nil {
		return vmerr.InternalError(err)
	}
	for _, desc := range block.DescendantBlocks {
		if desc == nil || desc.Height == 0 {
			return vmerr.DescendantVerifyError(vmerr.ErrABMHeightMissing)
		}
		if desc.Address != block.Address {
			return vmerr.DescendantVerifyError(vmerr.ErrABPreviousMissing)
		}
		if desc.Previous() != expectedPrev {
			return vmerr.DescendantVerifyError(vmerr.ErrABPreviousMissing)
		}
		expectedPrev = desc.Identifier()
	}
	if block.Previous() != expectedPrev {
		return vmerr.ErrABPreviousMissing
	}
	return nil
}

// Step 6: previous.
func (v *accountBlockVerifier) previous(block *nom.AccountBlock) error {
	if block.Height == 0 {
		return vmerr.ErrABMHeightMissing
	}
	if block.Height == 1 && block.PreviousHash != types.ZeroHash {
		return vmerr.ErrABPrevHashMustBeZero
	}
	if block.Height != 1 && block.PreviousHash == types.ZeroHash {
		return vmerr.ErrABPrevHashMissing
	}
	if !types.IsEmbeddedAddress(block.Address) {
		link := block
		if len(block.DescendantBlocks) > 0 {
			if block.DescendantBlocks[0] == nil || block.DescendantBlocks[0].Height == 0 {
				return vmerr.ErrABPreviousMissing
			}
			link = block.DescendantBlocks[0]
		}
		if link.Height > 1 {
			prevBlock, err := v.ac.accountStore.Frontier()
			if err != nil {
				return vmerr.InternalError(err)
			}
			if prevBlock == nil || prevBlock.Identifier() != link.Previous() {
				return vmerr.ErrABPreviousMissing
			}
		}
	}
	return v.verifyDescendantContiguity(block)
}

// Step 7: momentumAcknowledged.
func (v *accountBlockVerifier) momentumAcknowledged(block *nom.AccountBlock) error {
	canonical, err := v.ac.frontierStore.IsCanonical(block.MomentumAcknowledged)
	if err != nil {
		return vmerr.InternalError(err)
	}
	if !canonical {
		return vmerr.ErrABMAMissing
	}

	if block.BlockType == nom.BlockTypeContractReceive {
		for _, desc := range block.DescendantBlocks {
			if desc == nil || desc.MomentumAcknowledged != block.MomentumAcknowledged {
				return vmerr.ErrABMAMustBeTheSame
			}
		}

		confHeight, ok, err := v.ac.frontierStore.GetBlockConfirmationHeight(block.FromBlockHash)
		if err != nil {
			return vmerr.InternalError(err)
		}
		if !ok {
			return vmerr.ErrABMAInvalidForAutoGenerated
		}
		if confHeight != block.MomentumAcknowledged.Height {
			recovered, err := v.matchesEmbeddedRefundRecovery(block, confHeight)
			if err != nil {
				return vmerr.InternalError(err)
			}
			if !recovered {
				return vmerr.ErrABMAInvalidForAutoGenerated
			}
		}
		return nil
	}

	if !types.IsEmbeddedAddress(block.Address) {
		link := block
		if len(block.DescendantBlocks) > 0 && block.DescendantBlocks[0] != nil {
			link = block.DescendantBlocks[0]
		}
		if link.Height > 1 {
			prevBlock, err := v.ac.accountStore.Frontier()
			if err != nil {
				return vmerr.InternalError(err)
			}
			if prevBlock == nil {
				return vmerr.ErrABPreviousMissing
			}
			if prevBlock.MomentumAcknowledged.Height > block.MomentumAcknowledged.Height {
				return vmerr.ErrABMAGap
			}
		}
	}
	return nil
}

// matchesEmbeddedRefundRecovery checks whether block is a TokenContract
// ContractReceive recovering a pre-EmbeddedRefundSpork embedded Token.Burn()
// (0x3395ab94) call at exact EmbeddedRefundRecoveryHeight (spec/05 §3.1 #7).
func (v *accountBlockVerifier) matchesEmbeddedRefundRecovery(
	block *nom.AccountBlock,
	sendConfHeight uint64,
) (bool, error) {
	if block.Address != types.TokenContract {
		return false, nil
	}
	sendBlock, err := v.ac.frontierStore.GetAccountBlockByHash(block.FromBlockHash)
	if err != nil || sendBlock == nil {
		return false, err
	}
	if !types.IsEmbeddedAddress(sendBlock.Address) || sendBlock.ToAddress != types.TokenContract {
		return false, nil
	}
	if len(sendBlock.Data) < len(vmerr.TokenBurnSelector) {
		return false, nil
	}
	var sel [4]byte
	copy(sel[:], sendBlock.Data[:4])
	if sel != vmerr.TokenBurnSelector {
		return false, nil
	}
	activeAtSend, err := isSporkActiveAtHeight(v.ac.frontierStore, sendConfHeight, types.Hash(v.params.Config().EmbeddedRefundSporkID))
	if err != nil {
		return false, err
	}
	if activeAtSend {
		return false, nil
	}
	recHeight, found, err := EmbeddedRefundRecoveryHeightWithParams(v.ac.frontierStore, sendConfHeight, v.params)
	if err != nil {
		return false, err
	}
	return found && block.MomentumAcknowledged.Height == recHeight, nil
}

// Step 8: powSporkRules (PR #346).
func (v *accountBlockVerifier) powSporkRules(block *nom.AccountBlock) error {
	if block.Difficulty <= v.params.Config().PostDPMaxDifficultyForAccountBlock {
		return nil
	}
	if v.strictPoW {
		return vmerr.ErrABPoWInvalid
	}
	dpAtMA, err := isSporkActiveAtHeight(v.ac.frontierStore, block.MomentumAcknowledged.Height, types.Hash(v.params.Config().DynamicPlasmaSporkID))
	if err != nil {
		return vmerr.InternalError(err)
	}
	if dpAtMA {
		return vmerr.ErrABPoWInvalid
	}
	if block.Difficulty >= (uint64(1) << 63) {
		if !pow.CheckPoWNonceLegacy(block) {
			return vmerr.ErrABPoWInvalid
		}
	}
	return nil
}

// Step 9: acknowledgementRecency (Issue #227).
func (v *accountBlockVerifier) acknowledgementRecency(block *nom.AccountBlock) error {
	if types.IsEmbeddedAddress(block.Address) {
		return nil
	}
	req, err := chain.NewAcknowledgementRequirement(v.ac.frontierStore)
	if err != nil {
		return vmerr.InternalError(err)
	}
	if err := req.Check(block); err != nil {
		if errors.Is(err, chain.ErrABMAMissing) {
			return vmerr.ErrABMAMissing
		}
		if errors.Is(err, chain.ErrABMAStale) {
			return vmerr.ErrABMAStale
		}
		return vmerr.InternalError(err)
	}
	return nil
}

// Step 10: fromHash. Returns the resolved sendBlock for receive blocks.
func (v *accountBlockVerifier) fromHash(block *nom.AccountBlock) (*nom.AccountBlock, error) {
	if block.BlockType != nom.BlockTypeUserReceive && block.BlockType != nom.BlockTypeContractReceive {
		return nil, nil
	}

	sendBlock, err := v.ac.frontierStore.GetAccountBlockByHash(block.FromBlockHash)
	if err != nil {
		return nil, vmerr.InternalError(err)
	}
	if sendBlock == nil {
		return nil, vmerr.ErrABFromBlockMissing
	}

	confHeight, ok, err := v.ac.frontierStore.GetBlockConfirmationHeight(block.FromBlockHash)
	if err != nil {
		return nil, vmerr.InternalError(err)
	}
	if !ok || confHeight > block.MomentumAcknowledged.Height {
		return nil, vmerr.ErrABFromBlockMissing
	}

	if block.Address != sendBlock.ToAddress {
		expectedChainID := v.ac.expectedChainID(v.params)
		allowMismatch := expectedChainID == 1 && vmerr.AllowReceiverMismatchWithParams(v.params, v.ac.frontierHH.Height)
		if !allowMismatch {
			return nil, vmerr.ErrABFromBlockReceiverMismatch
		}
	}

	received, err := v.ac.accountStore.IsReceived(block.FromBlockHash)
	if err != nil {
		return nil, vmerr.InternalError(err)
	}
	if received {
		return nil, vmerr.ErrABFromBlockAlreadyReceived
	}

	return sendBlock, nil
}

// Step 11: sequencer (ContractReceive FIFO ordering).
func (v *accountBlockVerifier) sequencer(block, sendBlock *nom.AccountBlock) error {
	if block.BlockType != nom.BlockTypeContractReceive {
		return nil
	}
	cursor, err := v.ac.accountStore.SequencerCursor()
	if err != nil {
		return vmerr.InternalError(err)
	}
	frontHdr, err := v.ac.frontierStore.GetAccountMailbox(block.Address).SequencerFront(cursor)
	if err != nil {
		return vmerr.InternalError(err)
	}
	if frontHdr == nil {
		return vmerr.ErrABSequencerNothing
	}
	frontConfHeight, ok, err := v.ac.frontierStore.GetBlockConfirmationHeight(frontHdr.Hash)
	if err != nil {
		return vmerr.InternalError(err)
	}
	if !ok || frontConfHeight > block.MomentumAcknowledged.Height {
		return vmerr.ErrABSequencerNothing
	}
	if sendBlock == nil || *frontHdr != sendBlock.Header() {
		return vmerr.ErrABSequencerNotNext
	}
	return nil
}

// Step 12: receiveData (post-DynamicPlasmaSpork empty Data on UserReceive).
func (v *accountBlockVerifier) receiveData(block *nom.AccountBlock) error {
	if block.BlockType != nom.BlockTypeUserReceive || len(block.Data) == 0 {
		return nil
	}
	dpAtMA, err := isSporkActiveAtHeight(v.ac.frontierStore, block.MomentumAcknowledged.Height, types.Hash(v.params.Config().DynamicPlasmaSporkID))
	if err != nil {
		return vmerr.InternalError(err)
	}
	if dpAtMA {
		return vmerr.ErrABDataMustBeEmpty
	}
	return nil
}

// §3.2 Step 3: hash.
func (v *accountBlockVerifier) hash(block *nom.AccountBlock) error {
	if block.Hash == types.ZeroHash {
		return vmerr.ErrABHashMissing
	}
	if pv := v.ctx.preverifiedBlock(block); pv.matchesHash(block) {
		if !pv.HashOK {
			return vmerr.ErrABHashInvalid
		}
		return nil
	}
	if block.ComputeHash() != block.Hash {
		return vmerr.ErrABHashInvalid
	}
	return nil
}

type resolvedUserAuth struct {
	fromAuthRegistry bool
	pubWire          []byte
}

func (v *accountBlockVerifier) resolveV2UserAuth(block *nom.AccountBlock) (resolvedUserAuth, error) {
	incH := v.effectiveInclusionHeight()
	if v.ac != nil && v.ac.frontierStore != nil {
		rec, hasRec, err := v.ac.frontierStore.EffectiveAuthRecordAt(block.Address, incH)
		if err != nil {
			return resolvedUserAuth{}, vmerr.InternalError(err)
		}
		if hasRec && rec.HasActiveKey() {
			if len(block.PublicKey) != 0 {
				return resolvedUserAuth{}, vmerr.ErrABPublicKeyMustBeCached
			}
			return resolvedUserAuth{
				fromAuthRegistry: true,
				pubWire:          rec.ActivePubKeyWire(),
			}, nil
		}
	}

	if v.ac != nil && v.ac.accountStore != nil {
		cachedWire, hasCached, err := v.ac.accountStore.GetCachedPublicKey()
		if err != nil {
			return resolvedUserAuth{}, vmerr.InternalError(err)
		}
		if hasCached {
			if len(block.PublicKey) != 0 {
				return resolvedUserAuth{}, vmerr.ErrABPublicKeyMustBeCached
			}
			return resolvedUserAuth{
				fromAuthRegistry: false,
				pubWire:          cachedWire,
			}, nil
		}
	}

	if len(block.PublicKey) == 0 {
		return resolvedUserAuth{}, vmerr.ErrABPublicKeyMissing
	}
	return resolvedUserAuth{
		fromAuthRegistry: false,
		pubWire:          block.PublicKey,
	}, nil
}

// §3.2 Step 4: signature (non-panicking Ed25519 & Phase 1A PQ BoundSigningDigest verification).
func (v *accountBlockVerifier) signature(block *nom.AccountBlock) error {
	if types.IsEmbeddedAddress(block.Address) {
		if len(block.PublicKey) != 0 {
			return vmerr.ErrABPublicKeyMustBeZero
		}
		if len(block.Signature) != 0 {
			return vmerr.ErrABSignatureMustBeZero
		}
		if block.Version >= 2 {
			return v.validateV2WitnessBounds(block)
		}
		if len(block.ProofWitness) != 0 || len(block.EquiXSolution) != 0 {
			return vmerr.ErrABWitnessBoundsInvalid
		}
		return nil
	}

	incMask, err := v.getIncSporkMask()
	if err != nil {
		return vmerr.InternalError(err)
	}
	if !types.IsAllowedUserSenderForSporkMask(block.Address, incMask) {
		return vmerr.ErrABUnsupportedAddressClass
	}
	isPQAtInc := (incMask & uint64(pow.SporkBitPQAccounts)) != 0
	isSunsetAtInc := (incMask & uint64(pow.SporkBitLegacyCryptoSunset)) != 0

	if block.Version < 2 {
		if isSunsetAtInc {
			return vmerr.ErrABLegacyCryptoDisabled
		}
		if isPQAtInc {
			if block.Address[0] == types.PQUserAddrByte {
				return vmerr.ErrABVersionInvalid
			}
			if v.ac != nil && v.ac.frontierStore != nil {
				rec, hasRec, rErr := v.ac.frontierStore.EffectiveAuthRecordAt(block.Address, v.effectiveInclusionHeight())
				if rErr != nil {
					return vmerr.InternalError(rErr)
				}
				if hasRec && rec.HasActiveKey() {
					return vmerr.ErrABVersionInvalid
				}
			}
			if v.ac != nil && v.ac.accountStore != nil {
				if _, hasCached, cErr := v.ac.accountStore.GetCachedPublicKey(); cErr != nil {
					return vmerr.InternalError(cErr)
				} else if hasCached {
					return vmerr.ErrABVersionInvalid
				}
			}
		}
		if len(block.Signature) == 0 {
			return vmerr.ErrABSignatureMissing
		}
		if len(block.PublicKey) == 0 {
			return vmerr.ErrABPublicKeyMissing
		}
		if pv := v.ctx.preverifiedBlock(block); pv.matchesSig(block) {
			if !pv.SigOK {
				return vmerr.ErrABSignatureInvalid
			}
			return nil
		}
		if len(block.PublicKey) != 32 || !crypto.VerifyEd25519(block.PublicKey, block.Hash[:], block.Signature) {
			return vmerr.ErrABSignatureInvalid
		}
		return nil
	}

	if !isPQAtInc {
		return vmerr.ErrABVersionInvalid
	}
	if err := v.validateV2WitnessBounds(block); err != nil {
		return err
	}
	if len(block.Signature) == 0 {
		return vmerr.ErrABSignatureMissing
	}
	resolved, err := v.resolveV2UserAuth(block)
	if err != nil {
		return err
	}
	pubAlg, pErr := crypto.ValidatePublicKeyWire(resolved.pubWire)
	if pErr != nil {
		return vmerr.ErrABSignatureInvalid
	}
	sigAlg, sErr := crypto.ValidateSignatureWire(block.Signature)
	if sErr != nil || sigAlg != pubAlg {
		return vmerr.ErrABSignatureInvalid
	}

	if isSunsetAtInc {
		switch pubAlg {
		case crypto.AlgEd25519:
			return vmerr.ErrABLegacyCryptoDisabled
		case crypto.AlgHybridEdMLDSA44:
			if !isPostSunsetHybridUpgradeEscape(block) {
				return vmerr.ErrABLegacyCryptoDisabled
			}
		}
	}

	if pv := v.ctx.preverifiedBlock(block); pv.matchesAuthSig(block, resolved.pubWire, isSunsetAtInc) {
		if !pv.SigOK {
			return vmerr.ErrABSignatureInvalid
		}
		return nil
	}

	var parsedKey *crypto.ParsedPQPublicKey
	if v.ac != nil && v.ac.frontierStore != nil {
		if kc := v.ac.frontierStore.ActiveKeyCache(); kc != nil {
			parsedKey, pErr = kc.GetOrParse(block.Address, resolved.pubWire)
		}
	}
	if parsedKey == nil && pErr == nil {
		parsedKey, pErr = crypto.ParsePQPublicKey(resolved.pubWire)
	}
	if pErr != nil || parsedKey == nil {
		return vmerr.ErrABSignatureInvalid
	}
	if isSunsetAtInc && pubAlg == crypto.AlgHybridEdMLDSA44 {
		if !parsedKey.VerifyHybridMLDSAHalfBound(crypto.DomainAccountBlockV2, block.Hash[:], block.Signature) {
			return vmerr.ErrABSignatureInvalid
		}
		return nil
	}
	if !parsedKey.VerifyBound(crypto.DomainAccountBlockV2, block.Hash[:], block.Signature) {
		return vmerr.ErrABSignatureInvalid
	}
	return nil
}

// §3.2 Step 5: producer.
func (v *accountBlockVerifier) producer(block *nom.AccountBlock) error {
	if types.IsEmbeddedAddress(block.Address) {
		return nil
	}
	if block.Version < 2 {
		if types.PubKeyToAddress(block.PublicKey) != block.Address {
			return vmerr.ErrABPublicKeyWrongAddress
		}
		return nil
	}

	resolved, err := v.resolveV2UserAuth(block)
	if err != nil {
		return err
	}
	if resolved.fromAuthRegistry {
		return nil
	}
	switch block.Address[0] {
	case types.UserAddrByte:
		// R4-01: 0x00 Path B/C (without AuthRegistry PoP registration) permits ONLY 0x00 Ed25519.
		if len(resolved.pubWire) != crypto.WireEd25519PubSize ||
			resolved.pubWire[0] != crypto.AlgEd25519 ||
			types.PubKeyToAddress(resolved.pubWire[1:]) != block.Address {
			return vmerr.ErrABPublicKeyWrongAddress
		}
		return nil
	case types.PQUserAddrByte:
		derived, dErr := types.DerivePQAddressFromWire(resolved.pubWire)
		if dErr != nil || derived != block.Address {
			return vmerr.ErrABPublicKeyWrongAddress
		}
		return nil
	default:
		return vmerr.ErrABUnsupportedAddressClass
	}
}

// §3.2 Step 6: plasmaFields (enforced when contractReceiveRules == true).
func (v *accountBlockVerifier) plasmaFields(block *nom.AccountBlock) error {
	if v.contractReceiveRules && block.BlockType == nom.BlockTypeContractReceive {
		if block.BasePlasma != 0 || block.TotalPlasma != 0 {
			return vmerr.ErrABPlasmaMustBeZero
		}
	}
	return nil
}

// §3.2 Step 7: descendantBlocks.
func (v *accountBlockVerifier) descendantBlocks(block *nom.AccountBlock) error {
	if block.BlockType != nom.BlockTypeContractReceive {
		if len(block.DescendantBlocks) > 0 {
			return vmerr.ErrABDescendantMustBeZero
		}
		return nil
	}
	if err := v.verifyDescendantContiguity(block); err != nil {
		return err
	}

	for _, desc := range block.DescendantBlocks {
		if desc == nil {
			return vmerr.DescendantVerifyError(vmerr.ErrABMHeightMissing)
		}
		if desc.Address != block.Address {
			return vmerr.DescendantVerifyError(vmerr.ErrABPreviousMissing)
		}
		if desc.MomentumAcknowledged != block.MomentumAcknowledged {
			return vmerr.DescendantVerifyError(vmerr.ErrABMAMustBeTheSame)
		}
		if err := v.all(desc); err != nil {
			return vmerr.DescendantVerifyError(err)
		}
		if desc.BlockType != nom.BlockTypeContractSend {
			return vmerr.DescendantVerifyError(vmerr.ErrABTypeMustBeContract)
		}
		if v.contractReceiveRules {
			if err := v.hash(desc); err != nil {
				return vmerr.DescendantVerifyError(err)
			}
			if err := v.signature(desc); err != nil {
				return vmerr.DescendantVerifyError(err)
			}
			if err := v.producer(desc); err != nil {
				return vmerr.DescendantVerifyError(err)
			}
			if desc.ChangesHash != types.ZeroHash {
				return vmerr.DescendantVerifyError(errors.New("account-block changes-hash must be zero"))
			}
			if desc.BasePlasma != 0 || desc.TotalPlasma != 0 {
				return vmerr.DescendantVerifyError(vmerr.ErrABPlasmaMustBeZero)
			}
			if len(desc.DescendantBlocks) > 0 {
				return vmerr.DescendantVerifyError(vmerr.ErrABDescendantMustBeZero)
			}
		}
	}
	return nil
}
