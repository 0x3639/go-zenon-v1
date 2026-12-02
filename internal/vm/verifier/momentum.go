package verifier

import (
	"bytes"
	"errors"
	"fmt"
	"math"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// plasmaVariablesStorageKey is the 1-byte PlasmaContract storage key [0x03]
// storing ABI-encoded plasmaVariables(uint64,uint64,uint64,uint8,uint8) (spec/04 §1.2.2).
var plasmaVariablesStorageKey = []byte{0x03}

// PreverifiedMomentum caches Stage-2 stateless cryptographic verdicts bound to
// an exact *nom.Momentum pointer and immutable snapshots of its verified
// PublicKey and Signature bytes, plus optional pointer-bound PreverifiedBlock
// entries (spec/02 §4.2).
type PreverifiedMomentum struct {
	Momentum     *nom.Momentum
	MomentumHash types.Hash
	ValidMask    PreverifyFlags
	HashOK       bool
	SigOK        bool
	Blocks       map[*nom.AccountBlock]*PreverifiedBlock

	pubKeySnap []byte
	sigSnap    []byte
}

func (pm *PreverifiedMomentum) matchesHash(m *nom.Momentum) bool {
	return pm != nil && m != nil &&
		pm.Momentum == m &&
		pm.MomentumHash == m.Hash &&
		pm.ValidMask&PreverifyHash != 0
}

func (pm *PreverifiedMomentum) matchesSig(m *nom.Momentum) bool {
	return pm != nil && m != nil &&
		pm.Momentum == m &&
		pm.MomentumHash == m.Hash &&
		pm.ValidMask&PreverifySig != 0 &&
		bytes.Equal(pm.pubKeySnap, m.PublicKey) &&
		bytes.Equal(pm.sigSnap, m.Signature)
}

// PreverifyMomentum computes stateless hash and Ed25519 signature verdicts for
// m completely outside DB locks (spec/02 §4.2).
func PreverifyMomentum(m *nom.Momentum) *PreverifiedMomentum {
	if m == nil {
		return nil
	}
	pm := &PreverifiedMomentum{
		Momentum:     m,
		MomentumHash: m.Hash,
		pubKeySnap:   append([]byte(nil), m.PublicKey...),
		sigSnap:      append([]byte(nil), m.Signature...),
	}
	pm.HashOK = m.ComputeHash() == m.Hash
	pm.ValidMask |= PreverifyHash
	if len(m.Signature) > 0 && len(m.PublicKey) > 0 {
		pm.SigOK = len(m.PublicKey) == 32 && crypto.VerifyEd25519(m.PublicKey, m.Hash[:], m.Signature)
		pm.ValidMask |= PreverifySig
	}
	return pm
}

// VerifyMomentumStatic validates the stateless cryptographic invariants of m
// in exact spec/05 §3.3 order (including PR #350: non-32-byte Ed25519 public
// keys ALWAYS map to validation verdict ErrMSignatureInvalid, NEVER
// ErrVerifierInternal and NEVER panic).
func VerifyMomentumStatic(m *nom.Momentum) error {
	return VerifyMomentumStaticWithPreverified(m, nil)
}

// VerifyMomentumStaticWithPreverified validates MomentumStatic consulting an
// optional Stage-2 PreverifiedMomentum while preserving exact error precedence.
func VerifyMomentumStaticWithPreverified(m *nom.Momentum, pv *PreverifiedMomentum) error {
	if m == nil {
		return vmerr.ErrMMissing
	}
	if pv.matchesHash(m) {
		if !pv.HashOK {
			return vmerr.ErrMHashInvalid
		}
	} else if m.ComputeHash() != m.Hash {
		return vmerr.ErrMHashInvalid
	}
	if len(m.Signature) == 0 {
		return vmerr.ErrMSignatureMissing
	}
	if len(m.PublicKey) == 0 {
		return vmerr.ErrMPublicKeyMissing
	}
	if pv.matchesSig(m) {
		if !pv.SigOK {
			return vmerr.ErrMSignatureInvalid
		}
		return nil
	}
	if len(m.PublicKey) != 32 || !crypto.VerifyEd25519(m.PublicKey, m.Hash[:], m.Signature) {
		return vmerr.ErrMSignatureInvalid
	}
	return nil
}

// VerifyMomentum verifies a DetailedMomentum extending its parent momentum in
// exact spec/05 §3.3 order (steps 1..10):
//  1. getContext (ErrMNotGenesis, ErrMPrevHashMissing, ErrMPreviousMissing)
//  2. isDP = DynamicPlasmaSpork active at parent momentumStore
//  3. chainIdentifier (historical swap: ErrABChainIdentifierMissing / ErrABChainIdentifierMismatch)
//  4. version (ErrMVersionMissing, ErrMVersionInvalid)
//  5. timestamp (ErrMTimestampMissing, ErrMTimestampInTheFuture, ErrMTimestampNotIncreasing)
//  6. previous (ErrMPreviousMissing)
//  7. data (ErrMDataMustBeZero)
//  8. nextFusionPrice & nextWorkPrice (ErrMDataMustBeZero for v1, ErrMMinimumValueInvalid for v2+)
//  9. content (maxContent, 8_388_608 Protobuf cap, 1:1 headers, maxContractBlocks,
//     ValidPrice using recomputed CanonicalBasePlasma, total attributed user base
//     plasma <= MaxBasePlasmaInMomentum, NextFusionPrice/NextWorkPrice, and
//     per-address gap-free Previous() contiguity)
//  10. acknowledgementRecency (ErrMStaleAcknowledgement)
func VerifyMomentum(ctx *Context, detailed *nom.DetailedMomentum, nowUnix uint64) error {
	if detailed == nil || detailed.Momentum == nil {
		return vmerr.ErrMMissing
	}
	if ctx == nil {
		return vmerr.InternalError(chain.ErrNilStore)
	}

	m := detailed.Momentum
	params := ctx.Params()

	// Step 1: getContext.
	if m.Height == 1 {
		return vmerr.ErrMNotGenesis
	}
	if m.PreviousHash == types.ZeroHash {
		return vmerr.ErrMPrevHashMissing
	}

	momentumStore, release, err := ctx.MomentumStoreAt(m.Previous())
	if err != nil {
		if errors.Is(err, chain.ErrMomentumNotFound) {
			return vmerr.ErrMPreviousMissing
		}
		return vmerr.InternalError(err)
	}
	if momentumStore == nil {
		return vmerr.ErrMPreviousMissing
	}
	defer release()

	prevM, err := momentumStore.Frontier()
	if err != nil {
		return vmerr.InternalError(err)
	}
	if prevM == nil || prevM.Identifier() != m.Previous() {
		return vmerr.ErrMPreviousMissing
	}

	// Step 2: DynamicPlasmaSpork status at parent momentum.
	isDP, err := isSporkActiveAtHeight(momentumStore, prevM.Height, types.DynamicPlasmaSpork)
	if err != nil {
		return vmerr.InternalError(err)
	}

	// Step 3: chainIdentifier (preserves historical swap: emits ErrABChainIdentifier*).
	if m.ChainIdentifier == 0 {
		return vmerr.ErrABChainIdentifierMissing
	}
	expectedChainID := prevM.ChainIdentifier
	if expectedChainID == 0 {
		expectedChainID = params.ChainIdentifier()
	}
	if m.ChainIdentifier != expectedChainID {
		return fmt.Errorf("%w: got %d, want %d", vmerr.ErrABChainIdentifierMismatch, m.ChainIdentifier, expectedChainID)
	}

	// Step 4: version.
	if m.Version == 0 {
		return vmerr.ErrMVersionMissing
	}
	expectedVersion := params.Config().MomentumVersionV1
	if isDP {
		expectedVersion = params.Config().MomentumVersionV2
	}
	if m.Version != expectedVersion {
		return vmerr.ErrMVersionInvalid
	}

	// Step 5: timestamp.
	if m.TimestampUnix == 0 {
		return vmerr.ErrMTimestampMissing
	}
	maxFuture := uint64(params.Config().MaxFutureTimestampSec)
	if m.TimestampUnix > nowUnix && m.TimestampUnix-nowUnix > maxFuture {
		return vmerr.ErrMTimestampInTheFuture
	}
	if m.TimestampUnix <= prevM.TimestampUnix {
		return vmerr.ErrMTimestampNotIncreasing
	}

	// Step 6: previous.
	if prevM.Identifier() != m.Previous() {
		return vmerr.ErrMPreviousMissing
	}

	// Step 7: data.
	if len(m.Data) != 0 {
		return vmerr.ErrMDataMustBeZero
	}

	// Step 8: nextFusionPrice & nextWorkPrice.
	if m.Version == 1 {
		if m.NextFusionPrice != 0 || m.NextWorkPrice != 0 {
			return vmerr.ErrMDataMustBeZero
		}
	} else {
		if m.NextFusionPrice < pow.MinResourcePrice || m.NextWorkPrice < pow.MinResourcePrice {
			return vmerr.ErrMMinimumValueInvalid
		}
	}

	// Step 9: content.
	if err := verifyMomentumContent(momentumStore, prevM, detailed, isDP, params); err != nil {
		return err
	}

	// Step 10: acknowledgementRecency.
	req, err := chain.NewAcknowledgementRequirement(momentumStore)
	if err != nil {
		return vmerr.InternalError(err)
	}
	if req.Active() {
		for _, blk := range detailed.AccountBlocks {
			if err := req.Check(blk); err != nil {
				if errors.Is(err, chain.ErrABMAStale) {
					return vmerr.ErrMStaleAcknowledgement
				}
				if errors.Is(err, chain.ErrABMAMissing) {
					return vmerr.ErrABMAMissing
				}
				return vmerr.InternalError(err)
			}
		}
	}

	return nil
}

func loadPlasmaVariables(ms *chain.MomentumStore) (pow.PlasmaVariables, error) {
	raw, ok, err := ms.GetAccountStore(types.PlasmaContract).GetStorage(plasmaVariablesStorageKey)
	if err != nil {
		return pow.PlasmaVariables{}, err
	}
	if !ok {
		return pow.DefaultPlasmaVariables(), nil
	}
	return pow.DecodeABI(raw)
}

func mapPowBasePlasmaErr(err error) error {
	switch {
	case errors.Is(err, pow.ErrABDataTooBig):
		return vmerr.ErrABDataTooBig
	case errors.Is(err, pow.ErrABTypeUnsupported):
		return vmerr.ErrABTypeUnsupported
	case errors.Is(err, pow.ErrContractDoesntExist):
		return vmerr.ErrContractDoesntExist
	case errors.Is(err, pow.ErrContractMethodNotFound):
		return vmerr.ErrContractMethodNotFound
	default:
		return vmerr.InternalError(err)
	}
}

func verifyMomentumContent(
	momentumStore *chain.MomentumStore,
	prevM *nom.Momentum,
	detailed *nom.DetailedMomentum,
	isDP bool,
	params *common.ProtocolParams,
) error {
	m := detailed.Momentum

	var vars pow.PlasmaVariables
	maxContent := uint64(params.Config().MaxMomentumContentPreDP)
	if isDP {
		var err error
		vars, err = loadPlasmaVariables(momentumStore)
		if err != nil {
			return vmerr.InternalError(err)
		}
		maxContent = vars.MaxBasePlasmaInMomentum / pow.AccountBlockBasePlasma
	}

	if uint64(len(m.Content)) > maxContent {
		return vmerr.ErrMContentTooBig
	}

	// Verify exact 1:1 bijection between Momentum.Content headers and
	// DetailedMomentum.AccountBlocks (rejecting nils, mismatches, and duplicates).
	if len(m.Content) != len(detailed.AccountBlocks) {
		return fmt.Errorf("%w: content headers (%d) != account blocks (%d)", vmerr.ErrMHashInvalid, len(m.Content), len(detailed.AccountBlocks))
	}
	if len(m.Content) > 0 {
		headerSet := make(map[types.AccountHeader]struct{}, len(m.Content))
		for _, hdr := range m.Content {
			if _, dup := headerSet[hdr]; dup {
				return fmt.Errorf("%w: duplicate header in momentum content", vmerr.ErrMHashInvalid)
			}
			headerSet[hdr] = struct{}{}
		}
		for i, blk := range detailed.AccountBlocks {
			if blk == nil {
				return fmt.Errorf("%w: nil account block at index %d", vmerr.ErrMHashInvalid, i)
			}
			hdr := blk.Header()
			if _, ok := headerSet[hdr]; !ok {
				return fmt.Errorf("%w: account block %d header missing from momentum content", vmerr.ErrMHashInvalid, i)
			}
			delete(headerSet, hdr)
		}
	}

	if isDP {
		maxContentBytes := uint64(params.Config().MaxMomentumContentBytes)
		maxContractBlocks := vars.MaxBasePlasmaInMomentum / pow.EmbeddedSimplePlasma
		pF, pW := pow.ActivePrices(prevM.Version, prevM.NextFusionPrice, prevM.NextWorkPrice)

		var totalProtoBytes uint64
		var contractBlockCount uint64
		var totalBasePlasma uint64
		var usedFused uint64
		var usedWork uint64

		for _, blk := range detailed.AccountBlocks {
			raw, err := blk.SerializeProto()
			if err != nil {
				if errors.Is(err, nom.ErrMaxDescendantDepth) {
					return vmerr.ErrMContentTooBig
				}
				return vmerr.InternalError(err)
			}
			totalProtoBytes += uint64(len(raw))
			if totalProtoBytes > maxContentBytes {
				return vmerr.ErrMContentTooBig
			}

			if types.IsEmbeddedAddress(blk.Address) {
				contractBlockCount++
				if contractBlockCount > maxContractBlocks {
					return vmerr.ErrMContractBlocksTooMany
				}
				continue
			}

			// Never trust wire blk.BasePlasma: recompute canonical base plasma
			// at blk.MomentumAcknowledged (spec/05 §3.3 #9).
			canonicalMA, err := momentumStore.IsCanonical(blk.MomentumAcknowledged)
			if err != nil {
				return vmerr.InternalError(err)
			}
			if !canonicalMA {
				return vmerr.ErrABMAMissing
			}
			mask, err := sporkMaskAtHeight(momentumStore, blk.MomentumAcknowledged.Height)
			if err != nil {
				return vmerr.InternalError(err)
			}
			canonicalBase, err := pow.GetBasePlasmaForAccountBlock(blk, mask)
			if err != nil {
				return mapPowBasePlasmaErr(err)
			}

			if !pow.ValidPrice(blk.FusedPlasma, blk.Difficulty, canonicalBase, pF, pW, true) {
				return vmerr.ErrMBlockPriceTooSmall
			}

			bf, bw := pow.ComputeBasePlasma(false, blk.FusedPlasma, blk.Difficulty, canonicalBase, pF, pW, true)
			if totalBasePlasma > math.MaxUint64-canonicalBase || totalBasePlasma+canonicalBase > vars.MaxBasePlasmaInMomentum {
				return vmerr.ErrMContentTooBig
			}
			totalBasePlasma += canonicalBase
			usedFused += bf
			usedWork += bw
		}

		wantFusion := pow.NextResourcePrice(pF, usedFused, vars.FusedPlasmaTarget, vars)
		if m.NextFusionPrice != wantFusion {
			return vmerr.ErrMFusionPriceMismatch
		}
		wantWork := pow.NextResourcePrice(pW, usedWork, vars.PowPlasmaTarget, vars)
		if m.NextWorkPrice != wantWork {
			return vmerr.ErrMWorkPriceMismatch
		}
	}

	// Verify per-address gap-free Previous() contiguity starting from each
	// address's committed frontier in momentumStore.
	return verifyPerAddressContiguity(momentumStore, detailed.AccountBlocks)
}

func isBatchedContractSend(blk *nom.AccountBlock) bool {
	return blk != nil && blk.BlockType == nom.BlockTypeContractSend && types.IsEmbeddedAddress(blk.Address)
}

func verifyPerAddressContiguity(ms *chain.MomentumStore, blocks []*nom.AccountBlock) error {
	if len(blocks) == 0 {
		return nil
	}
	frontiers := make(map[types.Address]types.HashHeight, len(blocks))
	for _, blk := range blocks {
		if isBatchedContractSend(blk) {
			continue
		}
		expectedPrev, ok := frontiers[blk.Address]
		if !ok {
			var err error
			expectedPrev, err = ms.GetAccountStore(blk.Address).Identifier()
			if err != nil {
				return vmerr.InternalError(err)
			}
		}

		if len(blk.DescendantBlocks) > 0 {
			if blk.BlockType != nom.BlockTypeContractReceive {
				return vmerr.ErrABDescendantMustBeZero
			}
			for _, desc := range blk.DescendantBlocks {
				if desc == nil || desc.Height == 0 {
					return vmerr.DescendantVerifyError(vmerr.ErrABMHeightMissing)
				}
				if desc.Address != blk.Address || desc.Previous() != expectedPrev {
					return vmerr.DescendantVerifyError(vmerr.ErrABPreviousMissing)
				}
				expectedPrev = desc.Identifier()
			}
		}

		if blk.Height == 0 {
			return vmerr.ErrABMHeightMissing
		}
		if blk.Previous() != expectedPrev {
			return vmerr.ErrABPreviousMissing
		}
		frontiers[blk.Address] = blk.Identifier()
	}
	return nil
}

// VerifyMomentumTransaction verifies a MomentumTransaction in exact spec/05 §3.3 order:
//  1. PatchHash(tx.Changes) == tx.Momentum.ChangesHash (ErrMChangesHashInvalid).
//  2. VerifyMomentumStatic(tx.Momentum) (using Stage-2 PreverifiedMomentum if attached).
//  3. sealVerifier.VerifySeal(parent, tx.Momentum) (ErrMProducerInvalid).
func VerifyMomentumTransaction(
	ctx *Context,
	tx *chain.MomentumTransaction,
	sealVerifier engine.SealVerifier,
) error {
	if tx == nil || tx.Detailed == nil || tx.Detailed.Momentum == nil {
		return vmerr.ErrMMissing
	}
	m := tx.Detailed.Momentum

	// Step 1: PatchHash(tx.Changes) == tx.Momentum.ChangesHash.
	var computedChangesHash types.Hash
	if tx.Changes != nil {
		computedChangesHash = tx.Changes.PatchHash()
	} else {
		computedChangesHash = storage.NewPatch().PatchHash()
	}
	if computedChangesHash != m.ChangesHash {
		return vmerr.ErrMChangesHashInvalid
	}

	// Step 2: MomentumStatic (with optional Stage-2 PreverifiedMomentum).
	var pm *PreverifiedMomentum
	if ctx != nil {
		pm = ctx.preverifiedMom
	}
	if err := VerifyMomentumStaticWithPreverified(m, pm); err != nil {
		return err
	}

	// Step 3: Consensus producer / seal verification against parent MomentumStore.
	if sealVerifier == nil {
		return vmerr.InternalError(engine.ErrConsensusEngineUnavailable)
	}
	if ctx == nil {
		return vmerr.InternalError(chain.ErrNilStore)
	}
	parent, release, err := ctx.MomentumStoreAt(m.Previous())
	if err != nil {
		if errors.Is(err, chain.ErrMomentumNotFound) {
			return vmerr.ErrMPreviousMissing
		}
		return vmerr.InternalError(err)
	}
	if parent == nil {
		return vmerr.ErrMPreviousMissing
	}
	defer release()

	if err := sealVerifier.VerifySeal(parent, m); err != nil {
		if errors.Is(err, engine.ErrMProducerInvalid) || errors.Is(err, vmerr.ErrMProducerInvalid) {
			return vmerr.ErrMProducerInvalid
		}
		return vmerr.InternalError(err)
	}
	return nil
}
