// Package auth_registry implements Embedded Contract #14 (AuthRegistryContract,
// z1qxemdeddedxauthxxxxxxxxxxxxxxxxx2a36sk) per ZNN-SPEC-PHASE1-v4 / ZNN-IMP-PQ-V1 §4.5.2.
package auth_registry

import (
	"bytes"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/crypto/zkverify"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// AuthRegistryContract proof-of-possession operation tags (addresses-and-key-derivation §3.2).
const (
	AuthPopOpRotateKey     uint8 = 0x01
	AuthPopOpRescuePoKoS   uint8 = 0x02
	AuthPopOpPrecommitKey  uint8 = 0x03
	AuthPopOpUpgradeHybrid uint8 = 0x04

	// AuthPopPreimageLen is the exact byte length of the zenon-auth-pop:v3 preimage:
	// 17 + 8 + 32 + 1 + 20 + 20 + 8 + 8 + 32 + 1 + 32 = 179 bytes.
	AuthPopPreimageLen = 179
)

// Canonical 4-byte ABI method selectors (matching internal/pow/plasma.go).
var (
	SelectorRotateKey                  = [4]byte{0xeb, 0x35, 0xf1, 0x42} // RotateKey(uint8,uint64,bytes,bytes)
	SelectorRescueWithPoKoS            = [4]byte{0x60, 0xc3, 0xb4, 0x70} // RescueWithPoKoS(address,uint8,bytes,bytes)
	SelectorPrecommitKey               = [4]byte{0x3a, 0x1c, 0x6d, 0xf1} // PrecommitKey(address,uint8,bytes,bytes)
	SelectorUpgradeHybridToPureMLDSA44 = [4]byte{0xe2, 0x04, 0x3a, 0x81} // UpgradeHybridToPureMLDSA44(uint64,bytes)
	SelectorRecordExposedEd25519Key    = [4]byte{0x2b, 0xd7, 0x72, 0x73} // RecordExposedEd25519Key(bytes)
)

const authRegistryABIJSON = `[
	{"type":"function","name":"RotateKey","inputs":[
		{"name":"algId","type":"uint8"},
		{"name":"expectedRotationNonce","type":"uint64"},
		{"name":"newPublicKey","type":"bytes"},
		{"name":"newKeyPopSignature","type":"bytes"}
	]},
	{"type":"function","name":"RescueWithPoKoS","inputs":[
		{"name":"targetAddress","type":"address"},
		{"name":"algId","type":"uint8"},
		{"name":"newPublicKey","type":"bytes"},
		{"name":"newKeyPopSignature","type":"bytes"}
	]},
	{"type":"function","name":"PrecommitKey","inputs":[
		{"name":"targetAddress","type":"address"},
		{"name":"algId","type":"uint8"},
		{"name":"newPublicKey","type":"bytes"},
		{"name":"newKeyPopSignature","type":"bytes"}
	]},
	{"type":"function","name":"UpgradeHybridToPureMLDSA44","inputs":[
		{"name":"expectedRotationNonce","type":"uint64"},
		{"name":"newKeyPopSignature","type":"bytes"}
	]},
	{"type":"function","name":"RecordExposedEd25519Key","inputs":[
		{"name":"edPub32","type":"bytes"}
	]},
	{"type":"variable","name":"authRecord","inputs":[
		{"name":"activeAlgId","type":"uint8"},
		{"name":"activePublicKey","type":"bytes"},
		{"name":"activePubKeyHash","type":"hash"},
		{"name":"pendingAlgId","type":"uint8"},
		{"name":"pendingPublicKey","type":"bytes"},
		{"name":"pendingEffectiveHeight","type":"uint64"},
		{"name":"rotationNonce","type":"uint64"}
	]}
]`

var authABIOnce = sync.OnceValue(func() abi.ABI {
	parsed, err := abi.ParseJSON([]byte(authRegistryABIJSON))
	if err != nil {
		panic(fmt.Sprintf("auth_registry: invalid static ABI JSON: %v", err))
	}
	return parsed
})

// ABI returns the parsed AuthRegistryContract ABI definition.
func ABI() abi.ABI {
	return authABIOnce()
}

// RotateKeyParam holds decoded arguments for AuthRegistry.RotateKey.
type RotateKeyParam struct {
	AlgId                 uint8
	ExpectedRotationNonce uint64
	NewPublicKey          []byte
	NewKeyPopSignature    []byte
}

// RescueWithPoKoSParam holds decoded arguments for AuthRegistry.RescueWithPoKoS.
type RescueWithPoKoSParam struct {
	TargetAddress      types.Address
	AlgId              uint8
	NewPublicKey       []byte
	NewKeyPopSignature []byte
}

// PrecommitKeyParam holds decoded arguments for AuthRegistry.PrecommitKey.
type PrecommitKeyParam struct {
	TargetAddress      types.Address
	AlgId              uint8
	NewPublicKey       []byte
	NewKeyPopSignature []byte
}

// UpgradeHybridParam holds decoded arguments for AuthRegistry.UpgradeHybridToPureMLDSA44.
type UpgradeHybridParam struct {
	ExpectedRotationNonce uint64
	NewKeyPopSignature    []byte
}

// RecordExposedEd25519KeyParam holds decoded arguments for AuthRegistry.RecordExposedEd25519Key.
type RecordExposedEd25519KeyParam struct {
	EdPub32 []byte
}

// -----------------------------------------------------------------------------
// 179-Byte Proof-of-Possession Preimage & Digest (addresses-and-key-derivation §3.2)
// -----------------------------------------------------------------------------

// AuthPopInput specifies all fields bound into the exact 179-byte zenon-auth-pop:v3 preimage.
type AuthPopInput struct {
	ChainIdentifier       uint64
	GenesisMomentumHash   types.Hash
	OpByte                uint8
	TargetAddress         types.Address
	SenderAddress         types.Address
	SenderHeight          uint64
	ExpectedRotationNonce uint64
	PrevActivePubKeyHash  types.Hash
	AlgId                 uint8
	NewPublicKeyRaw       []byte
}

// BuildAuthPopPreimage constructs the exact 179-byte GenesisHash- and generation-bound
// Proof-of-Possession preimage (M06):
//
//	Bytes   0..17  : "zenon-auth-pop:v3" (17 ASCII bytes)
//	Bytes  17..25  : be_u64(ChainIdentifier)
//	Bytes  25..57  : GenesisMomentumHash[32]
//	Byte   57      : opByte (0x01=Rotate, 0x02=PoKoS, 0x03=Precommit, 0x04=HybridStrip)
//	Bytes  58..78  : targetAddress[20]
//	Bytes  78..98  : senderBlock.Address[20]
//	Bytes  98..106 : be_u64(senderBlock.Height)
//	Bytes 106..114 : be_u64(expectedRotationNonce)
//	Bytes 114..146 : prevActivePubKeyHash[32]
//	Byte  146      : algId
//	Bytes 147..179 : SHA3_256(newPublicKeyRaw)[32]
func BuildAuthPopPreimage(in AuthPopInput) [AuthPopPreimageLen]byte {
	var out [AuthPopPreimageLen]byte
	copy(out[0:17], crypto.DomainAuthPopV3)
	binary.BigEndian.PutUint64(out[17:25], in.ChainIdentifier)
	copy(out[25:57], in.GenesisMomentumHash[:])
	out[57] = in.OpByte
	copy(out[58:78], in.TargetAddress[:])
	copy(out[78:98], in.SenderAddress[:])
	binary.BigEndian.PutUint64(out[98:106], in.SenderHeight)
	binary.BigEndian.PutUint64(out[106:114], in.ExpectedRotationNonce)
	copy(out[114:146], in.PrevActivePubKeyHash[:])
	out[146] = in.AlgId
	newKeyHash := sha3.Sum256(in.NewPublicKeyRaw)
	copy(out[147:179], newKeyHash[:])
	return out
}

// AuthPopDigest returns FIPS202_SHA3_256(BuildAuthPopPreimage(in)).
func AuthPopDigest(in AuthPopInput) [32]byte {
	pre := BuildAuthPopPreimage(in)
	return sha3.Sum256(pre[:])
}

// VerifyAuthPopSignature parses [in.AlgId] || in.NewPublicKeyRaw and verifies
// sigWire over BoundSigningDigest(DomainAuthPopV3, pubWire, AuthPopDigest(in)).
func VerifyAuthPopSignature(in AuthPopInput, sigWire []byte) error {
	if in.AlgId == crypto.AlgEd25519 || !crypto.IsSupportedUserAuthAlg(in.AlgId) {
		return vmerr.ErrInvalidArguments
	}
	wantPubWire, ok := crypto.ExpectedWirePubKeySize(in.AlgId)
	if !ok || len(in.NewPublicKeyRaw) != wantPubWire-1 {
		return vmerr.ErrInvalidArguments
	}
	wantSigWire, ok := crypto.ExpectedWireSigSize(in.AlgId)
	if !ok || len(sigWire) != wantSigWire || sigWire[0] != in.AlgId {
		return vmerr.ErrAuthInvalidPop
	}
	pubWire := make([]byte, wantPubWire)
	pubWire[0] = in.AlgId
	copy(pubWire[1:], in.NewPublicKeyRaw)

	parsedKey, err := crypto.ParsePQPublicKey(pubWire)
	if err != nil {
		return vmerr.ErrAuthInvalidPop
	}
	digest := AuthPopDigest(in)
	if !parsedKey.VerifyBound(crypto.DomainAuthPopV3, digest[:], sigWire) {
		return vmerr.ErrAuthInvalidPop
	}
	return nil
}

// -----------------------------------------------------------------------------
// Bounded Content-Addressed PoKoS Verification Cache & Pooled 256 KiB Arena
// -----------------------------------------------------------------------------

var pokosArenaPool = sync.Pool{
	New: func() any {
		return new([zkverify.VerifierArenaBytes]byte)
	},
}

type pokosCacheKey struct {
	vkeyCommit [32]byte
	piDigest   [32]byte
	proofHash  [32]byte
}

const maxVerifiedPoKoSCacheEntries = 256

var (
	verifiedPoKoSMu    sync.RWMutex
	verifiedPoKoSRing  [maxVerifiedPoKoSCacheEntries]pokosCacheKey
	verifiedPoKoSSet   = make(map[pokosCacheKey]struct{}, maxVerifiedPoKoSCacheEntries)
	verifiedPoKoSClock int
)

// PreverifyAndCachePoKoSProof verifies proofWire against R_PoKoS public inputs pi
// using a pooled zero-alloc 256 KiB arena and records valid tuples in a bounded
// 256-entry content-addressed ring cache so Stage-2 parallel preverification
// turns Stage-4 ReceiveBlock verification into an O(1) cache hit (F-08).
func PreverifyAndCachePoKoSProof(pi zkverify.PoKoSPublicInputs, proofWire []byte) bool {
	if len(proofWire) == 0 || len(proofWire) > crypto.MaxSingleProofWitnessBytes {
		return false
	}
	piDigest, err := zkverify.ComputePoKoSPublicInputsDigest(pi)
	if err != nil {
		return false
	}
	vkeyCommit := zkverify.VKeyCommitmentRPoKoSV1()
	ck := pokosCacheKey{
		vkeyCommit: vkeyCommit,
		piDigest:   piDigest,
		proofHash:  sha3.Sum256(proofWire),
	}

	verifiedPoKoSMu.RLock()
	_, hit := verifiedPoKoSSet[ck]
	verifiedPoKoSMu.RUnlock()
	if hit {
		return true
	}

	arena := pokosArenaPool.Get().(*[zkverify.VerifierArenaBytes]byte)
	ok := zkverify.VerifyWHIRStarkV1(arena, vkeyCommit, piDigest, proofWire)
	pokosArenaPool.Put(arena)
	if !ok {
		return false
	}

	verifiedPoKoSMu.Lock()
	if _, exists := verifiedPoKoSSet[ck]; !exists {
		if len(verifiedPoKoSSet) >= maxVerifiedPoKoSCacheEntries {
			evict := verifiedPoKoSRing[verifiedPoKoSClock]
			delete(verifiedPoKoSSet, evict)
		}
		verifiedPoKoSRing[verifiedPoKoSClock] = ck
		verifiedPoKoSSet[ck] = struct{}{}
		verifiedPoKoSClock = (verifiedPoKoSClock + 1) % maxVerifiedPoKoSCacheEntries
	}
	verifiedPoKoSMu.Unlock()
	return true
}

// -----------------------------------------------------------------------------
// O(1) Legacy Ed25519 Exposure Resolver & Step-0 Promotion / Seeding Helpers
// -----------------------------------------------------------------------------

// ResolveLegacyEd25519Exposure resolves whether legacy 0x00 targetAddress has ever
// exposed its 32-byte Ed25519 public key on chain in O(1) (ZNN-IMP-PQ-V1 §4.5.2, R4-02, F-04.2):
//
//  1. Checks AuthRegistry[0x03 || targetAddress] (via authCtx if non-nil, then ms)
//     and AccountStore(targetAddress)[0x0a]; if either is present (verifying
//     PubKeyToAddress(pk32) == targetAddress; conflicting keys fail closed),
//     returns (1, pk32, nil).
//  2. Else inspects hh = AccountStore(targetAddress).Identifier():
//     - hh.Height == 0: returns (0, [32]byte{0}, nil).
//     - hh.Height == 1: loads blk1 := acct.ByHeight(1). If nil -> ErrAuthUnknownExposure;
//     if BlockTypeGenesisReceive -> (0, [32]byte{0}, nil); else extracts 32B Ed25519 PK.
//     - hh.Height >= 2: loads blk1 := acct.ByHeight(1); if non-GenesisReceive extracts blk1.PublicKey,
//     else loads blk2 := acct.ByHeight(2) and extracts blk2.PublicKey (missing/pruned -> ErrAuthUnknownExposure).
func ResolveLegacyEd25519Exposure(
	ms *chain.MomentumStore,
	authCtx abi_common.VmContext,
	targetAddress types.Address,
) (hasExposedPK uint8, expectedPubKeyA [32]byte, err error) {
	if targetAddress[0] != types.UserAddrByte || targetAddress == types.ZeroAddress {
		return 0, [32]byte{}, vmerr.ErrInvalidArguments
	}
	if ms == nil {
		return 0, [32]byte{}, vmerr.ErrAuthUnknownExposure
	}

	var foundExt bool
	var extPK [32]byte
	if authCtx != nil {
		revKey := chain.AuthExternalRevealStorageKey(targetAddress)
		raw, sErr := authCtx.GetStorage(revKey[:])
		if sErr != nil && !errors.Is(sErr, storage.ErrNotFound) {
			return 0, [32]byte{}, sErr
		}
		if len(raw) > 0 {
			if len(raw) != crypto.Ed25519PubKeySize ||
				crypto.ValidateEd25519PublicKey(raw) != nil ||
				types.PubKeyToAddress(raw) != targetAddress {
				return 0, [32]byte{}, vmerr.ErrAuthUnknownExposure
			}
			copy(extPK[:], raw)
			foundExt = true
		}
	}
	if !foundExt {
		pk, ok, gErr := ms.GetExternalEd25519Reveal(targetAddress)
		if gErr != nil {
			return 0, [32]byte{}, vmerr.ErrAuthUnknownExposure
		}
		if ok {
			extPK = pk
			foundExt = true
		}
	}

	acct := ms.GetAccountStore(targetAddress)
	acctPK, foundAcct, aErr := acct.GetLegacyEd25519PK()
	if aErr != nil {
		return 0, [32]byte{}, vmerr.ErrAuthUnknownExposure
	}
	if foundAcct {
		if crypto.ValidateEd25519PublicKey(acctPK[:]) != nil || types.PubKeyToAddress(acctPK[:]) != targetAddress {
			return 0, [32]byte{}, vmerr.ErrAuthUnknownExposure
		}
		if foundExt && extPK != acctPK {
			return 0, [32]byte{}, vmerr.ErrAuthUnknownExposure
		}
		return 1, acctPK, nil
	}
	if foundExt {
		return 1, extPK, nil
	}

	hh, err := acct.Identifier()
	if err != nil {
		return 0, [32]byte{}, err
	}
	checkSeedCursorPassedTarget := func() error {
		var rawCursor []byte
		if authCtx != nil {
			raw, sErr := authCtx.GetStorage([]byte{chain.AuthRegistryPrefixSeedCursor})
			if sErr != nil && !errors.Is(sErr, storage.ErrNotFound) {
				return sErr
			}
			rawCursor = raw
		} else {
			raw, ok, gErr := ms.GetAccountStore(types.AuthRegistryContract).GetStorage([]byte{chain.AuthRegistryPrefixSeedCursor})
			if gErr != nil {
				return vmerr.ErrAuthUnknownExposure
			}
			if ok {
				rawCursor = raw
			}
		}
		if len(rawCursor) == 0 {
			return nil
		}
		cur, decErr := chain.DecodeAuthSeedCursor(rawCursor)
		if decErr != nil || targetAddress.Cmp(cur.LastSeededAddr) > 0 {
			return vmerr.ErrAuthUnknownExposure
		}
		return nil
	}
	if hh.Height == 0 {
		if cErr := checkSeedCursorPassedTarget(); cErr != nil {
			return 0, [32]byte{}, cErr
		}
		return 0, [32]byte{}, nil
	}

	extractBlockEdPK := func(blk *nom.AccountBlock) ([32]byte, error) {
		var out [32]byte
		if blk == nil {
			return out, vmerr.ErrAuthUnknownExposure
		}
		rawPK, ok := chain.ExtractMomentumProducerEd25519PK(blk.PublicKey)
		if !ok || len(rawPK) != crypto.Ed25519PubKeySize || types.PubKeyToAddress(rawPK) != targetAddress {
			return out, vmerr.ErrAuthUnknownExposure
		}
		copy(out[:], rawPK)
		return out, nil
	}

	blk1, err := acct.ByHeight(1)
	if err != nil {
		return 0, [32]byte{}, err
	}
	if blk1 == nil {
		return 0, [32]byte{}, vmerr.ErrAuthUnknownExposure
	}
	if hh.Height == 1 {
		if blk1.BlockType == nom.BlockTypeGenesisReceive {
			if cErr := checkSeedCursorPassedTarget(); cErr != nil {
				return 0, [32]byte{}, cErr
			}
			return 0, [32]byte{}, nil
		}
		pk, exErr := extractBlockEdPK(blk1)
		if exErr != nil {
			return 0, [32]byte{}, exErr
		}
		return 1, pk, nil
	}

	// hh.Height >= 2
	if blk1.BlockType != nom.BlockTypeGenesisReceive {
		pk, exErr := extractBlockEdPK(blk1)
		if exErr != nil {
			return 0, [32]byte{}, exErr
		}
		return 1, pk, nil
	}
	blk2, err := acct.ByHeight(2)
	if err != nil {
		return 0, [32]byte{}, err
	}
	pk, exErr := extractBlockEdPK(blk2)
	if exErr != nil {
		return 0, [32]byte{}, exErr
	}
	return 1, pk, nil
}

// PromoteDuePendingRotations scans AuthRegistryContract's [0x02] pending-rotation
// index in ascending (effectiveHeight, targetAddress) order and promotes every
// entry with effectiveHeight <= inclusionHeight into Active* on authAS, deleting
// the consumed [0x02] index entries (MomentumVM Step 0b, Landmine #8).
func PromoteDuePendingRotations(authAS *chain.AccountStore, inclusionHeight uint64) error {
	if authAS == nil || inclusionHeight == 0 {
		return nil
	}
	it, err := authAS.NewStorageIter([]byte{chain.AuthRegistryPrefixPendingIndex})
	if err != nil {
		return err
	}
	type dueEntry struct {
		indexKey [chain.AuthPendingIndexKeyLen]byte
		addr     types.Address
	}
	var due []dueEntry
	for ok := it.First(); ok; ok = it.Next() {
		k := it.Key()
		if len(k) != chain.AuthPendingIndexKeyLen || k[0] != chain.AuthRegistryPrefixPendingIndex {
			continue
		}
		effH := binary.BigEndian.Uint64(k[1:9])
		if effH > inclusionHeight {
			break
		}
		var item dueEntry
		copy(item.indexKey[:], k)
		copy(item.addr[:], k[9:29])
		due = append(due, item)
	}
	itErr := it.Error()
	closeErr := it.Close()
	if itErr != nil {
		return itErr
	}
	if closeErr != nil {
		return closeErr
	}

	for _, item := range due {
		recKey := chain.AuthRecordStorageKey(item.addr)
		raw, exists, gErr := authAS.GetStorage(recKey[:])
		if gErr != nil {
			return gErr
		}
		if exists && len(raw) > 0 {
			rec, dErr := chain.DecodeAuthRecord(raw)
			if dErr != nil {
				return dErr
			}
			promoted := rec.EffectiveAt(inclusionHeight)
			packed, eErr := chain.EncodeAuthRecord(promoted)
			if eErr != nil {
				return eErr
			}
			if sErr := authAS.SetStorage(recKey[:], packed); sErr != nil {
				return sErr
			}
		}
		if dErr := authAS.DeleteStorage(item.indexKey[:]); dErr != nil {
			return dErr
		}
	}
	return nil
}

// RecordExternalEd25519Reveal records [0x03] || PubKeyToAddress(rawPK32) -> rawPK32
// on authAS if rawPK32 is a valid 32-byte Ed25519 public key and not yet recorded.
func RecordExternalEd25519Reveal(authAS *chain.AccountStore, rawPK32 []byte) error {
	if authAS == nil || len(rawPK32) != crypto.Ed25519PubKeySize {
		return nil
	}
	if err := crypto.ValidateEd25519PublicKey(rawPK32); err != nil {
		return nil
	}
	addr := types.PubKeyToAddress(rawPK32)
	k := chain.AuthExternalRevealStorageKey(addr)
	existing, ok, err := authAS.GetStorage(k[:])
	if err != nil {
		return err
	}
	if ok && bytes.Equal(existing, rawPK32) {
		return nil
	}
	val := make([]byte, crypto.Ed25519PubKeySize)
	copy(val, rawPK32)
	return authAS.SetStorage(k[:], val)
}

// MaxStep0SeedRevealsPerMomentum bounds the number of historical Phase-0/1.0
// external Ed25519 reveals flushed into AuthRegistry[0x03] in any single
// Momentum's Step 0 (< 2 ms per momentum even if tens of thousands of PTLCs
// were created prior to H_spork10; H-2).
const MaxStep0SeedRevealsPerMomentum = 256

func writePrevalidatedExternalReveal(authAS *chain.AccountStore, entry chain.ExternalEd25519Reveal) error {
	k := chain.AuthExternalRevealStorageKey(entry.Address)
	existing, ok, err := authAS.GetStorage(k[:])
	if err != nil {
		return err
	}
	if ok && bytes.Equal(existing, entry.PubKey[:]) {
		return nil
	}
	val := make([]byte, crypto.Ed25519PubKeySize)
	copy(val, entry.PubKey[:])
	return authAS.SetStorage(k[:], val)
}

// SeedExternalEd25519Reveals deterministically flushes all entries into
// AuthRegistry[0x03] using their pre-validated (Address, PubKey) pairs.
func SeedExternalEd25519Reveals(authAS *chain.AccountStore, entries []chain.ExternalEd25519Reveal) error {
	if authAS == nil {
		return nil
	}
	for _, entry := range entries {
		if err := writePrevalidatedExternalReveal(authAS, entry); err != nil {
			return err
		}
	}
	return nil
}

// SeedExternalEd25519RevealsBatch deterministically flushes up to maxBatch
// sorted external Ed25519 reveals starting at startOffset into AuthRegistry[0x03],
// maintaining or clearing AuthRegistry[0x04] seed-progress cursor when
// len(entries) > maxBatch (D-5, H-2).
func SeedExternalEd25519RevealsBatch(
	authAS *chain.AccountStore,
	entries []chain.ExternalEd25519Reveal,
	anchorHeight uint64,
	startOffset uint64,
	maxBatch int,
) error {
	if authAS == nil {
		return nil
	}
	if maxBatch <= 0 {
		maxBatch = MaxStep0SeedRevealsPerMomentum
	}
	total := uint64(len(entries))
	if startOffset >= total {
		if startOffset > 0 {
			return authAS.DeleteStorage([]byte{chain.AuthRegistryPrefixSeedCursor})
		}
		return nil
	}
	endOffset := startOffset + uint64(maxBatch)
	if endOffset > total {
		endOffset = total
	}
	return SeedExternalEd25519RevealsWindow(authAS, entries[startOffset:endOffset], total, anchorHeight, startOffset)
}

// SeedExternalEd25519RevealsWindow flushes a pre-sliced O(maxBatch) window of
// sorted external Ed25519 reveals starting at startOffset out of total entries
// into AuthRegistry[0x03], updating or clearing AuthRegistry[0x04] cursor (Round-2 M-1).
func SeedExternalEd25519RevealsWindow(
	authAS *chain.AccountStore,
	window []chain.ExternalEd25519Reveal,
	total uint64,
	anchorHeight uint64,
	startOffset uint64,
) error {
	if authAS == nil {
		return nil
	}
	if len(window) == 0 || startOffset >= total {
		if startOffset > 0 {
			return authAS.DeleteStorage([]byte{chain.AuthRegistryPrefixSeedCursor})
		}
		return nil
	}
	for i := range window {
		if err := writePrevalidatedExternalReveal(authAS, window[i]); err != nil {
			return err
		}
	}
	endOffset := startOffset + uint64(len(window))
	if endOffset < total {
		cur := chain.EncodeAuthSeedCursor(chain.AuthExternalSeedCursor{
			AnchorHeight:   anchorHeight,
			NextOffset:     endOffset,
			LastSeededAddr: window[len(window)-1].Address,
		})
		return authAS.SetStorage([]byte{chain.AuthRegistryPrefixSeedCursor}, cur[:])
	}
	if startOffset > 0 {
		return authAS.DeleteStorage([]byte{chain.AuthRegistryPrefixSeedCursor})
	}
	return nil
}

// ResolveGenesisHash returns the canonical GenesisMomentumHash (height 1) from ms,
// falling back to params.Config().AlphanetGenesisHash when ms has no height-1 header.
func ResolveGenesisHash(ms *chain.MomentumStore, params *common.ProtocolParams) types.Hash {
	if ms != nil {
		if gen, err := ms.HeaderByHeight(1); err == nil && gen != nil && gen.Hash != types.ZeroHash {
			return gen.Hash
		}
	}
	return types.Hash(abi_common.ResolveParams(params).Config().AlphanetGenesisHash)
}

func resolveAuthChainID(ctx abi_common.VmContext, fallbackParams *common.ProtocolParams, sendBlock *nom.AccountBlock) uint64 {
	if sendBlock != nil && sendBlock.ChainIdentifier != 0 {
		return sendBlock.ChainIdentifier
	}
	if ctx != nil {
		if fm := ctx.FrontierMomentum(); fm != nil && fm.ChainIdentifier != 0 {
			return fm.ChainIdentifier
		}
		if p := ctx.Params(); p != nil && p.ChainIdentifier() != 0 {
			return p.ChainIdentifier()
		}
	}
	return abi_common.ResolveParams(fallbackParams).ChainIdentifier()
}

func loadAuthRecordFromCtx(ctx abi_common.VmContext, targetAddr types.Address, incHeight uint64) (chain.AuthRecord, error) {
	k := chain.AuthRecordStorageKey(targetAddr)
	raw, err := ctx.GetStorage(k[:])
	if err != nil {
		if errors.Is(err, storage.ErrNotFound) {
			return chain.AuthRecord{}, nil
		}
		return chain.AuthRecord{}, err
	}
	if len(raw) == 0 {
		return chain.AuthRecord{}, nil
	}
	rec, err := chain.DecodeAuthRecord(raw)
	if err != nil {
		return chain.AuthRecord{}, err
	}
	if incHeight > 0 {
		rec = rec.EffectiveAt(incHeight)
	}
	return rec, nil
}

func savePendingRotationToCtx(
	ctx abi_common.VmContext,
	targetAddr types.Address,
	baseRec chain.AuthRecord,
	newAlgId uint8,
	newPubRaw []byte,
	incHeight uint64,
) error {
	effHeight := incHeight + 1
	pubCopy := make([]byte, len(newPubRaw))
	copy(pubCopy, newPubRaw)

	baseRec.PendingAlgId = newAlgId
	baseRec.PendingPublicKey = pubCopy
	baseRec.PendingEffectiveHeight = effHeight
	baseRec.RotationNonce++

	packed, err := chain.EncodeAuthRecord(baseRec)
	if err != nil {
		return err
	}
	recKey := chain.AuthRecordStorageKey(targetAddr)
	if err := ctx.SetStorage(recKey[:], packed); err != nil {
		return err
	}

	idxKey := chain.AuthPendingIndexStorageKey(effHeight, targetAddr)
	var one [8]byte
	binary.BigEndian.PutUint64(one[:], 1)
	return ctx.SetStorage(idxKey[:], one[:])
}

func isSunsetActiveAtInclusion(ctx abi_common.VmContext, fallbackParams *common.ProtocolParams, incMS *chain.MomentumStore, incHeight uint64) (bool, error) {
	if incMS != nil && incHeight > 1 {
		p := fallbackParams
		if ctx != nil && ctx.Params() != nil {
			p = ctx.Params()
		}
		sunsetID := types.Hash(abi_common.ResolveParams(p).Config().LegacyCryptoSunsetSporkID)
		if !incMS.ReadOnly() {
			if hh, err := incMS.Identifier(); err == nil && hh.Height == 0 {
				var key [1 + types.HashSize]byte
				key[0] = 0x01
				copy(key[1:], sunsetID[:])
				raw, ok, err := incMS.GetAccountStore(types.SporkContract).GetStorage(key[:])
				if err != nil || !ok {
					return false, err
				}
				rec, err := chain.DecodeSporkRecord(raw)
				if err != nil {
					return false, err
				}
				return chain.IsSporkEnforcedAt(rec.Activated, rec.EnforcementHeight, incHeight), nil
			}
		}
		return incMS.IsSporkActiveAtHeight(sunsetID, incHeight)
	}
	if ctx != nil {
		return (ctx.SporkMask() & uint64(pow.SporkBitLegacyCryptoSunset)) != 0, nil
	}
	return false, nil
}

func validateTargetPQSuite(algId uint8, rawPub []byte, sigWire []byte) error {
	if algId == crypto.AlgEd25519 || !crypto.IsSupportedUserAuthAlg(algId) {
		return vmerr.ErrInvalidArguments
	}
	wantPubWire, ok := crypto.ExpectedWirePubKeySize(algId)
	if !ok || len(rawPub) != wantPubWire-1 {
		return vmerr.ErrInvalidArguments
	}
	wantSigWire, ok := crypto.ExpectedWireSigSize(algId)
	if !ok || len(sigWire) != wantSigWire || sigWire[0] != algId {
		return vmerr.ErrAuthInvalidPop
	}
	return nil
}

// -----------------------------------------------------------------------------
// AuthRegistryContract (#14) & All 5 Methods
// -----------------------------------------------------------------------------

// Contract is an immutable instance of AuthRegistryContract (#14).
type Contract struct {
	methods map[[4]byte]abi_common.EmbeddedMethod
}

// NewContract constructs an immutable AuthRegistryContract instance configured with params.
func NewContract(params *common.ProtocolParams) *Contract {
	p := abi_common.ResolveParams(params)
	list := []abi_common.EmbeddedMethod{
		&RotateKeyMethod{params: p},
		&RescueWithPoKoSMethod{params: p},
		&PrecommitKeyMethod{params: p},
		&UpgradeHybridToPureMLDSA44Method{params: p},
		&RecordExposedEd25519KeyMethod{},
	}
	methods := make(map[[4]byte]abi_common.EmbeddedMethod, len(list))
	for _, m := range list {
		methods[m.Selector()] = m
	}
	return &Contract{methods: methods}
}

func (*Contract) Address() types.Address {
	return types.AuthRegistryContract
}

func (c *Contract) GetMethod(selector [4]byte) (abi_common.EmbeddedMethod, bool) {
	m, ok := c.methods[selector]
	return m, ok
}

// RotateKeyMethod implements AuthRegistry.RotateKey(uint8,uint64,bytes,bytes) (0xeb35f142).
type RotateKeyMethod struct {
	params *common.ProtocolParams
}

func (*RotateKeyMethod) Name() string      { return "RotateKey" }
func (*RotateKeyMethod) Selector() [4]byte { return SelectorRotateKey }
func (*RotateKeyMethod) ABI() *abi.Method {
	m := ABI().Methods["RotateKey"]
	return &m
}

func (*RotateKeyMethod) validateSend(block *nom.AccountBlock, repack bool) (*RotateKeyParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	if !block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	if block.Address[0] != types.UserAddrByte && block.Address[0] != types.PQUserAddrByte {
		return nil, vmerr.ErrPermissionDenied
	}
	param := &RotateKeyParam{}
	if err := ABI().UnpackMethod(param, "RotateKey", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if err := validateTargetPQSuite(param.AlgId, param.NewPublicKey, param.NewKeyPopSignature); err != nil {
		return nil, err
	}
	if repack {
		packed, err := ABI().PackMethod(
			"RotateKey",
			param.AlgId,
			param.ExpectedRotationNonce,
			param.NewPublicKey,
			param.NewKeyPopSignature,
		)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *RotateKeyMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *RotateKeyMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	param, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	incH := abi_common.EffectiveInclusionHeight(ctx)
	if incH == 0 {
		return nil, vmerr.ErrInvalidArguments
	}
	incMS := abi_common.EffectiveInclusionMomentumStore(ctx)
	if param.AlgId == crypto.AlgHybridEdMLDSA44 {
		sunset, sErr := isSunsetActiveAtInclusion(ctx, m.params, incMS, incH)
		if sErr != nil {
			return nil, sErr
		}
		if sunset {
			return nil, vmerr.ErrABLegacyCryptoDisabled
		}
	}

	targetAddr := sendBlock.Address
	rec, err := loadAuthRecordFromCtx(ctx, targetAddr, incH)
	if err != nil {
		return nil, err
	}
	if param.ExpectedRotationNonce != rec.RotationNonce {
		return nil, vmerr.ErrAuthStaleGeneration
	}
	if rec.PendingEffectiveHeight != 0 {
		return nil, vmerr.ErrAuthPendingRotationExists
	}
	if rec.RotationNonce == math.MaxUint64 {
		return nil, vmerr.ErrAuthNonceOverflow
	}

	popIn := AuthPopInput{
		ChainIdentifier:       resolveAuthChainID(ctx, m.params, sendBlock),
		GenesisMomentumHash:   ResolveGenesisHash(incMS, ctx.Params()),
		OpByte:                AuthPopOpRotateKey,
		TargetAddress:         targetAddr,
		SenderAddress:         sendBlock.Address,
		SenderHeight:          sendBlock.Height,
		ExpectedRotationNonce: rec.RotationNonce,
		PrevActivePubKeyHash:  rec.ActivePubKeyHash,
		AlgId:                 param.AlgId,
		NewPublicKeyRaw:       param.NewPublicKey,
	}
	if err := VerifyAuthPopSignature(popIn, param.NewKeyPopSignature); err != nil {
		return nil, err
	}
	if err := savePendingRotationToCtx(ctx, targetAddr, rec, param.AlgId, param.NewPublicKey, incH); err != nil {
		return nil, err
	}
	return nil, nil
}

// RescueWithPoKoSMethod implements AuthRegistry.RescueWithPoKoS(address,uint8,bytes,bytes) (0x60c3b470).
type RescueWithPoKoSMethod struct {
	params *common.ProtocolParams
}

func (*RescueWithPoKoSMethod) Name() string      { return "RescueWithPoKoS" }
func (*RescueWithPoKoSMethod) Selector() [4]byte { return SelectorRescueWithPoKoS }
func (*RescueWithPoKoSMethod) ABI() *abi.Method {
	m := ABI().Methods["RescueWithPoKoS"]
	return &m
}

func (*RescueWithPoKoSMethod) validateSend(block *nom.AccountBlock, repack bool) (*RescueWithPoKoSParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	if !block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	param := &RescueWithPoKoSParam{}
	if err := ABI().UnpackMethod(param, "RescueWithPoKoS", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if param.TargetAddress[0] != types.UserAddrByte || param.TargetAddress == types.ZeroAddress {
		return nil, vmerr.ErrInvalidArguments
	}
	if err := validateTargetPQSuite(param.AlgId, param.NewPublicKey, param.NewKeyPopSignature); err != nil {
		return nil, err
	}
	if len(block.ProofWitness) == 0 ||
		len(block.ProofWitness) > crypto.MaxSingleProofWitnessBytes ||
		block.ProofWitness[0] != crypto.AlgProofWHIRSha3V1 {
		return nil, vmerr.ErrAuthInvalidPoKoS
	}
	if repack {
		packed, err := ABI().PackMethod(
			"RescueWithPoKoS",
			param.TargetAddress,
			param.AlgId,
			param.NewPublicKey,
			param.NewKeyPopSignature,
		)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

// VerifyRescueSendProof validates the cryptographic zenon-auth-pop:v3 PoP
// signature and WHIR-SHA3-v1 R_PoKoS STARK proof on a RescueWithPoKoS UserSend
// against ms before mempool admission or Momentum inclusion so an unauthenticated
// relay or malicious producer cannot confirm a RescueWithPoKoS UserSend with a
// stripped or corrupted ProofWitness (M-2).
func VerifyRescueSendProof(
	ms *chain.MomentumStore,
	params *common.ProtocolParams,
	incHeight uint64,
	sendBlock *nom.AccountBlock,
) error {
	var rm RescueWithPoKoSMethod
	rm.params = params
	param, err := rm.validateSend(sendBlock, false)
	if err != nil {
		return err
	}
	if ms == nil {
		return vmerr.ErrAuthUnknownExposure
	}
	var expectedNonce uint64
	if rec, hasRec, rErr := ms.EffectiveAuthRecordAt(param.TargetAddress, incHeight); rErr != nil {
		return rErr
	} else if hasRec {
		if rec.HasActiveKey() {
			return vmerr.ErrAuthTargetAlreadyPQ
		}
		if rec.PendingEffectiveHeight != 0 {
			return vmerr.ErrAuthPendingRotationExists
		}
		if rec.RotationNonce == math.MaxUint64 {
			return vmerr.ErrAuthNonceOverflow
		}
		expectedNonce = rec.RotationNonce
	}
	chainID := sendBlock.ChainIdentifier
	if chainID == 0 {
		chainID = abi_common.ResolveParams(params).ChainIdentifier()
	}
	genesisHash := ResolveGenesisHash(ms, params)
	popIn := AuthPopInput{
		ChainIdentifier:       chainID,
		GenesisMomentumHash:   genesisHash,
		OpByte:                AuthPopOpRescuePoKoS,
		TargetAddress:         param.TargetAddress,
		SenderAddress:         sendBlock.Address,
		SenderHeight:          sendBlock.Height,
		ExpectedRotationNonce: expectedNonce,
		PrevActivePubKeyHash:  types.ZeroHash,
		AlgId:                 param.AlgId,
		NewPublicKeyRaw:       param.NewPublicKey,
	}
	if err := VerifyAuthPopSignature(popIn, param.NewKeyPopSignature); err != nil {
		return err
	}
	hasExposedPK, expectedPubKeyA, err := ResolveLegacyEd25519Exposure(ms, nil, param.TargetAddress)
	if err != nil {
		return err
	}
	pi := zkverify.PoKoSPublicInputs{
		GenesisHash:     genesisHash,
		ChainIdentifier: chainID,
		TargetAddress:   param.TargetAddress,
		HasExposedPK:    hasExposedPK,
		ExpectedPubKeyA: expectedPubKeyA,
		PopDigest:       AuthPopDigest(popIn),
	}
	if !PreverifyAndCachePoKoSProof(pi, sendBlock.ProofWitness) {
		return vmerr.ErrAuthInvalidPoKoS
	}
	return nil
}

func (m *RescueWithPoKoSMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *RescueWithPoKoSMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	param, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	incH := abi_common.EffectiveInclusionHeight(ctx)
	if incH == 0 {
		return nil, vmerr.ErrInvalidArguments
	}
	incMS := abi_common.EffectiveInclusionMomentumStore(ctx)
	if incMS == nil {
		return nil, vmerr.ErrAuthUnknownExposure
	}
	if param.AlgId == crypto.AlgHybridEdMLDSA44 {
		sunset, sErr := isSunsetActiveAtInclusion(ctx, m.params, incMS, incH)
		if sErr != nil {
			return nil, sErr
		}
		if sunset {
			return nil, vmerr.ErrABLegacyCryptoDisabled
		}
	}

	rec, err := loadAuthRecordFromCtx(ctx, param.TargetAddress, incH)
	if err != nil {
		return nil, err
	}
	if rec.HasActiveKey() {
		return nil, vmerr.ErrAuthTargetAlreadyPQ
	}
	if rec.PendingEffectiveHeight != 0 {
		return nil, vmerr.ErrAuthPendingRotationExists
	}
	if rec.RotationNonce == math.MaxUint64 {
		return nil, vmerr.ErrAuthNonceOverflow
	}

	chainID := resolveAuthChainID(ctx, m.params, sendBlock)
	genesisHash := ResolveGenesisHash(incMS, ctx.Params())
	popIn := AuthPopInput{
		ChainIdentifier:       chainID,
		GenesisMomentumHash:   genesisHash,
		OpByte:                AuthPopOpRescuePoKoS,
		TargetAddress:         param.TargetAddress,
		SenderAddress:         sendBlock.Address,
		SenderHeight:          sendBlock.Height,
		ExpectedRotationNonce: rec.RotationNonce,
		PrevActivePubKeyHash:  types.ZeroHash,
		AlgId:                 param.AlgId,
		NewPublicKeyRaw:       param.NewPublicKey,
	}
	if err := VerifyAuthPopSignature(popIn, param.NewKeyPopSignature); err != nil {
		return nil, err
	}

	hasExposedPK, expectedPubKeyA, err := ResolveLegacyEd25519Exposure(incMS, ctx, param.TargetAddress)
	if err != nil {
		return nil, err
	}

	pi := zkverify.PoKoSPublicInputs{
		GenesisHash:     genesisHash,
		ChainIdentifier: chainID,
		TargetAddress:   param.TargetAddress,
		HasExposedPK:    hasExposedPK,
		ExpectedPubKeyA: expectedPubKeyA,
		PopDigest:       AuthPopDigest(popIn),
	}
	if !PreverifyAndCachePoKoSProof(pi, sendBlock.ProofWitness) {
		return nil, vmerr.ErrAuthInvalidPoKoS
	}

	if err := savePendingRotationToCtx(ctx, param.TargetAddress, rec, param.AlgId, param.NewPublicKey, incH); err != nil {
		return nil, err
	}
	return nil, nil
}

// PrecommitKeyMethod implements AuthRegistry.PrecommitKey(address,uint8,bytes,bytes) (0x3a1c6df1).
type PrecommitKeyMethod struct {
	params *common.ProtocolParams
}

func (*PrecommitKeyMethod) Name() string      { return "PrecommitKey" }
func (*PrecommitKeyMethod) Selector() [4]byte { return SelectorPrecommitKey }
func (*PrecommitKeyMethod) ABI() *abi.Method {
	m := ABI().Methods["PrecommitKey"]
	return &m
}

func (*PrecommitKeyMethod) validateSend(block *nom.AccountBlock, repack bool) (*PrecommitKeyParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	if !block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	param := &PrecommitKeyParam{}
	if err := ABI().UnpackMethod(param, "PrecommitKey", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if param.TargetAddress[0] != types.PQUserAddrByte {
		return nil, vmerr.ErrAuthAddressDerivationMismatch
	}
	if err := validateTargetPQSuite(param.AlgId, param.NewPublicKey, param.NewKeyPopSignature); err != nil {
		return nil, err
	}
	derived, err := types.DerivePQAddress(param.AlgId, param.NewPublicKey)
	if err != nil || derived != param.TargetAddress {
		return nil, vmerr.ErrAuthAddressDerivationMismatch
	}
	if repack {
		packed, err := ABI().PackMethod(
			"PrecommitKey",
			param.TargetAddress,
			param.AlgId,
			param.NewPublicKey,
			param.NewKeyPopSignature,
		)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *PrecommitKeyMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *PrecommitKeyMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	param, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	incH := abi_common.EffectiveInclusionHeight(ctx)
	if incH == 0 {
		return nil, vmerr.ErrInvalidArguments
	}
	incMS := abi_common.EffectiveInclusionMomentumStore(ctx)
	if incMS == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	if param.AlgId == crypto.AlgHybridEdMLDSA44 {
		sunset, sErr := isSunsetActiveAtInclusion(ctx, m.params, incMS, incH)
		if sErr != nil {
			return nil, sErr
		}
		if sunset {
			return nil, vmerr.ErrABLegacyCryptoDisabled
		}
	}

	targetAS := incMS.GetAccountStore(param.TargetAddress)
	hh, err := targetAS.Identifier()
	if err != nil {
		return nil, err
	}
	if hh.Height != 0 {
		return nil, vmerr.ErrAuthTargetAlreadyPQ
	}
	if _, hasCached, cErr := targetAS.GetCachedPublicKey(); cErr != nil {
		return nil, cErr
	} else if hasCached {
		return nil, vmerr.ErrAuthTargetAlreadyPQ
	}

	rec, err := loadAuthRecordFromCtx(ctx, param.TargetAddress, incH)
	if err != nil {
		return nil, err
	}
	if rec.HasActiveKey() {
		return nil, vmerr.ErrAuthTargetAlreadyPQ
	}
	if rec.PendingEffectiveHeight != 0 {
		return nil, vmerr.ErrAuthPendingRotationExists
	}
	if rec.RotationNonce == math.MaxUint64 {
		return nil, vmerr.ErrAuthNonceOverflow
	}

	popIn := AuthPopInput{
		ChainIdentifier:       resolveAuthChainID(ctx, m.params, sendBlock),
		GenesisMomentumHash:   ResolveGenesisHash(incMS, ctx.Params()),
		OpByte:                AuthPopOpPrecommitKey,
		TargetAddress:         param.TargetAddress,
		SenderAddress:         sendBlock.Address,
		SenderHeight:          sendBlock.Height,
		ExpectedRotationNonce: rec.RotationNonce,
		PrevActivePubKeyHash:  types.ZeroHash,
		AlgId:                 param.AlgId,
		NewPublicKeyRaw:       param.NewPublicKey,
	}
	if err := VerifyAuthPopSignature(popIn, param.NewKeyPopSignature); err != nil {
		return nil, err
	}
	if err := savePendingRotationToCtx(ctx, param.TargetAddress, rec, param.AlgId, param.NewPublicKey, incH); err != nil {
		return nil, err
	}
	return nil, nil
}

// UpgradeHybridToPureMLDSA44Method implements AuthRegistry.UpgradeHybridToPureMLDSA44(uint64,bytes) (0xe2043a81).
type UpgradeHybridToPureMLDSA44Method struct {
	params *common.ProtocolParams
}

func (*UpgradeHybridToPureMLDSA44Method) Name() string { return "UpgradeHybridToPureMLDSA44" }
func (*UpgradeHybridToPureMLDSA44Method) Selector() [4]byte {
	return SelectorUpgradeHybridToPureMLDSA44
}
func (*UpgradeHybridToPureMLDSA44Method) ABI() *abi.Method {
	m := ABI().Methods["UpgradeHybridToPureMLDSA44"]
	return &m
}

func (*UpgradeHybridToPureMLDSA44Method) validateSend(block *nom.AccountBlock, repack bool) (*UpgradeHybridParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	if !block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	if block.Address[0] != types.UserAddrByte && block.Address[0] != types.PQUserAddrByte {
		return nil, vmerr.ErrPermissionDenied
	}
	param := &UpgradeHybridParam{}
	if err := ABI().UnpackMethod(param, "UpgradeHybridToPureMLDSA44", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if len(param.NewKeyPopSignature) != crypto.WireMLDSA44SigSize ||
		param.NewKeyPopSignature[0] != crypto.AlgMLDSA44 {
		return nil, vmerr.ErrAuthInvalidPop
	}
	if repack {
		packed, err := ABI().PackMethod(
			"UpgradeHybridToPureMLDSA44",
			param.ExpectedRotationNonce,
			param.NewKeyPopSignature,
		)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *UpgradeHybridToPureMLDSA44Method) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *UpgradeHybridToPureMLDSA44Method) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	param, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	incH := abi_common.EffectiveInclusionHeight(ctx)
	if incH == 0 {
		return nil, vmerr.ErrInvalidArguments
	}
	incMS := abi_common.EffectiveInclusionMomentumStore(ctx)

	targetAddr := sendBlock.Address
	rec, err := loadAuthRecordFromCtx(ctx, targetAddr, incH)
	if err != nil {
		return nil, err
	}
	if param.ExpectedRotationNonce != rec.RotationNonce {
		return nil, vmerr.ErrAuthStaleGeneration
	}
	if rec.PendingEffectiveHeight != 0 {
		return nil, vmerr.ErrAuthPendingRotationExists
	}
	if rec.RotationNonce == math.MaxUint64 {
		return nil, vmerr.ErrAuthNonceOverflow
	}

	var hybridRaw []byte
	if rec.HasActiveKey() {
		if rec.ActiveAlgId != crypto.AlgHybridEdMLDSA44 || len(rec.ActivePublicKey) != crypto.HybridPubKeySize {
			return nil, vmerr.ErrInvalidArguments
		}
		hybridRaw = rec.ActivePublicKey
	} else {
		if incMS == nil {
			return nil, vmerr.ErrInvalidArguments
		}
		cachedWire, ok, cErr := incMS.GetAccountStore(targetAddr).GetCachedPublicKey()
		if cErr != nil {
			return nil, cErr
		}
		if !ok || len(cachedWire) != crypto.WireHybridPubSize || cachedWire[0] != crypto.AlgHybridEdMLDSA44 {
			return nil, vmerr.ErrInvalidArguments
		}
		hybridRaw = cachedWire[1:]
	}

	mldsaRaw := hybridRaw[crypto.Ed25519PubKeySize:]
	popIn := AuthPopInput{
		ChainIdentifier:       resolveAuthChainID(ctx, m.params, sendBlock),
		GenesisMomentumHash:   ResolveGenesisHash(incMS, ctx.Params()),
		OpByte:                AuthPopOpUpgradeHybrid,
		TargetAddress:         targetAddr,
		SenderAddress:         sendBlock.Address,
		SenderHeight:          sendBlock.Height,
		ExpectedRotationNonce: rec.RotationNonce,
		PrevActivePubKeyHash:  rec.ActivePubKeyHash,
		AlgId:                 crypto.AlgMLDSA44,
		NewPublicKeyRaw:       mldsaRaw,
	}
	if err := VerifyAuthPopSignature(popIn, param.NewKeyPopSignature); err != nil {
		return nil, err
	}
	if err := savePendingRotationToCtx(ctx, targetAddr, rec, crypto.AlgMLDSA44, mldsaRaw, incH); err != nil {
		return nil, err
	}
	return nil, nil
}

// RecordExposedEd25519KeyMethod implements AuthRegistry.RecordExposedEd25519Key(bytes) (0x2bd77273).
type RecordExposedEd25519KeyMethod struct{}

func (*RecordExposedEd25519KeyMethod) Name() string      { return "RecordExposedEd25519Key" }
func (*RecordExposedEd25519KeyMethod) Selector() [4]byte { return SelectorRecordExposedEd25519Key }
func (*RecordExposedEd25519KeyMethod) ABI() *abi.Method {
	m := ABI().Methods["RecordExposedEd25519Key"]
	return &m
}

func (*RecordExposedEd25519KeyMethod) validateSend(block *nom.AccountBlock, repack bool) (*RecordExposedEd25519KeyParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	if !block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	param := &RecordExposedEd25519KeyParam{}
	if err := ABI().UnpackMethod(param, "RecordExposedEd25519Key", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if len(param.EdPub32) != crypto.Ed25519PubKeySize || crypto.ValidateEd25519PublicKey(param.EdPub32) != nil {
		return nil, vmerr.ErrInvalidEDDSAPubKey
	}
	if repack {
		packed, err := ABI().PackMethod("RecordExposedEd25519Key", param.EdPub32)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *RecordExposedEd25519KeyMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *RecordExposedEd25519KeyMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	param, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	addr := types.PubKeyToAddress(param.EdPub32)
	k := chain.AuthExternalRevealStorageKey(addr)
	val := make([]byte, crypto.Ed25519PubKeySize)
	copy(val, param.EdPub32)
	if err := ctx.SetStorage(k[:], val); err != nil {
		return nil, err
	}
	return nil, nil
}
