package chain

import (
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"fmt"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// AuthRegistryContract internal storage key prefixes inside [0x04] (ZNN-IMP-PQ-V1 §4.5.2).
const (
	// AuthRegistryPrefixRecord stores [0x01] || targetAddr[20] -> ABI authRecord (21B key).
	AuthRegistryPrefixRecord byte = 0x01
	// AuthRegistryPrefixPendingIndex stores [0x02] || be_u64(pendingEffectiveHeight) || targetAddr[20] -> be_u64(1) (29B key).
	AuthRegistryPrefixPendingIndex byte = 0x02
	// AuthRegistryPrefixExternalReveal stores [0x03] || addr[20] -> pk32[32] (21B key, D-5 / R4-02).
	AuthRegistryPrefixExternalReveal byte = 0x03
	// AuthRegistryPrefixSeedCursor stores [0x04] -> be_u64(anchorHeight) || be_u64(nextOffset) || lastSeededAddr[20]
	// (1B key, 36B value) ONLY while an oversized (> 256) H_spork10 external-reveal
	// flush is being deterministically amortized across consecutive Step-0 slots (H-2).
	AuthRegistryPrefixSeedCursor byte = 0x04

	AuthRecordStorageKeyLen      = 1 + types.AddressSize     // 21
	AuthPendingIndexKeyLen       = 1 + 8 + types.AddressSize // 29
	AuthExternalRevealKeyLen     = 1 + types.AddressSize     // 21
	AuthExternalSeedCursorValLen = 8 + 8 + types.AddressSize // 36
	NomAuthRecordLogicalLen      = 1 + types.AddressSize + 1 + AuthRecordStorageKeyLen
	NomCachedPubKeyLogicalLen    = 1 + types.AddressSize + 1
)

// ErrInvalidAuthRecord indicates a malformed persisted AuthRegistryContract authRecord ABI value.
var ErrInvalidAuthRecord = errors.New("chain: invalid AuthRegistry authRecord ABI encoding")

const authRecordABISchemaJSON = `[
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

var authRecordABIOnce = sync.OnceValue(func() abi.ABI {
	parsed, err := abi.ParseJSON([]byte(authRecordABISchemaJSON))
	if err != nil {
		panic(fmt.Sprintf("chain: invalid static authRecord ABI schema: %v", err))
	}
	return parsed
})

// AuthRecord represents an on-chain AuthRegistryContract (#14) authentication record
// stored at [0x01] || targetAddr[20] (ZNN-SPEC-PHASE1-v4 / ZNN-IMP-PQ-V1 §4.5.2).
//
// ActivePublicKey and PendingPublicKey store the raw public-key payload (without the
// 1-byte algId prefix); ActivePubKeyWire() reconstructs canonical [ActiveAlgId] || ActivePublicKey,
// and ActivePubKeyHash commits SHA3-256([ActiveAlgId] || ActivePublicKey).
type AuthRecord struct {
	ActiveAlgId            uint8
	ActivePublicKey        []byte
	ActivePubKeyHash       types.Hash
	PendingAlgId           uint8
	PendingPublicKey       []byte
	PendingEffectiveHeight uint64
	RotationNonce          uint64
}

// HasActiveKey reports whether r carries an initialized active authentication key.
func (r AuthRecord) HasActiveKey() bool {
	return r.ActivePubKeyHash != types.ZeroHash && len(r.ActivePublicKey) > 0
}

// ActivePubKeyWire returns canonical wire-framed [ActiveAlgId] || ActivePublicKey,
// or nil when no active key is present.
func (r AuthRecord) ActivePubKeyWire() []byte {
	if !r.HasActiveKey() {
		return nil
	}
	out := make([]byte, 1+len(r.ActivePublicKey))
	out[0] = r.ActiveAlgId
	copy(out[1:], r.ActivePublicKey)
	return out
}

// EffectiveAt returns a copy of r with any due pending rotation
// (0 < PendingEffectiveHeight <= inclusionHeight) promoted to Active* in memory.
// Used by read-only verifiers (e.g. LegacyDposV1.VerifyMomentumProducer evaluating
// parentStore at m.Height, or Stage-2 parallel preverification over FrontierView).
func (r AuthRecord) EffectiveAt(inclusionHeight uint64) AuthRecord {
	out := AuthRecord{
		ActiveAlgId:            r.ActiveAlgId,
		ActivePubKeyHash:       r.ActivePubKeyHash,
		PendingAlgId:           r.PendingAlgId,
		PendingEffectiveHeight: r.PendingEffectiveHeight,
		RotationNonce:          r.RotationNonce,
	}
	if len(r.ActivePublicKey) > 0 {
		out.ActivePublicKey = make([]byte, len(r.ActivePublicKey))
		copy(out.ActivePublicKey, r.ActivePublicKey)
	}
	if len(r.PendingPublicKey) > 0 {
		out.PendingPublicKey = make([]byte, len(r.PendingPublicKey))
		copy(out.PendingPublicKey, r.PendingPublicKey)
	}
	if out.PendingEffectiveHeight != 0 && inclusionHeight >= out.PendingEffectiveHeight && len(out.PendingPublicKey) > 0 {
		wire := make([]byte, 1+len(out.PendingPublicKey))
		wire[0] = out.PendingAlgId
		copy(wire[1:], out.PendingPublicKey)
		out.ActiveAlgId = out.PendingAlgId
		out.ActivePublicKey = out.PendingPublicKey
		out.ActivePubKeyHash = types.Hash(sha3.Sum256(wire))
		out.PendingAlgId = 0
		out.PendingPublicKey = nil
		out.PendingEffectiveHeight = 0
	}
	return out
}

// AuthRecordStorageKey builds [0x01] || targetAddr[20] (21 bytes).
func AuthRecordStorageKey(targetAddr types.Address) [AuthRecordStorageKeyLen]byte {
	var k [AuthRecordStorageKeyLen]byte
	k[0] = AuthRegistryPrefixRecord
	copy(k[1:], targetAddr[:])
	return k
}

// AuthPendingIndexStorageKey builds [0x02] || be_u64(effectiveHeight) || targetAddr[20] (29 bytes).
func AuthPendingIndexStorageKey(effectiveHeight uint64, targetAddr types.Address) [AuthPendingIndexKeyLen]byte {
	var k [AuthPendingIndexKeyLen]byte
	k[0] = AuthRegistryPrefixPendingIndex
	binary.BigEndian.PutUint64(k[1:9], effectiveHeight)
	copy(k[9:], targetAddr[:])
	return k
}

// AuthExternalRevealStorageKey builds [0x03] || addr[20] (21 bytes).
func AuthExternalRevealStorageKey(addr types.Address) [AuthExternalRevealKeyLen]byte {
	var k [AuthExternalRevealKeyLen]byte
	k[0] = AuthRegistryPrefixExternalReveal
	copy(k[1:], addr[:])
	return k
}

// NomAuthRecordLogicalKey builds the top-level MomentumStore logical key
// [0x03] || AuthRegistryContract[20] || [0x04] || [0x01] || targetAddr[20] (43 bytes).
func NomAuthRecordLogicalKey(targetAddr types.Address) [NomAuthRecordLogicalLen]byte {
	var k [NomAuthRecordLogicalLen]byte
	k[0] = PrefixMomentumAccountStore
	copy(k[1:1+types.AddressSize], types.AuthRegistryContract[:])
	k[1+types.AddressSize] = PrefixAccountContractStorage
	k[1+types.AddressSize+1] = AuthRegistryPrefixRecord
	copy(k[1+types.AddressSize+2:], targetAddr[:])
	return k
}

// NomCachedPubKeyLogicalKey builds the top-level MomentumStore logical key
// [0x03] || addr[20] || [0x09] (22 bytes).
func NomCachedPubKeyLogicalKey(addr types.Address) [NomCachedPubKeyLogicalLen]byte {
	var k [NomCachedPubKeyLogicalLen]byte
	k[0] = PrefixMomentumAccountStore
	copy(k[1:1+types.AddressSize], addr[:])
	k[1+types.AddressSize] = KeyAccountCachedPublicKey
	return k
}

// EncodeAuthRecord ABI-packs rec using AuthRegistryContract's canonical authRecord variable schema.
func EncodeAuthRecord(rec AuthRecord) ([]byte, error) {
	activePub := rec.ActivePublicKey
	if activePub == nil {
		activePub = []byte{}
	}
	pendingPub := rec.PendingPublicKey
	if pendingPub == nil {
		pendingPub = []byte{}
	}
	return authRecordABIOnce().PackVariable(
		"authRecord",
		rec.ActiveAlgId,
		activePub,
		rec.ActivePubKeyHash,
		rec.PendingAlgId,
		pendingPub,
		rec.PendingEffectiveHeight,
		rec.RotationNonce,
	)
}

// DecodeAuthRecord unpacks and structurally validates an ABI-encoded authRecord.
func DecodeAuthRecord(raw []byte) (AuthRecord, error) {
	if len(raw) == 0 {
		return AuthRecord{}, ErrInvalidAuthRecord
	}
	var rec AuthRecord
	if err := authRecordABIOnce().UnpackVariable(&rec, "authRecord", raw); err != nil {
		return AuthRecord{}, fmt.Errorf("%w: %v", ErrInvalidAuthRecord, err)
	}
	if rec.ActivePubKeyHash != types.ZeroHash {
		wantWire, ok := crypto.ExpectedWirePubKeySize(rec.ActiveAlgId)
		if !ok || rec.ActiveAlgId == crypto.AlgEd25519 || len(rec.ActivePublicKey) != wantWire-1 {
			return AuthRecord{}, ErrInvalidAuthRecord
		}
		wire := make([]byte, wantWire)
		wire[0] = rec.ActiveAlgId
		copy(wire[1:], rec.ActivePublicKey)
		if types.Hash(sha3.Sum256(wire)) != rec.ActivePubKeyHash {
			return AuthRecord{}, ErrInvalidAuthRecord
		}
	} else if len(rec.ActivePublicKey) != 0 || rec.ActiveAlgId != 0 {
		return AuthRecord{}, ErrInvalidAuthRecord
	}
	if rec.PendingEffectiveHeight != 0 {
		wantWire, ok := crypto.ExpectedWirePubKeySize(rec.PendingAlgId)
		if !ok || rec.PendingAlgId == crypto.AlgEd25519 || len(rec.PendingPublicKey) != wantWire-1 {
			return AuthRecord{}, ErrInvalidAuthRecord
		}
	} else if len(rec.PendingPublicKey) != 0 || rec.PendingAlgId != 0 {
		return AuthRecord{}, ErrInvalidAuthRecord
	}
	return rec, nil
}

// GetAuthRecord loads AuthRegistryContract storage [0x01] || addr[20] from ms.
// Returns (AuthRecord{}, false, nil) when absent.
func (ms *MomentumStore) GetAuthRecord(addr types.Address) (AuthRecord, bool, error) {
	if ms == nil {
		return AuthRecord{}, false, ErrNilStore
	}
	k := AuthRecordStorageKey(addr)
	raw, ok, err := ms.GetAccountStore(types.AuthRegistryContract).GetStorage(k[:])
	if err != nil || !ok || len(raw) == 0 {
		return AuthRecord{}, false, err
	}
	rec, err := DecodeAuthRecord(raw)
	if err != nil {
		return AuthRecord{}, false, err
	}
	return rec, true, nil
}

// EffectiveAuthRecordAt loads AuthRegistryContract storage [0x01] || addr[20]
// and returns the record as of inclusionHeight (promoting any pending rotation
// with PendingEffectiveHeight <= inclusionHeight in memory).
func (ms *MomentumStore) EffectiveAuthRecordAt(addr types.Address, inclusionHeight uint64) (AuthRecord, bool, error) {
	rec, ok, err := ms.GetAuthRecord(addr)
	if err != nil || !ok {
		return AuthRecord{}, false, err
	}
	return rec.EffectiveAt(inclusionHeight), true, nil
}

// GetExternalEd25519Reveal loads AuthRegistryContract storage [0x03] || addr[20]
// from ms, verifying that the stored 32-byte Ed25519 public key is canonical and
// derives addr.
func (ms *MomentumStore) GetExternalEd25519Reveal(addr types.Address) ([crypto.Ed25519PubKeySize]byte, bool, error) {
	var pk [crypto.Ed25519PubKeySize]byte
	if ms == nil {
		return pk, false, ErrNilStore
	}
	k := AuthExternalRevealStorageKey(addr)
	raw, ok, err := ms.GetAccountStore(types.AuthRegistryContract).GetStorage(k[:])
	if err != nil || !ok || len(raw) == 0 {
		return pk, false, err
	}
	if len(raw) != crypto.Ed25519PubKeySize {
		return pk, false, fmt.Errorf("%w: AuthRegistry[0x03] len %d != 32", ErrCorruptEncoding, len(raw))
	}
	if err := crypto.ValidateEd25519PublicKey(raw); err != nil {
		return pk, false, fmt.Errorf("%w: AuthRegistry[0x03] invalid Ed25519 key: %v", ErrCorruptEncoding, err)
	}
	if types.PubKeyToAddress(raw) != addr {
		return pk, false, fmt.Errorf("%w: AuthRegistry[0x03] address mismatch", ErrCorruptEncoding)
	}
	copy(pk[:], raw)
	return pk, true, nil
}

// AuthExternalSeedCursor tracks in-progress amortized Step-0 seeding of
// AuthRegistry[0x03] when > 256 external Ed25519 reveals existed prior to H_spork10 (H-2).
type AuthExternalSeedCursor struct {
	AnchorHeight   uint64
	NextOffset     uint64
	LastSeededAddr types.Address
}

// EncodeAuthSeedCursor encodes c into its canonical 36-byte big-endian wire form.
func EncodeAuthSeedCursor(c AuthExternalSeedCursor) [AuthExternalSeedCursorValLen]byte {
	var out [AuthExternalSeedCursorValLen]byte
	binary.BigEndian.PutUint64(out[0:8], c.AnchorHeight)
	binary.BigEndian.PutUint64(out[8:16], c.NextOffset)
	copy(out[16:36], c.LastSeededAddr[:])
	return out
}

// DecodeAuthSeedCursor parses a 36-byte AuthRegistry[0x04] cursor value.
func DecodeAuthSeedCursor(raw []byte) (AuthExternalSeedCursor, error) {
	if len(raw) != AuthExternalSeedCursorValLen {
		return AuthExternalSeedCursor{}, fmt.Errorf("%w: AuthRegistry[0x04] len %d != %d",
			ErrCorruptEncoding, len(raw), AuthExternalSeedCursorValLen)
	}
	var c AuthExternalSeedCursor
	c.AnchorHeight = binary.BigEndian.Uint64(raw[0:8])
	c.NextOffset = binary.BigEndian.Uint64(raw[8:16])
	copy(c.LastSeededAddr[:], raw[16:36])
	if c.AnchorHeight == 0 || c.NextOffset == 0 {
		return AuthExternalSeedCursor{}, fmt.Errorf("%w: invalid zero AuthRegistry[0x04] cursor", ErrCorruptEncoding)
	}
	return c, nil
}

// GetAuthExternalSeedCursor reads AuthRegistry[0x04] if an amortized Step-0
// external-reveal seed is currently in progress.
func (ms *MomentumStore) GetAuthExternalSeedCursor() (AuthExternalSeedCursor, bool, error) {
	if ms == nil {
		return AuthExternalSeedCursor{}, false, ErrNilStore
	}
	raw, ok, err := ms.GetAccountStore(types.AuthRegistryContract).GetStorage([]byte{AuthRegistryPrefixSeedCursor})
	if err != nil || !ok || len(raw) == 0 {
		return AuthExternalSeedCursor{}, false, err
	}
	c, decErr := DecodeAuthSeedCursor(raw)
	if decErr != nil {
		return AuthExternalSeedCursor{}, false, decErr
	}
	return c, true, nil
}

// ReadEffectiveAuthRecordFromReader resolves [0x01] || addr[20] directly from a
// lock-free logical KVReader (such as *storage.FrontierView in Stage-2 parallel
// preverification workers) without allocating a MomentumStore.
func ReadEffectiveAuthRecordFromReader(r storage.KVReader, addr types.Address, inclusionHeight uint64) (AuthRecord, bool, error) {
	if r == nil {
		return AuthRecord{}, false, nil
	}
	key := NomAuthRecordLogicalKey(addr)
	if view, ok := r.(*storage.FrontierView); ok && view != nil {
		var rec AuthRecord
		found, err := view.ViewValue(key[:], func(raw []byte) error {
			if len(raw) == 0 {
				return nil
			}
			var decErr error
			rec, decErr = DecodeAuthRecord(raw)
			return decErr
		})
		if err != nil || !found {
			return AuthRecord{}, false, err
		}
		return rec.EffectiveAt(inclusionHeight), true, nil
	}
	raw, closer, err := r.Get(key[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			return AuthRecord{}, false, nil
		}
		return AuthRecord{}, false, err
	}
	rec, decErr := DecodeAuthRecord(raw)
	closeErr := closer.Close()
	if decErr != nil {
		return AuthRecord{}, false, decErr
	}
	if closeErr != nil {
		return AuthRecord{}, false, closeErr
	}
	return rec.EffectiveAt(inclusionHeight), true, nil
}

// ReadCachedPublicKeyFromReader resolves AccountStore[0x09] directly from a
// lock-free logical KVReader (such as *storage.FrontierView in Stage-2 parallel
// preverification workers).
func ReadCachedPublicKeyFromReader(r storage.KVReader, addr types.Address) ([]byte, bool, error) {
	if r == nil {
		return nil, false, nil
	}
	key := NomCachedPubKeyLogicalKey(addr)
	if view, ok := r.(*storage.FrontierView); ok && view != nil {
		var out []byte
		found, err := view.ViewValue(key[:], func(raw []byte) error {
			if len(raw) == 0 {
				return nil
			}
			if _, vErr := crypto.ValidatePublicKeyWire(raw); vErr != nil {
				return vErr
			}
			out = make([]byte, len(raw))
			copy(out, raw)
			return nil
		})
		if err != nil || !found || len(out) == 0 {
			return nil, false, err
		}
		return out, true, nil
	}
	raw, closer, err := r.Get(key[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			return nil, false, nil
		}
		return nil, false, err
	}
	if len(raw) == 0 {
		_ = closer.Close()
		return nil, false, nil
	}
	if _, vErr := crypto.ValidatePublicKeyWire(raw); vErr != nil {
		_ = closer.Close()
		return nil, false, vErr
	}
	out := make([]byte, len(raw))
	copy(out, raw)
	if closeErr := closer.Close(); closeErr != nil {
		return nil, false, closeErr
	}
	return out, true, nil
}
