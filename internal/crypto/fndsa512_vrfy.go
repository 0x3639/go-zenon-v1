package crypto

import "crypto/sha3"

// FNDSA512VerifyingKey is a value-safe, immutable decoded FN-DSA-512 (logn = 9)
// public key holding pre-expanded NTT coefficients mod 12289 and the 64-byte
// SHAKE256 public key digest.
type FNDSA512VerifyingKey struct {
	h         [fndsa512N]uint16
	hashedKey [64]byte
	valid     bool
}

func parseFNDSA512PublicKeyInto(vk *FNDSA512VerifyingKey, rawPub []byte) error {
	if len(rawPub) != FNDSA512PubKeySize {
		return ErrInvalidFNDSA512PublicKey
	}
	head := rawPub[0]
	if head != byte(FNDSA512LogN) {
		return ErrInvalidFNDSA512PublicKey
	}
	if _, ok := fndsaModQDecode(rawPub[1:], vk.h[:]); !ok {
		return ErrInvalidFNDSA512PublicKey
	}
	var sh sha3.SHAKE
	_, _ = sh.Write(rawPub)
	_, _ = sh.Read(vk.hashedKey[:])

	fndsaMQPolyExtToInt(FNDSA512LogN, vk.h[:])
	fndsaMQPolyIntToNTT(FNDSA512LogN, vk.h[:])
	vk.valid = true
	return nil
}

// ParseFNDSA512PublicKey decodes and validates an 897-byte FN-DSA-512 verifying key.
func ParseFNDSA512PublicKey(rawPub []byte) (*FNDSA512VerifyingKey, error) {
	var vk FNDSA512VerifyingKey
	if err := parseFNDSA512PublicKeyInto(&vk, rawPub); err != nil {
		return nil, err
	}
	return &vk, nil
}

func (vk *FNDSA512VerifyingKey) verifyInner(
	domainCtx []byte,
	hashID []byte,
	isRaw bool,
	hv []byte,
	rawSig []byte,
) bool {
	if vk == nil || !vk.valid || len(domainCtx) > 255 {
		return false
	}
	if len(rawSig) != FNDSA512SigSize {
		return false
	}
	if rawSig[0] != byte(0x30+FNDSA512LogN) {
		return false
	}

	var s2i [fndsa512N]int16
	if !fndsaCompDecode(rawSig[1+fndsa512NonceSize:], s2i[:]) {
		return false
	}

	norm2 := fndsaSignedPolySqNorm(FNDSA512LogN, s2i[:])

	var t1 [fndsa512N]uint16
	var t2 [fndsa512N]uint16

	fndsaHashToPoint(rawSig[1:1+fndsa512NonceSize], &vk.hashedKey, domainCtx, hashID, isRaw, hv, &t1)
	fndsaMQPolyExtToInt(FNDSA512LogN, t1[:])

	fndsaMQPolySignedToExt(FNDSA512LogN, s2i[:], t2[:])
	fndsaMQPolyExtToInt(FNDSA512LogN, t2[:])
	fndsaMQPolyIntToNTT(FNDSA512LogN, t2[:])

	fndsaMQPolyMulNTT(FNDSA512LogN, t2[:], vk.h[:])
	fndsaMQPolyNTTToInt(FNDSA512LogN, t2[:])
	fndsaMQPolySubInt(FNDSA512LogN, t1[:], t2[:])
	fndsaMQPolyIntToExt(FNDSA512LogN, t1[:])

	norm1 := fndsaMQPolySqNorm(FNDSA512LogN, t1[:])
	// Match rust-fn-dsa 0.3.0: norm1 < norm2.wrapping_neg() rejects uint32 overflow AND s2 == 0 (norm2 == 0).
	return norm1 < -norm2 && (norm1+norm2) <= fndsaSQBeta512
}

// VerifyRaw verifies an FN-DSA-512 signature over raw message msg using HASH_ID_RAW ([0x00])
// and domain separation context domainCtx (at most 255 bytes).
func (vk *FNDSA512VerifyingKey) VerifyRaw(domainCtx []byte, msg []byte, rawSig []byte) bool {
	return vk.verifyInner(domainCtx, nil, true, msg, rawSig)
}

// VerifyWithHashID verifies an FN-DSA-512 signature using an explicit FN-DSA v0.3.0
// hash identifier ([0x00] for raw messages, or a DER-encoded ASN.1 hash OID for pre-hashed digests).
// HASH_ID_ORIGINAL_FALCON ([0xFF]) is strictly rejected.
func (vk *FNDSA512VerifyingKey) VerifyWithHashID(domainCtx []byte, hashID []byte, hv []byte, rawSig []byte) bool {
	isRaw, ok := fndsaValidateHashID(hashID)
	if !ok {
		return false
	}
	return vk.verifyInner(domainCtx, hashID, isRaw, hv, rawSig)
}

// VerifyFNDSA512 decodes rawPub and verifies rawSig over raw message msg with domainCtx
// using HASH_ID_RAW ([0x00]).
func VerifyFNDSA512(rawPub, msg, rawSig []byte, domainCtx string) bool {
	if len(domainCtx) > 255 {
		return false
	}
	var vk FNDSA512VerifyingKey
	if err := parseFNDSA512PublicKeyInto(&vk, rawPub); err != nil {
		return false
	}
	var ctxBuf [255]byte
	n := copy(ctxBuf[:], domainCtx)
	return vk.verifyInner(ctxBuf[:n], nil, true, msg, rawSig)
}
