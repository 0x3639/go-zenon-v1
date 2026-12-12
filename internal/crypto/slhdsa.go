package crypto

import (
	"bytes"
	"crypto/sha3"
	"crypto/subtle"
	"encoding/binary"
	"errors"
)

// NIST FIPS 205 SLH-DSA-SHAKE-128s parameter set (Table 2, §11.1).
const (
	SLHDSA128sN          = 16
	SLHDSA128sH          = 63
	SLHDSA128sD          = 7
	SLHDSA128sHPrime     = 9  // h / d = 63 / 7
	SLHDSA128sA          = 12 // FORS tree height
	SLHDSA128sK          = 14 // FORS tree count
	SLHDSA128sW          = 16 // lg_w = 4
	SLHDSA128sLen1       = 32 // 2 * n
	SLHDSA128sLen2       = 3
	SLHDSA128sLen        = 35 // len_1 + len_2
	SLHDSA128sMsgDigestM = 30 // ceil(14*12/8) + ceil(54/8) + ceil(9/8) = 21 + 7 + 2

	SLHDSA128sSeedSize    = 3 * SLHDSA128sN // 48 bytes: SK.seed[16] || SK.prf[16] || PK.seed[16]
	SLHDSA128sPubKeySize  = 2 * SLHDSA128sN // 32 bytes: PK.seed[16] || PK.root[16]
	SLHDSA128sPrivKeySize = 4 * SLHDSA128sN // 64 bytes: SK.seed[16] || SK.prf[16] || PK.seed[16] || PK.root[16]
	SLHDSA128sSigSize     = SLHDSA128sN +
		SLHDSA128sK*(1+SLHDSA128sA)*SLHDSA128sN +
		SLHDSA128sD*(SLHDSA128sLen+SLHDSA128sHPrime)*SLHDSA128sN // 16 + 2912 + 4928 = 7,856 bytes

	slhForsBytes = SLHDSA128sK * (1 + SLHDSA128sA) * SLHDSA128sN       // 2,912
	slhXMSSBytes = (SLHDSA128sLen + SLHDSA128sHPrime) * SLHDSA128sN    // 704
	slhHTBytes   = SLHDSA128sD * slhXMSSBytes                          // 4,928
)

// FIPS 205 Table 1 ADRS types (uncompressed 32-byte SHAKE ADRS, §4.2).
const (
	slhAdrsWOTSHash  uint32 = 0
	slhAdrsWOTSPK    uint32 = 1
	slhAdrsTree      uint32 = 2
	slhAdrsFORSTree  uint32 = 3
	slhAdrsFORSRoots uint32 = 4
	slhAdrsWOTSPRF   uint32 = 5
	slhAdrsFORSPRF   uint32 = 6
)

var (
	ErrInvalidSLHDSA128sSeed       = errors.New("crypto: invalid SLH-DSA-SHAKE-128s 48-byte seed")
	ErrInvalidSLHDSA128sPublicKey  = errors.New("crypto: invalid SLH-DSA-SHAKE-128s 32-byte public key")
	ErrInvalidSLHDSA128sPrivateKey = errors.New("crypto: invalid SLH-DSA-SHAKE-128s 64-byte private key")
	ErrInvalidSLHDSA128sSignature  = errors.New("crypto: invalid SLH-DSA-SHAKE-128s 7856-byte signature")
	ErrInvalidSLHDSA128sContextLen = errors.New("crypto: SLH-DSA-SHAKE-128s context exceeds 255 bytes")
)

const domainSLHDSA128sKeygenV1 = "zenon-slhdsa128s-keygen:v1"

// DeriveSLHDSA128sKeygenSeed expands a 32-byte SLIP-0010 leaf key into the
// 48-byte FIPS 205 (SK.seed, SK.prf, PK.seed) seed via SHAKE256 (ZNN-IMP-PQ-V1 §4.1).
func DeriveSLHDSA128sKeygenSeed(leafKey [32]byte) [SLHDSA128sSeedSize]byte {
	sh := sha3.NewSHAKE256()
	_, _ = sh.Write([]byte(domainSLHDSA128sKeygenV1))
	_, _ = sh.Write(leafKey[:])
	var out [SLHDSA128sSeedSize]byte
	_, _ = sh.Read(out[:])
	return out
}

// SLHDSA128sKeyPairFromSeed implements FIPS 205 Algorithm 21 (slh_keygen_internal)
// for SLH-DSA-SHAKE-128s from a 48-byte seed (SK.seed[16] || SK.prf[16] || PK.seed[16]).
func SLHDSA128sKeyPairFromSeed(seed []byte) ([SLHDSA128sPubKeySize]byte, [SLHDSA128sPrivKeySize]byte, error) {
	var pub [SLHDSA128sPubKeySize]byte
	var priv [SLHDSA128sPrivKeySize]byte
	if len(seed) != SLHDSA128sSeedSize {
		return pub, priv, ErrInvalidSLHDSA128sSeed
	}
	skSeed := seed[0:16]
	skPRF := seed[16:32]
	pkSeed := seed[32:48]

	var adrs slhADRS
	adrs.setLayerAddress(SLHDSA128sD - 1)
	root := slhXMSSNode(skSeed, 0, SLHDSA128sHPrime, pkSeed, &adrs)

	copy(pub[0:16], pkSeed)
	copy(pub[16:32], root[:])

	copy(priv[0:16], skSeed)
	copy(priv[16:32], skPRF)
	copy(priv[32:48], pkSeed)
	copy(priv[48:64], root[:])
	return pub, priv, nil
}

// SignSLHDSA128sDeterministic implements pure FIPS 205 Algorithm 22 (slh_sign)
// in deterministic mode (addrnd = PK.seed), constructing M' = [0x00] || [len(ctx)] || ctx || msg.
func SignSLHDSA128sDeterministic(rawPriv, msg []byte, domainCtx string) ([SLHDSA128sSigSize]byte, error) {
	var sig [SLHDSA128sSigSize]byte
	if len(rawPriv) != SLHDSA128sPrivKeySize {
		return sig, ErrInvalidSLHDSA128sPrivateKey
	}
	if len(domainCtx) > 255 {
		return sig, ErrInvalidSLHDSA128sContextLen
	}
	// Verify that rawPriv's embedded PK.root matches SK.seed and PK.seed to fail closed
	// on corrupted secret-key blobs (optional fast check avoided on hot path? No, SLH-DSA
	// signing already computes the top XMSS tree path, where the top root MUST equal PK.root!).
	var optRand [SLHDSA128sN]byte
	copy(optRand[:], rawPriv[32:48]) // deterministic FIPS 205: opt_rand = PK.seed
	return signSLHDSA128sWithRand(rawPriv, msg, []byte(domainCtx), optRand)
}

// SignSLHDSA128sHedged implements pure FIPS 205 Algorithm 22 (slh_sign) with caller-supplied
// 16-byte addrnd randomness (passing PK.seed reproduces deterministic signing).
func SignSLHDSA128sHedged(rawPriv, msg []byte, domainCtx string, addrnd [SLHDSA128sN]byte) ([SLHDSA128sSigSize]byte, error) {
	var sig [SLHDSA128sSigSize]byte
	if len(rawPriv) != SLHDSA128sPrivKeySize {
		return sig, ErrInvalidSLHDSA128sPrivateKey
	}
	if len(domainCtx) > 255 {
		return sig, ErrInvalidSLHDSA128sContextLen
	}
	return signSLHDSA128sWithRand(rawPriv, msg, []byte(domainCtx), addrnd)
}

// VerifySLHDSA128s implements pure FIPS 205 Algorithm 24 (slh_verify) for SLH-DSA-SHAKE-128s,
// constructing M' = [0x00] || [len(ctx)] || ctx || msg. Never panics and uses 0 floating-point ops.
func VerifySLHDSA128s(rawPub, msg, rawSig []byte, domainCtx string) bool {
	if len(rawPub) != SLHDSA128sPubKeySize || len(rawSig) != SLHDSA128sSigSize || len(domainCtx) > 255 {
		return false
	}
	return verifySLHDSA128sPure(rawPub, msg, []byte(domainCtx), rawSig)
}

type slhADRS [32]byte

func (a *slhADRS) setLayerAddress(l uint32) {
	binary.BigEndian.PutUint32(a[0:4], l)
}

func (a *slhADRS) setTreeAddress(t uint64) {
	clear(a[4:8])
	binary.BigEndian.PutUint64(a[8:16], t)
}

func (a *slhADRS) setTypeAndClear(typ uint32) {
	binary.BigEndian.PutUint32(a[16:20], typ)
	clear(a[20:32])
}

func (a *slhADRS) setKeyPairAddress(i uint32) {
	binary.BigEndian.PutUint32(a[20:24], i)
}

func (a *slhADRS) getKeyPairAddress() uint32 {
	return binary.BigEndian.Uint32(a[20:24])
}

func (a *slhADRS) setChainAddress(i uint32) {
	binary.BigEndian.PutUint32(a[24:28], i)
}

func (a *slhADRS) setTreeHeight(i uint32) {
	binary.BigEndian.PutUint32(a[24:28], i)
}

func (a *slhADRS) setHashAddress(i uint32) {
	binary.BigEndian.PutUint32(a[28:32], i)
}

func (a *slhADRS) setTreeIndex(i uint32) {
	binary.BigEndian.PutUint32(a[28:32], i)
}

func (a *slhADRS) getTreeIndex() uint32 {
	return binary.BigEndian.Uint32(a[28:32])
}

// FIPS 205 §11.1 SHAKE256 tweakable hash & PRF primitives.

func slhPRF(pkSeed, skSeed []byte, adrs *slhADRS) [SLHDSA128sN]byte {
	sh := sha3.NewSHAKE256()
	_, _ = sh.Write(pkSeed)
	_, _ = sh.Write(adrs[:])
	_, _ = sh.Write(skSeed)
	var out [SLHDSA128sN]byte
	_, _ = sh.Read(out[:])
	return out
}

func slhPRFMsgPure(skPRF, optRand, ctx, msg []byte) [SLHDSA128sN]byte {
	sh := sha3.NewSHAKE256()
	_, _ = sh.Write(skPRF)
	_, _ = sh.Write(optRand)
	var hdr [2]byte
	hdr[0] = 0x00 // pure SLH-DSA domain tag
	hdr[1] = byte(len(ctx))
	_, _ = sh.Write(hdr[:])
	_, _ = sh.Write(ctx)
	_, _ = sh.Write(msg)
	var out [SLHDSA128sN]byte
	_, _ = sh.Read(out[:])
	return out
}

func slhHMsgPure(r, pkSeed, pkRoot, ctx, msg []byte) [SLHDSA128sMsgDigestM]byte {
	sh := sha3.NewSHAKE256()
	_, _ = sh.Write(r)
	_, _ = sh.Write(pkSeed)
	_, _ = sh.Write(pkRoot)
	var hdr [2]byte
	hdr[0] = 0x00 // pure SLH-DSA domain tag
	hdr[1] = byte(len(ctx))
	_, _ = sh.Write(hdr[:])
	_, _ = sh.Write(ctx)
	_, _ = sh.Write(msg)
	var out [SLHDSA128sMsgDigestM]byte
	_, _ = sh.Read(out[:])
	return out
}

func slhF(pkSeed []byte, adrs *slhADRS, m1 []byte) [SLHDSA128sN]byte {
	sh := sha3.NewSHAKE256()
	_, _ = sh.Write(pkSeed)
	_, _ = sh.Write(adrs[:])
	_, _ = sh.Write(m1)
	var out [SLHDSA128sN]byte
	_, _ = sh.Read(out[:])
	return out
}

func slhH(pkSeed []byte, adrs *slhADRS, left, right []byte) [SLHDSA128sN]byte {
	sh := sha3.NewSHAKE256()
	_, _ = sh.Write(pkSeed)
	_, _ = sh.Write(adrs[:])
	_, _ = sh.Write(left)
	_, _ = sh.Write(right)
	var out [SLHDSA128sN]byte
	_, _ = sh.Read(out[:])
	return out
}

func slhTl(pkSeed []byte, adrs *slhADRS, ml []byte) [SLHDSA128sN]byte {
	sh := sha3.NewSHAKE256()
	_, _ = sh.Write(pkSeed)
	_, _ = sh.Write(adrs[:])
	_, _ = sh.Write(ml)
	var out [SLHDSA128sN]byte
	_, _ = sh.Read(out[:])
	return out
}

// slhWOTSBaseW decomposes a 16-byte message M into 35 base-16 digits (32 message nibbles + 3 checksum nibbles).
func slhWOTSBaseW(m []byte) [SLHDSA128sLen]uint32 {
	var out [SLHDSA128sLen]uint32
	var csum uint32
	for i := 0; i < SLHDSA128sN; i++ {
		hi := uint32(m[i] >> 4)
		lo := uint32(m[i] & 0x0f)
		out[2*i] = hi
		out[2*i+1] = lo
		csum += (SLHDSA128sW - 1 - hi) + (SLHDSA128sW - 1 - lo)
	}
	// len_2 = 3, lg_w = 4 => shift left by (8 - ((3*4)%8))%8 = 4 bits into 2 big-endian bytes.
	csumShifted := csum << 4
	var csumBytes [2]byte
	binary.BigEndian.PutUint16(csumBytes[:], uint16(csumShifted))
	out[32] = uint32(csumBytes[0] >> 4)
	out[33] = uint32(csumBytes[0] & 0x0f)
	out[34] = uint32(csumBytes[1] >> 4)
	return out
}

// slhFORSIndices extracts k=14 base-2^12 indices from the 21-byte FORS message digest md (FIPS 205 Alg 4).
func slhFORSIndices(md []byte) [SLHDSA128sK]uint32 {
	var out [SLHDSA128sK]uint32
	inIdx := 0
	bitsAcc := uint32(0)
	total := uint32(0)
	for i := 0; i < SLHDSA128sK; i++ {
		for bitsAcc < SLHDSA128sA {
			total = (total << 8) | uint32(md[inIdx])
			inIdx++
			bitsAcc += 8
		}
		bitsAcc -= SLHDSA128sA
		out[i] = (total >> bitsAcc) & ((1 << SLHDSA128sA) - 1)
	}
	return out
}

// FIPS 205 Algorithm 5: chain(X, i, s, PK.seed, ADRS).
func slhChain(x []byte, start, steps uint32, pkSeed []byte, adrs *slhADRS) [SLHDSA128sN]byte {
	var tmp [SLHDSA128sN]byte
	copy(tmp[:], x)
	for j := start; j < start+steps; j++ {
		adrs.setHashAddress(j)
		tmp = slhF(pkSeed, adrs, tmp[:])
	}
	return tmp
}

// FIPS 205 Algorithm 6: wots_pkGen(SK.seed, PK.seed, ADRS).
func slhWOTSPKGen(skSeed, pkSeed []byte, adrs *slhADRS) [SLHDSA128sN]byte {
	skADRS := *adrs
	skADRS.setTypeAndClear(slhAdrsWOTSPRF)
	skADRS.setKeyPairAddress(adrs.getKeyPairAddress())

	var tmp [SLHDSA128sLen * SLHDSA128sN]byte
	for i := uint32(0); i < SLHDSA128sLen; i++ {
		skADRS.setChainAddress(i)
		sk := slhPRF(pkSeed, skSeed, &skADRS)
		adrs.setChainAddress(i)
		end := slhChain(sk[:], 0, SLHDSA128sW-1, pkSeed, adrs)
		copy(tmp[i*SLHDSA128sN:(i+1)*SLHDSA128sN], end[:])
	}
	wotspkADRS := *adrs
	wotspkADRS.setTypeAndClear(slhAdrsWOTSPK)
	wotspkADRS.setKeyPairAddress(adrs.getKeyPairAddress())
	return slhTl(pkSeed, &wotspkADRS, tmp[:])
}

// FIPS 205 Algorithm 7: wots_sign(M, SK.seed, PK.seed, ADRS).
func slhWOTSSign(m, skSeed, pkSeed []byte, adrs *slhADRS, dst []byte) {
	msg := slhWOTSBaseW(m)
	skADRS := *adrs
	skADRS.setTypeAndClear(slhAdrsWOTSPRF)
	skADRS.setKeyPairAddress(adrs.getKeyPairAddress())

	for i := uint32(0); i < SLHDSA128sLen; i++ {
		skADRS.setChainAddress(i)
		sk := slhPRF(pkSeed, skSeed, &skADRS)
		adrs.setChainAddress(i)
		sigElem := slhChain(sk[:], 0, msg[i], pkSeed, adrs)
		copy(dst[i*SLHDSA128sN:(i+1)*SLHDSA128sN], sigElem[:])
	}
}

// FIPS 205 Algorithm 8: wots_pkFromSig(sig, M, PK.seed, ADRS).
func slhWOTSPKFromSig(sig, m, pkSeed []byte, adrs *slhADRS) [SLHDSA128sN]byte {
	msg := slhWOTSBaseW(m)
	var tmp [SLHDSA128sLen * SLHDSA128sN]byte
	for i := uint32(0); i < SLHDSA128sLen; i++ {
		adrs.setChainAddress(i)
		sigElem := sig[i*SLHDSA128sN : (i+1)*SLHDSA128sN]
		end := slhChain(sigElem, msg[i], SLHDSA128sW-1-msg[i], pkSeed, adrs)
		copy(tmp[i*SLHDSA128sN:(i+1)*SLHDSA128sN], end[:])
	}
	wotspkADRS := *adrs
	wotspkADRS.setTypeAndClear(slhAdrsWOTSPK)
	wotspkADRS.setKeyPairAddress(adrs.getKeyPairAddress())
	return slhTl(pkSeed, &wotspkADRS, tmp[:])
}

// FIPS 205 Algorithm 9: xmss_node(SK.seed, i, z, PK.seed, ADRS).
func slhXMSSNode(skSeed []byte, i, z uint32, pkSeed []byte, adrs *slhADRS) [SLHDSA128sN]byte {
	if z == 0 {
		adrs.setTypeAndClear(slhAdrsWOTSHash)
		adrs.setKeyPairAddress(i)
		return slhWOTSPKGen(skSeed, pkSeed, adrs)
	}
	lnode := slhXMSSNode(skSeed, 2*i, z-1, pkSeed, adrs)
	rnode := slhXMSSNode(skSeed, 2*i+1, z-1, pkSeed, adrs)
	adrs.setTypeAndClear(slhAdrsTree)
	adrs.setTreeHeight(z)
	adrs.setTreeIndex(i)
	return slhH(pkSeed, adrs, lnode[:], rnode[:])
}

// slhXMSSSignAndRoot implements FIPS 205 Algorithm 10 (xmss_sign) AND returns the
// layer root in a single tree pass (avoiding redundant 2x WOTS recomputation).
func slhXMSSSignAndRoot(m, skSeed []byte, idx uint32, pkSeed []byte, adrs *slhADRS, dst []byte) [SLHDSA128sN]byte {
	const numLeaves = 1 << SLHDSA128sHPrime // 512
	var nodes [numLeaves][SLHDSA128sN]byte
	for leaf := uint32(0); leaf < numLeaves; leaf++ {
		adrs.setTypeAndClear(slhAdrsWOTSHash)
		adrs.setKeyPairAddress(leaf)
		nodes[leaf] = slhWOTSPKGen(skSeed, pkSeed, adrs)
	}

	// Write WOTS+ signature at leaf idx.
	adrs.setTypeAndClear(slhAdrsWOTSHash)
	adrs.setKeyPairAddress(idx)
	slhWOTSSign(m, skSeed, pkSeed, adrs, dst[0:SLHDSA128sLen*SLHDSA128sN])

	authBase := uint32(SLHDSA128sLen * SLHDSA128sN)
	width := uint32(numLeaves)
	curIdx := idx
	for h := uint32(1); h <= SLHDSA128sHPrime; h++ {
		sib := curIdx ^ 1
		copy(dst[authBase+(h-1)*SLHDSA128sN:authBase+h*SLHDSA128sN], nodes[sib][:])

		width >>= 1
		adrs.setTypeAndClear(slhAdrsTree)
		adrs.setTreeHeight(h)
		for p := uint32(0); p < width; p++ {
			adrs.setTreeIndex(p)
			nodes[p] = slhH(pkSeed, adrs, nodes[2*p][:], nodes[2*p+1][:])
		}
		curIdx >>= 1
	}
	return nodes[0]
}

// FIPS 205 Algorithm 11: xmss_pkFromSig(idx, SIG_XMSS, M, PK.seed, ADRS).
func slhXMSSPKFromSig(idx uint32, sigXMSS, m, pkSeed []byte, adrs *slhADRS) [SLHDSA128sN]byte {
	adrs.setTypeAndClear(slhAdrsWOTSHash)
	adrs.setKeyPairAddress(idx)
	node := slhWOTSPKFromSig(sigXMSS[0:SLHDSA128sLen*SLHDSA128sN], m, pkSeed, adrs)

	authBase := uint32(SLHDSA128sLen * SLHDSA128sN)
	adrs.setTypeAndClear(slhAdrsTree)
	adrs.setTreeIndex(idx)
	for k := uint32(0); k < SLHDSA128sHPrime; k++ {
		adrs.setTreeHeight(k + 1)
		authK := sigXMSS[authBase+k*SLHDSA128sN : authBase+(k+1)*SLHDSA128sN]
		adrs.setTreeIndex(adrs.getTreeIndex() >> 1)
		if ((idx >> k) & 1) == 0 {
			node = slhH(pkSeed, adrs, node[:], authK)
		} else {
			node = slhH(pkSeed, adrs, authK, node[:])
		}
	}
	return node
}

// FIPS 205 Algorithm 14: fors_skGen(SK.seed, PK.seed, ADRS, idx).
func slhFORSSKGen(skSeed, pkSeed []byte, adrs *slhADRS, idx uint32) [SLHDSA128sN]byte {
	skADRS := *adrs
	skADRS.setTypeAndClear(slhAdrsFORSPRF)
	skADRS.setKeyPairAddress(adrs.getKeyPairAddress())
	skADRS.setTreeHeight(0)
	skADRS.setTreeIndex(idx)
	return slhPRF(pkSeed, skSeed, &skADRS)
}

// slhFORSSignAndPK implements FIPS 205 Algorithm 16 (fors_sign) AND returns PK_FORS
// in one bottom-up pass per FORS tree.
func slhFORSSignAndPK(md, skSeed, pkSeed []byte, adrs *slhADRS, dst []byte) [SLHDSA128sN]byte {
	indices := slhFORSIndices(md)
	const treeLeaves = 1 << SLHDSA128sA // 4096
	var nodes [treeLeaves][SLHDSA128sN]byte
	var roots [SLHDSA128sK * SLHDSA128sN]byte

	for i := uint32(0); i < SLHDSA128sK; i++ {
		treeOffset := i << SLHDSA128sA
		sigOff := i * (1 + SLHDSA128sA) * SLHDSA128sN

		// Secret value for selected leaf.
		selSk := slhFORSSKGen(skSeed, pkSeed, adrs, treeOffset+indices[i])
		copy(dst[sigOff:sigOff+SLHDSA128sN], selSk[:])

		// Build all 4,096 leaves of FORS tree i.
		adrs.setTreeHeight(0)
		for leaf := uint32(0); leaf < treeLeaves; leaf++ {
			sk := slhFORSSKGen(skSeed, pkSeed, adrs, treeOffset+leaf)
			adrs.setTreeIndex(treeOffset + leaf)
			nodes[leaf] = slhF(pkSeed, adrs, sk[:])
		}

		width := uint32(treeLeaves)
		curIdx := indices[i]
		for h := uint32(1); h <= SLHDSA128sA; h++ {
			sib := curIdx ^ 1
			authPos := sigOff + h*SLHDSA128sN
			copy(dst[authPos:authPos+SLHDSA128sN], nodes[sib][:])

			width >>= 1
			levelOffset := i << (SLHDSA128sA - h)
			adrs.setTreeHeight(h)
			for p := uint32(0); p < width; p++ {
				adrs.setTreeIndex(levelOffset + p)
				nodes[p] = slhH(pkSeed, adrs, nodes[2*p][:], nodes[2*p+1][:])
			}
			curIdx >>= 1
		}
		copy(roots[i*SLHDSA128sN:(i+1)*SLHDSA128sN], nodes[0][:])
	}

	forspkADRS := *adrs
	forspkADRS.setTypeAndClear(slhAdrsFORSRoots)
	forspkADRS.setKeyPairAddress(adrs.getKeyPairAddress())
	return slhTl(pkSeed, &forspkADRS, roots[:])
}

// FIPS 205 Algorithm 17: fors_pkFromSig(SIG_FORS, md, PK.seed, ADRS).
func slhFORSPKFromSig(sigFORS, md, pkSeed []byte, adrs *slhADRS) [SLHDSA128sN]byte {
	indices := slhFORSIndices(md)
	var roots [SLHDSA128sK * SLHDSA128sN]byte

	for i := uint32(0); i < SLHDSA128sK; i++ {
		treeOffset := i << SLHDSA128sA
		sigOff := i * (1 + SLHDSA128sA) * SLHDSA128sN
		sk := sigFORS[sigOff : sigOff+SLHDSA128sN]

		adrs.setTreeHeight(0)
		adrs.setTreeIndex(treeOffset + indices[i])
		node := slhF(pkSeed, adrs, sk)

		for j := uint32(0); j < SLHDSA128sA; j++ {
			adrs.setTreeHeight(j + 1)
			authJ := sigFORS[sigOff+(j+1)*SLHDSA128sN : sigOff+(j+2)*SLHDSA128sN]
			adrs.setTreeIndex(adrs.getTreeIndex() >> 1)
			if ((indices[i] >> j) & 1) == 0 {
				node = slhH(pkSeed, adrs, node[:], authJ)
			} else {
				node = slhH(pkSeed, adrs, authJ, node[:])
			}
		}
		copy(roots[i*SLHDSA128sN:(i+1)*SLHDSA128sN], node[:])
	}

	forspkADRS := *adrs
	forspkADRS.setTypeAndClear(slhAdrsFORSRoots)
	forspkADRS.setKeyPairAddress(adrs.getKeyPairAddress())
	return slhTl(pkSeed, &forspkADRS, roots[:])
}

func slhSplitDigest(digest [SLHDSA128sMsgDigestM]byte) (md []byte, idxTree uint64, idxLeaf uint32) {
	md = digest[0:21]
	// tmp_idx_tree is 7 bytes big-endian mod 2^54.
	var treeBuf [8]byte
	copy(treeBuf[1:8], digest[21:28])
	idxTree = binary.BigEndian.Uint64(treeBuf[:]) & ((uint64(1) << 54) - 1)
	// tmp_idx_leaf is 2 bytes big-endian mod 2^9.
	idxLeaf = uint32(binary.BigEndian.Uint16(digest[28:30])) & ((1 << SLHDSA128sHPrime) - 1)
	return md, idxTree, idxLeaf
}

func signSLHDSA128sWithRand(rawPriv, msg, ctx []byte, optRand [SLHDSA128sN]byte) ([SLHDSA128sSigSize]byte, error) {
	var sig [SLHDSA128sSigSize]byte
	skSeed := rawPriv[0:16]
	skPRF := rawPriv[16:32]
	pkSeed := rawPriv[32:48]
	pkRoot := rawPriv[48:64]

	r := slhPRFMsgPure(skPRF, optRand[:], ctx, msg)
	copy(sig[0:16], r[:])

	digest := slhHMsgPure(r[:], pkSeed, pkRoot, ctx, msg)
	md, idxTree, idxLeaf := slhSplitDigest(digest)

	var adrs slhADRS
	adrs.setTreeAddress(idxTree)
	adrs.setTypeAndClear(slhAdrsFORSTree)
	adrs.setKeyPairAddress(idxLeaf)

	pkFORS := slhFORSSignAndPK(md, skSeed, pkSeed, &adrs, sig[16:16+slhForsBytes])

	// Hypertree sign (FIPS 205 Algorithm 12).
	htBase := 16 + slhForsBytes
	var htADRS slhADRS
	htADRS.setTreeAddress(idxTree)
	curNode := slhXMSSSignAndRoot(pkFORS[:], skSeed, idxLeaf, pkSeed, &htADRS, sig[htBase:htBase+slhXMSSBytes])

	for j := uint32(1); j < SLHDSA128sD; j++ {
		idxLeaf = uint32(idxTree & ((1 << SLHDSA128sHPrime) - 1))
		idxTree >>= SLHDSA128sHPrime
		htADRS.setLayerAddress(j)
		htADRS.setTreeAddress(idxTree)
		off := htBase + int(j)*slhXMSSBytes
		curNode = slhXMSSSignAndRoot(curNode[:], skSeed, idxLeaf, pkSeed, &htADRS, sig[off:off+slhXMSSBytes])
	}

	// Fail closed if rawPriv had a mismatched PK.root.
	if !bytes.Equal(curNode[:], pkRoot) {
		clear(sig[:])
		return sig, ErrInvalidSLHDSA128sPrivateKey
	}
	return sig, nil
}

func verifySLHDSA128sPure(rawPub, msg, ctx, rawSig []byte) bool {
	pkSeed := rawPub[0:16]
	pkRoot := rawPub[16:32]

	r := rawSig[0:16]
	sigFORS := rawSig[16 : 16+slhForsBytes]
	sigHT := rawSig[16+slhForsBytes : SLHDSA128sSigSize]

	digest := slhHMsgPure(r, pkSeed, pkRoot, ctx, msg)
	md, idxTree, idxLeaf := slhSplitDigest(digest)

	var adrs slhADRS
	adrs.setTreeAddress(idxTree)
	adrs.setTypeAndClear(slhAdrsFORSTree)
	adrs.setKeyPairAddress(idxLeaf)

	pkFORS := slhFORSPKFromSig(sigFORS, md, pkSeed, &adrs)

	var htADRS slhADRS
	htADRS.setTreeAddress(idxTree)
	node := slhXMSSPKFromSig(idxLeaf, sigHT[0:slhXMSSBytes], pkFORS[:], pkSeed, &htADRS)

	for j := uint32(1); j < SLHDSA128sD; j++ {
		idxLeaf = uint32(idxTree & ((1 << SLHDSA128sHPrime) - 1))
		idxTree >>= SLHDSA128sHPrime
		htADRS.setLayerAddress(j)
		htADRS.setTreeAddress(idxTree)
		off := int(j) * slhXMSSBytes
		node = slhXMSSPKFromSig(idxLeaf, sigHT[off:off+slhXMSSBytes], node[:], pkSeed, &htADRS)
	}

	return subtle.ConstantTimeCompare(node[:], pkRoot) == 1
}
