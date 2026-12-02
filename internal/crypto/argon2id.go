package crypto

import (
	"encoding/binary"
	"errors"
	"math/bits"
	"sync"
)

const (
	argon2Version    uint32 = 0x13
	argon2TypeID     uint32 = 2
	argon2SyncPoints uint32 = 4
)

var (
	ErrInvalidArgon2Params = errors.New("crypto: invalid argon2id parameters")
)

type argon2Block [128]uint64

// Argon2idKey derives a key using RFC 9106 Argon2id (version 0x13) with empty secret and AD.
// Matches golang.org/x/crypto/argon2.IDKey semantics: H0 hashes the caller's raw memory
// parameter first, and the allocated block count m' is clamped to >= 8*threads afterward.
func Argon2idKey(password, salt []byte, time, memory uint32, threads uint8, keyLen uint32) []byte {
	if time == 0 {
		time = 1
	}
	if threads == 0 {
		threads = 1
	}
	allocMem := memory
	minMem := 8 * uint32(threads)
	if allocMem < minMem {
		allocMem = minMem
	}
	out, err := argon2idCore(password, salt, nil, nil, time, memory, allocMem, threads, keyLen)
	if err != nil {
		return nil
	}
	return out
}

// Argon2id computes RFC 9106 Argon2id (v0x13, type=2) supporting optional secret K and associated data X.
func Argon2id(password, salt, secret, ad []byte, time, memory uint32, threads uint8, keyLen uint32) ([]byte, error) {
	if time < 1 || threads < 1 || keyLen < 4 {
		return nil, ErrInvalidArgon2Params
	}
	p := uint32(threads)
	if memory < 8*p {
		return nil, ErrInvalidArgon2Params
	}
	return argon2idCore(password, salt, secret, ad, time, memory, memory, threads, keyLen)
}

func argon2idCore(password, salt, secret, ad []byte, time, h0Memory, allocMemory uint32, threads uint8, keyLen uint32) ([]byte, error) {
	if time < 1 || threads < 1 || keyLen < 4 {
		return nil, ErrInvalidArgon2Params
	}
	p := uint32(threads)

	// Per RFC 9106: hash raw caller memory into H0 first, then clamp allocated m' >= 8*p.
	h0 := argon2InitialHash(password, salt, secret, ad, time, h0Memory, p, keyLen)
	defer clear(h0[:])

	// m' = 4 * p * floor(allocMemory / (4 * p)), clamped to >= 8*p.
	lanes4 := argon2SyncPoints * p
	mPrime := (allocMemory / lanes4) * lanes4
	if mPrime < 2*lanes4 {
		mPrime = 2 * lanes4
	}
	q := mPrime / p
	segmentLen := q / argon2SyncPoints

	mem := make([]argon2Block, mPrime)
	defer clear(mem)

	// Initialize first two blocks of each lane: B[i][0] and B[i][1]
	var h0Input [72]byte
	copy(h0Input[0:64], h0[:])
	for lane := uint32(0); lane < p; lane++ {
		binary.LittleEndian.PutUint32(h0Input[64:68], 0)
		binary.LittleEndian.PutUint32(h0Input[68:72], lane)
		b0 := argon2HPrime(1024, h0Input[:])
		argon2LoadBlock(&mem[lane*q], b0)

		binary.LittleEndian.PutUint32(h0Input[64:68], 1)
		b1 := argon2HPrime(1024, h0Input[:])
		argon2LoadBlock(&mem[lane*q+1], b1)
	}
	clear(h0Input[:])

	// Fill memory slice-by-slice across all passes; lanes run in parallel per slice.
	for pass := uint32(0); pass < time; pass++ {
		for slice := uint32(0); slice < argon2SyncPoints; slice++ {
			if p == 1 {
				argon2FillSegment(mem, pass, 0, slice, time, mPrime, q, segmentLen, p)
			} else {
				var wg sync.WaitGroup
				wg.Add(int(p))
				for lane := uint32(0); lane < p; lane++ {
					go func(l uint32) {
						defer wg.Done()
						argon2FillSegment(mem, pass, l, slice, time, mPrime, q, segmentLen, p)
					}(lane)
				}
				wg.Wait()
			}
		}
	}

	// Finalize: XOR last block of every lane and hash with H'(keyLen, C)
	var finalBlk argon2Block
	for lane := uint32(0); lane < p; lane++ {
		last := &mem[lane*q+q-1]
		for i := 0; i < 128; i++ {
			finalBlk[i] ^= last[i]
		}
	}
	var finalBytes [1024]byte
	for i := 0; i < 128; i++ {
		binary.LittleEndian.PutUint64(finalBytes[8*i:8*i+8], finalBlk[i])
	}
	defer clear(finalBytes[:])

	return argon2HPrime(keyLen, finalBytes[:]), nil
}

func argon2InitialHash(password, salt, secret, ad []byte, time, memory, threads, keyLen uint32) [64]byte {
	d, _ := NewBlake2b(64)
	var u32 [4]byte
	writeU32 := func(v uint32) {
		binary.LittleEndian.PutUint32(u32[:], v)
		_, _ = d.Write(u32[:])
	}
	writeBytes := func(b []byte) {
		writeU32(uint32(len(b)))
		if len(b) > 0 {
			_, _ = d.Write(b)
		}
	}

	writeU32(threads)
	writeU32(keyLen)
	writeU32(memory)
	writeU32(time)
	writeU32(argon2Version)
	writeU32(argon2TypeID)
	writeBytes(password)
	writeBytes(salt)
	writeBytes(secret)
	writeBytes(ad)

	var out [64]byte
	d.SumBytes(out[:0])
	return out
}

func argon2HPrime(outLen uint32, input []byte) []byte {
	var lenBuf [4]byte
	binary.LittleEndian.PutUint32(lenBuf[:], outLen)

	if outLen <= 64 {
		res, _ := Blake2bSum(int(outLen), lenBuf[:], input)
		return res
	}

	r := (outLen+31)/32 - 2
	out := make([]byte, outLen)

	v := Blake2b512(lenBuf[:], input)
	copy(out[0:32], v[0:32])
	for i := uint32(1); i < r; i++ {
		v = Blake2b512(v[:])
		copy(out[i*32:(i+1)*32], v[0:32])
	}

	rem := int(outLen - 32*r)
	last, _ := Blake2bSum(rem, v[:])
	copy(out[r*32:], last)
	return out
}

func argon2LoadBlock(dst *argon2Block, src []byte) {
	for i := 0; i < 128; i++ {
		dst[i] = binary.LittleEndian.Uint64(src[8*i : 8*i+8])
	}
}

func argon2FillSegment(mem []argon2Block, pass, lane, slice, time, mPrime, q, segmentLen, p uint32) {
	dataIndependent := pass == 0 && slice < 2

	var zeroBlk, inputBlk, addrBlk, tmpBlk argon2Block
	nextAddresses := func() {
		inputBlk[6]++
		argon2Compress(&tmpBlk, &zeroBlk, &inputBlk, false)
		argon2Compress(&addrBlk, &zeroBlk, &tmpBlk, false)
	}

	if dataIndependent {
		inputBlk[0] = uint64(pass)
		inputBlk[1] = uint64(lane)
		inputBlk[2] = uint64(slice)
		inputBlk[3] = uint64(mPrime)
		inputBlk[4] = uint64(time)
		inputBlk[5] = uint64(argon2TypeID)
		if pass == 0 && slice == 0 {
			nextAddresses()
		}
	}

	startIdx := uint32(0)
	if pass == 0 && slice == 0 {
		startIdx = 2
	}

	currOffset := lane*q + slice*segmentLen + startIdx
	prevOffset := currOffset - 1
	if slice == 0 && startIdx == 0 {
		prevOffset = lane*q + q - 1
	}

	for index := startIdx; index < segmentLen; index++ {
		var pseudoRand uint64
		if dataIndependent {
			if index%128 == 0 {
				nextAddresses()
			}
			pseudoRand = addrBlk[index%128]
		} else {
			pseudoRand = mem[prevOffset][0]
		}

		j1 := uint32(pseudoRand)
		j2 := uint32(pseudoRand >> 32)
		refLane := j2 % p
		if pass == 0 && slice == 0 {
			refLane = lane
		}

		refIndex := argon2IndexAlpha(pass, slice, index, segmentLen, q, j1, refLane == lane)
		refOffset := refLane*q + refIndex
		argon2Compress(&mem[currOffset], &mem[prevOffset], &mem[refOffset], pass > 0)

		prevOffset = currOffset
		currOffset++
	}
}

func argon2IndexAlpha(pass, slice, index, segmentLen, q, j1 uint32, sameLane bool) uint32 {
	var refAreaSize uint32
	if pass == 0 {
		if slice == 0 {
			refAreaSize = index - 1
		} else if sameLane {
			refAreaSize = slice*segmentLen + index - 1
		} else {
			refAreaSize = slice * segmentLen
			if index == 0 {
				refAreaSize--
			}
		}
	} else {
		if sameLane {
			refAreaSize = q - segmentLen + index - 1
		} else {
			refAreaSize = q - segmentLen
			if index == 0 {
				refAreaSize--
			}
		}
	}

	x := (uint64(j1) * uint64(j1)) >> 32
	y := (uint64(refAreaSize) * x) >> 32
	relPos := uint64(refAreaSize) - 1 - y

	var startPos uint32
	if pass != 0 && slice != argon2SyncPoints-1 {
		startPos = (slice + 1) * segmentLen
	}
	return uint32((uint64(startPos) + relPos) % uint64(q))
}

func argon2GB(a, b, c, d *uint64) {
	*a += *b + 2*uint64(uint32(*a))*uint64(uint32(*b))
	*d = bits.RotateLeft64(*d^*a, -32)
	*c += *d + 2*uint64(uint32(*c))*uint64(uint32(*d))
	*b = bits.RotateLeft64(*b^*c, -24)
	*a += *b + 2*uint64(uint32(*a))*uint64(uint32(*b))
	*d = bits.RotateLeft64(*d^*a, -16)
	*c += *d + 2*uint64(uint32(*c))*uint64(uint32(*d))
	*b = bits.RotateLeft64(*b^*c, -63)
}

func argon2PermP(
	v0, v1, v2, v3, v4, v5, v6, v7,
	v8, v9, v10, v11, v12, v13, v14, v15 *uint64,
) {
	argon2GB(v0, v4, v8, v12)
	argon2GB(v1, v5, v9, v13)
	argon2GB(v2, v6, v10, v14)
	argon2GB(v3, v7, v11, v15)
	argon2GB(v0, v5, v10, v15)
	argon2GB(v1, v6, v11, v12)
	argon2GB(v2, v7, v8, v13)
	argon2GB(v3, v4, v9, v14)
}

func argon2Compress(dst, x, y *argon2Block, xorDst bool) {
	var r argon2Block
	for i := 0; i < 128; i++ {
		r[i] = x[i] ^ y[i]
	}
	z := r

	for row := 0; row < 8; row++ {
		off := row * 16
		argon2PermP(
			&z[off+0], &z[off+1], &z[off+2], &z[off+3],
			&z[off+4], &z[off+5], &z[off+6], &z[off+7],
			&z[off+8], &z[off+9], &z[off+10], &z[off+11],
			&z[off+12], &z[off+13], &z[off+14], &z[off+15],
		)
	}

	for col := 0; col < 8; col++ {
		c := col * 2
		argon2PermP(
			&z[0+c], &z[1+c], &z[16+c], &z[17+c],
			&z[32+c], &z[33+c], &z[48+c], &z[49+c],
			&z[64+c], &z[65+c], &z[80+c], &z[81+c],
			&z[96+c], &z[97+c], &z[112+c], &z[113+c],
		)
	}

	if xorDst {
		for i := 0; i < 128; i++ {
			dst[i] ^= z[i] ^ r[i]
		}
	} else {
		for i := 0; i < 128; i++ {
			dst[i] = z[i] ^ r[i]
		}
	}
}
