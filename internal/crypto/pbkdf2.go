package crypto

import (
	"crypto/hmac"
	"crypto/sha512"
	"encoding/binary"
)

// PBKDF2SHA512 derives a key of keyLen bytes from password and salt using
// RFC 2898 PBKDF2 with HMAC-SHA512 and iter iterations.
func PBKDF2SHA512(password, salt []byte, iter, keyLen int) []byte {
	if iter <= 0 || keyLen <= 0 {
		return nil
	}
	const hashLen = sha512.Size
	numBlocks := (keyLen + hashLen - 1) / hashLen

	prf := hmac.New(sha512.New, password)
	dk := make([]byte, 0, numBlocks*hashLen)
	var blockIdx [4]byte
	var u [hashLen]byte
	var t [hashLen]byte

	for block := 1; block <= numBlocks; block++ {
		prf.Reset()
		_, _ = prf.Write(salt)
		binary.BigEndian.PutUint32(blockIdx[:], uint32(block))
		_, _ = prf.Write(blockIdx[:])
		prf.Sum(u[:0])
		t = u

		for n := 2; n <= iter; n++ {
			prf.Reset()
			_, _ = prf.Write(u[:])
			prf.Sum(u[:0])
			for i := 0; i < hashLen; i++ {
				t[i] ^= u[i]
			}
		}
		dk = append(dk, t[:]...)
	}
	return dk[:keyLen]
}
