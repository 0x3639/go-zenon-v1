package crypto

import (
	"crypto/pbkdf2"
	"crypto/sha512"
)

// PBKDF2SHA512 derives a key of keyLen bytes from password and salt using
// RFC 8018 PBKDF2 with HMAC-SHA512 and iter iterations via stdlib crypto/pbkdf2.
// Returns nil when iter <= 0, keyLen <= 0, or keyLen exceeds the RFC limit.
func PBKDF2SHA512(password, salt []byte, iter, keyLen int) []byte {
	if iter <= 0 || keyLen <= 0 {
		return nil
	}
	dk, err := pbkdf2.Key(sha512.New, string(password), salt, iter, keyLen)
	if err != nil {
		return nil
	}
	return dk
}
