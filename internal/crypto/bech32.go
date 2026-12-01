package crypto

import (
	"errors"
	"strings"
)

const (
	// Bech32Charset is the BIP-173/BIP-350 32-character alphabet.
	Bech32Charset = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
	// Bech32Const is the BIP-173 Bech32 checksum constant.
	Bech32Const uint32 = 1
	// Bech32mConst is the BIP-350 Bech32m checksum constant.
	Bech32mConst uint32 = 0x2bc830a3
)

var (
	ErrInvalidBech32Length    = errors.New("crypto: invalid bech32 string length")
	ErrInvalidBech32Case      = errors.New("crypto: mixed case in bech32 string")
	ErrInvalidBech32Character = errors.New("crypto: invalid bech32 character")
	ErrInvalidBech32HRP       = errors.New("crypto: invalid bech32 human-readable part")
	ErrInvalidBech32Checksum  = errors.New("crypto: invalid bech32 checksum")
	ErrInvalidBech32Data      = errors.New("crypto: invalid 5-bit bech32 value")
	ErrInvalidBitGroup        = errors.New("crypto: invalid bit conversion parameters or padding")
)

var bech32Gen = [5]uint32{0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3}

var bech32Rev = [128]int8{
	-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
	-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
	-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
	15, -1, 10, 17, 21, 20, 26, 30, 7, 5, -1, -1, -1, -1, -1, -1,
	-1, 29, -1, 24, 13, 25, 9, 8, 23, -1, 18, 22, 31, 27, 19, -1,
	1, 0, 3, 16, 11, 28, 12, 14, 6, 4, 2, -1, -1, -1, -1, -1,
	-1, 29, -1, 24, 13, 25, 9, 8, 23, -1, 18, 22, 31, 27, 19, -1,
	1, 0, 3, 16, 11, 28, 12, 14, 6, 4, 2, -1, -1, -1, -1, -1,
}

func bech32Polymod(hrp string, values []byte) uint32 {
	chk := uint32(1)
	for i := 0; i < len(hrp); i++ {
		chk = bech32PolymodStep(chk) ^ uint32(hrp[i]>>5)
	}
	chk = bech32PolymodStep(chk)
	for i := 0; i < len(hrp); i++ {
		chk = bech32PolymodStep(chk) ^ uint32(hrp[i]&0x1f)
	}
	for _, v := range values {
		chk = bech32PolymodStep(chk) ^ uint32(v)
	}
	return chk
}

func bech32PolymodStep(chk uint32) uint32 {
	b := chk >> 25
	chk = (chk & 0x1ffffff) << 5
	for i := 0; i < 5; i++ {
		if (b>>uint(i))&1 == 1 {
			chk ^= bech32Gen[i]
		}
	}
	return chk
}

func bech32Checksum(hrp string, data5 []byte, checksumConst uint32) [6]byte {
	chk := bech32Polymod(hrp, data5)
	for i := 0; i < 6; i++ {
		chk = bech32PolymodStep(chk)
	}
	chk ^= checksumConst
	var out [6]byte
	for i := 0; i < 6; i++ {
		out[i] = byte((chk >> uint(5*(5-i))) & 0x1f)
	}
	return out
}

// EncodeBech32 encodes hrp and 5-bit data values using BIP-173 Bech32 (const = 1), lowercase.
func EncodeBech32(hrp string, data5 []byte) (string, error) {
	return encodeBech32WithConst(hrp, data5, Bech32Const)
}

// EncodeBech32m encodes hrp and 5-bit data values using BIP-350 Bech32m (const = 0x2bc830a3), lowercase.
func EncodeBech32m(hrp string, data5 []byte) (string, error) {
	return encodeBech32WithConst(hrp, data5, Bech32mConst)
}

func encodeBech32WithConst(hrp string, data5 []byte, checksumConst uint32) (string, error) {
	if len(hrp) < 1 || len(hrp) > 83 {
		return "", ErrInvalidBech32HRP
	}
	if len(hrp)+1+len(data5)+6 > 90 {
		return "", ErrInvalidBech32Length
	}
	lowerHRP := make([]byte, len(hrp))
	for i := 0; i < len(hrp); i++ {
		c := hrp[i]
		if c < 33 || c > 126 {
			return "", ErrInvalidBech32HRP
		}
		if c >= 'A' && c <= 'Z' {
			c += 'a' - 'A'
		}
		lowerHRP[i] = c
	}
	for _, v := range data5 {
		if v >= 32 {
			return "", ErrInvalidBech32Data
		}
	}
	hrpStr := string(lowerHRP)
	cs := bech32Checksum(hrpStr, data5, checksumConst)

	var sb strings.Builder
	sb.Grow(len(hrpStr) + 1 + len(data5) + 6)
	sb.WriteString(hrpStr)
	sb.WriteByte('1')
	for _, v := range data5 {
		sb.WriteByte(Bech32Charset[v])
	}
	for _, v := range cs {
		sb.WriteByte(Bech32Charset[v])
	}
	return sb.String(), nil
}

// DecodeBech32Any decodes a Bech32 or Bech32m string, accepting both BIP-173 (1)
// and BIP-350 (0x2bc830a3) checksum constants for btcutil/bech32 compatibility.
func DecodeBech32Any(str string) (string, []byte, error) {
	hrp, data5, _, err := DecodeBech32WithVersion(str)
	return hrp, data5, err
}

// DecodeBech32WithVersion decodes a Bech32 or Bech32m string and returns the matched
// checksum constant (Bech32Const or Bech32mConst).
func DecodeBech32WithVersion(str string) (string, []byte, uint32, error) {
	if len(str) < 8 || len(str) > 90 {
		return "", nil, 0, ErrInvalidBech32Length
	}
	var hasLower, hasUpper bool
	lower := make([]byte, len(str))
	for i := 0; i < len(str); i++ {
		c := str[i]
		if c < 33 || c > 126 {
			return "", nil, 0, ErrInvalidBech32Character
		}
		if c >= 'a' && c <= 'z' {
			hasLower = true
		} else if c >= 'A' && c <= 'Z' {
			hasUpper = true
			c += 'a' - 'A'
		}
		lower[i] = c
	}
	if hasLower && hasUpper {
		return "", nil, 0, ErrInvalidBech32Case
	}

	lowerStr := string(lower)
	pos := strings.LastIndexByte(lowerStr, '1')
	if pos < 1 || pos+7 > len(lowerStr) {
		return "", nil, 0, ErrInvalidBech32HRP
	}

	hrp := lowerStr[:pos]
	dataPart := lowerStr[pos+1:]
	values := make([]byte, len(dataPart))
	for i := 0; i < len(dataPart); i++ {
		c := dataPart[i]
		if c >= 128 {
			return "", nil, 0, ErrInvalidBech32Character
		}
		v := bech32Rev[c]
		if v < 0 {
			return "", nil, 0, ErrInvalidBech32Character
		}
		values[i] = byte(v)
	}

	pm := bech32Polymod(hrp, values)
	if pm != Bech32Const && pm != Bech32mConst {
		return "", nil, 0, ErrInvalidBech32Checksum
	}

	return hrp, values[:len(values)-6], pm, nil
}

// ConvertBits regroups values from fromBits-bit groups into toBits-bit groups.
// When pad is true, any remaining leftover bits are zero-padded on the right into
// a final output group (matching btcutil/bech32.ConvertBits).
func ConvertBits(data []byte, fromBits, toBits byte, pad bool) ([]byte, error) {
	if fromBits < 1 || fromBits > 8 || toBits < 1 || toBits > 8 {
		return nil, ErrInvalidBitGroup
	}
	maxv := uint32((1 << toBits) - 1)
	outCap := (len(data)*int(fromBits) + int(toBits) - 1) / int(toBits)
	out := make([]byte, 0, outCap)

	var acc uint32
	var bits uint32
	from := uint32(fromBits)
	to := uint32(toBits)

	for _, value := range data {
		if uint32(value)>>from != 0 {
			return nil, ErrInvalidBitGroup
		}
		acc = (acc << from) | uint32(value)
		bits += from
		for bits >= to {
			bits -= to
			out = append(out, byte((acc>>bits)&maxv))
		}
	}

	if pad {
		if bits > 0 {
			out = append(out, byte((acc<<(to-bits))&maxv))
		}
	} else {
		if bits >= from || ((acc<<(to-bits))&maxv) != 0 {
			return nil, ErrInvalidBitGroup
		}
	}

	return out, nil
}

// EncodeBech32Bytes converts 8-bit payload bytes to 5-bit groups (pad=true) and encodes as BIP-173 Bech32.
func EncodeBech32Bytes(hrp string, payload []byte) (string, error) {
	data5, err := ConvertBits(payload, 8, 5, true)
	if err != nil {
		return "", err
	}
	return EncodeBech32(hrp, data5)
}

// DecodeBech32Bytes decodes a Bech32 or Bech32m string and converts 5-bit groups to 8-bit bytes
// using pad=true (matching Zenon Address and ZTS parsing rules).
func DecodeBech32Bytes(str string) (string, []byte, error) {
	hrp, data5, err := DecodeBech32Any(str)
	if err != nil {
		return "", nil, err
	}
	payload, err := ConvertBits(data5, 5, 8, true)
	if err != nil {
		return "", nil, err
	}
	return hrp, payload, nil
}
