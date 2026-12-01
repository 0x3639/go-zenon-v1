package proto

import (
	"encoding/binary"
	"errors"
	"math"
)

// WireType represents a Protobuf wire encoding type (3-bit tag suffix).
type WireType int

const (
	WireVarint     WireType = 0
	WireFixed64    WireType = 1
	WireBytes      WireType = 2
	WireStartGroup WireType = 3
	WireEndGroup   WireType = 4
	WireFixed32    WireType = 5
)

// Wire-format bounds and default stack-safe nesting cap.
const (
	MinFieldNumber  int32 = 1
	MaxFieldNumber  int32 = (1 << 29) - 1
	MaxVarintLen    int   = 10
	MaxDefaultDepth int   = 10_000
)

// Protobuf wire decoding sentinel errors.
var (
	ErrTruncated          = errors.New("proto: truncated input")
	ErrVarintOverflow     = errors.New("proto: varint overflow")
	ErrInvalidTag         = errors.New("proto: invalid field tag")
	ErrInvalidWireType    = errors.New("proto: invalid wire type")
	ErrUnexpectedEndGroup = errors.New("proto: unexpected end-group tag")
	ErrMismatchedEndGroup = errors.New("proto: mismatched end-group field number")
	ErrMaxDepthExceeded   = errors.New("proto: maximum nesting depth exceeded")
	ErrInvalidDepthLimit  = errors.New("proto: invalid nesting depth limit")
)

// SizeVarint returns the encoded byte length of v as an unsigned LEB128 varint (1..10).
func SizeVarint(v uint64) int {
	n := 1
	for v >= 0x80 {
		v >>= 7
		n++
	}
	return n
}

// SizeTag returns the encoded byte length of a field tag (num, WireVarint).
func SizeTag(num int32) int {
	return SizeVarint(uint64(num) << 3)
}

// SizeBytes returns the encoded byte length of a length-delimited payload of length n
// (excluding the field tag).
func SizeBytes(n int) int {
	return SizeVarint(uint64(n)) + n
}

// AppendVarint appends v encoded as an unsigned 7-bit LEB128 varint.
func AppendVarint(b []byte, v uint64) []byte {
	for v >= 0x80 {
		b = append(b, byte(v)|0x80)
		v >>= 7
	}
	return append(b, byte(v))
}

// ConsumeVarint decodes an unsigned 7-bit LEB128 varint from b.
// Returns the decoded value and the number of bytes consumed.
func ConsumeVarint(b []byte) (v uint64, n int, err error) {
	if len(b) == 0 {
		return 0, 0, ErrTruncated
	}
	// Fast path for single-byte varints (0..127).
	if b[0] < 0x80 {
		return uint64(b[0]), 1, nil
	}

	limit := len(b)
	if limit > MaxVarintLen {
		limit = MaxVarintLen
	}
	for i := 0; i < limit; i++ {
		c := b[i]
		if i == MaxVarintLen-1 {
			if c >= 0x80 || c > 1 {
				return 0, 0, ErrVarintOverflow
			}
			v |= uint64(c) << 63
			return v, MaxVarintLen, nil
		}
		v |= uint64(c&0x7f) << (uint(i) * 7)
		if c < 0x80 {
			return v, i + 1, nil
		}
	}
	return 0, 0, ErrTruncated
}

// AppendZigZag appends signed v using Protobuf ZigZag varint encoding.
func AppendZigZag(b []byte, v int64) []byte {
	return AppendVarint(b, uint64((v<<1)^(v>>63)))
}

// ConsumeZigZag decodes a ZigZag-encoded signed int64 varint from b.
func ConsumeZigZag(b []byte) (int64, int, error) {
	u, n, err := ConsumeVarint(b)
	if err != nil {
		return 0, 0, err
	}
	return int64((u >> 1) ^ -(u & 1)), n, nil
}

// AppendTag appends a Protobuf field tag (fieldNumber<<3 | wireType).
func AppendTag(b []byte, num int32, typ WireType) []byte {
	return AppendVarint(b, (uint64(num)<<3)|uint64(typ&7))
}

// ConsumeTag decodes and validates a Protobuf field tag from b.
func ConsumeTag(b []byte) (num int32, typ WireType, n int, err error) {
	v, n, err := ConsumeVarint(b)
	if err != nil {
		return 0, 0, 0, err
	}
	if v > math.MaxUint32 {
		return 0, 0, 0, ErrInvalidTag
	}
	num = int32(v >> 3)
	typ = WireType(v & 7)
	if num < MinFieldNumber || num > MaxFieldNumber {
		return 0, 0, 0, ErrInvalidTag
	}
	if typ > WireFixed32 {
		return 0, 0, 0, ErrInvalidWireType
	}
	return num, typ, n, nil
}

// AppendFixed32 appends a 4-byte little-endian uint32 (wire type 5).
func AppendFixed32(b []byte, v uint32) []byte {
	return binary.LittleEndian.AppendUint32(b, v)
}

// ConsumeFixed32 decodes a 4-byte little-endian uint32 (wire type 5).
func ConsumeFixed32(b []byte) (uint32, int, error) {
	if len(b) < 4 {
		return 0, 0, ErrTruncated
	}
	return binary.LittleEndian.Uint32(b[:4]), 4, nil
}

// AppendFixed64 appends an 8-byte little-endian uint64 (wire type 1).
func AppendFixed64(b []byte, v uint64) []byte {
	return binary.LittleEndian.AppendUint64(b, v)
}

// ConsumeFixed64 decodes an 8-byte little-endian uint64 (wire type 1).
func ConsumeFixed64(b []byte) (uint64, int, error) {
	if len(b) < 8 {
		return 0, 0, ErrTruncated
	}
	return binary.LittleEndian.Uint64(b[:8]), 8, nil
}

// AppendBytes appends a length-prefixed byte slice (wire type 2 payload).
func AppendBytes(b []byte, v []byte) []byte {
	b = AppendVarint(b, uint64(len(v)))
	return append(b, v...)
}

// ConsumeBytes decodes a length-prefixed byte slice (wire type 2 payload),
// returning a zero-copy subslice of b and total bytes consumed.
func ConsumeBytes(b []byte) ([]byte, int, error) {
	m, n, err := ConsumeVarint(b)
	if err != nil {
		return nil, 0, err
	}
	if m > uint64(len(b)-n) {
		return nil, 0, ErrTruncated
	}
	end := n + int(m)
	return b[n:end], end, nil
}

// AppendString appends a length-prefixed string (wire type 2 payload).
func AppendString(b []byte, s string) []byte {
	b = AppendVarint(b, uint64(len(s)))
	return append(b, s...)
}

// ConsumeString decodes a length-prefixed string (wire type 2 payload).
func ConsumeString(b []byte) (string, int, error) {
	raw, n, err := ConsumeBytes(b)
	if err != nil {
		return "", 0, err
	}
	return string(raw), n, nil
}

// AppendTagVarint appends tag (num, WireVarint) followed by varint v.
func AppendTagVarint(b []byte, num int32, v uint64) []byte {
	b = AppendTag(b, num, WireVarint)
	return AppendVarint(b, v)
}

// AppendTagFixed32 appends tag (num, WireFixed32) followed by little-endian uint32 v.
func AppendTagFixed32(b []byte, num int32, v uint32) []byte {
	b = AppendTag(b, num, WireFixed32)
	return AppendFixed32(b, v)
}

// AppendTagFixed64 appends tag (num, WireFixed64) followed by little-endian uint64 v.
func AppendTagFixed64(b []byte, num int32, v uint64) []byte {
	b = AppendTag(b, num, WireFixed64)
	return AppendFixed64(b, v)
}

// AppendTagBytes appends tag (num, WireBytes) followed by length-prefixed bytes v.
func AppendTagBytes(b []byte, num int32, v []byte) []byte {
	b = AppendTag(b, num, WireBytes)
	return AppendBytes(b, v)
}

// AppendTagString appends tag (num, WireBytes) followed by length-prefixed string s.
func AppendTagString(b []byte, num int32, s string) []byte {
	b = AppendTag(b, num, WireBytes)
	return AppendString(b, s)
}

// SkipField skips the wire payload of a field whose tag (num, typ) was just
// consumed from the stream, returning the number of payload bytes skipped.
// Nested groups are skipped iteratively with an explicit heap stack up to
// MaxDefaultDepth (10,000) without recursion.
func SkipField(b []byte, num int32, typ WireType) (int, error) {
	return SkipFieldWithLimit(b, num, typ, MaxDefaultDepth)
}

// SkipFieldWithLimit skips a field payload after its tag (num, typ) has been
// consumed, bounding nested group depth to maxDepth using an explicit heap stack.
func SkipFieldWithLimit(b []byte, num int32, typ WireType, maxDepth int) (int, error) {
	if num < MinFieldNumber || num > MaxFieldNumber {
		return 0, ErrInvalidTag
	}
	if maxDepth < 0 {
		return 0, ErrInvalidDepthLimit
	}

	switch typ {
	case WireVarint:
		_, n, err := ConsumeVarint(b)
		return n, err
	case WireFixed64:
		if len(b) < 8 {
			return 0, ErrTruncated
		}
		return 8, nil
	case WireBytes:
		m, n, err := ConsumeVarint(b)
		if err != nil {
			return 0, err
		}
		if m > uint64(len(b)-n) {
			return 0, ErrTruncated
		}
		return n + int(m), nil
	case WireFixed32:
		if len(b) < 4 {
			return 0, ErrTruncated
		}
		return 4, nil
	case WireEndGroup:
		return 0, ErrUnexpectedEndGroup
	case WireStartGroup:
		if maxDepth == 0 {
			return 0, ErrMaxDepthExceeded
		}
		stack := []int32{num}
		pos := 0
		for len(stack) > 0 {
			if pos >= len(b) {
				return 0, ErrTruncated
			}
			fnum, ftyp, tn, err := ConsumeTag(b[pos:])
			if err != nil {
				return 0, err
			}
			pos += tn
			switch ftyp {
			case WireVarint:
				_, vn, err := ConsumeVarint(b[pos:])
				if err != nil {
					return 0, err
				}
				pos += vn
			case WireFixed64:
				if len(b)-pos < 8 {
					return 0, ErrTruncated
				}
				pos += 8
			case WireBytes:
				m, vn, err := ConsumeVarint(b[pos:])
				if err != nil {
					return 0, err
				}
				pos += vn
				if m > uint64(len(b)-pos) {
					return 0, ErrTruncated
				}
				pos += int(m)
			case WireFixed32:
				if len(b)-pos < 4 {
					return 0, ErrTruncated
				}
				pos += 4
			case WireStartGroup:
				if len(stack) >= maxDepth {
					return 0, ErrMaxDepthExceeded
				}
				stack = append(stack, fnum)
			case WireEndGroup:
				top := stack[len(stack)-1]
				if fnum != top {
					return 0, ErrMismatchedEndGroup
				}
				stack = stack[:len(stack)-1]
			default:
				return 0, ErrInvalidWireType
			}
		}
		return pos, nil
	default:
		return 0, ErrInvalidWireType
	}
}

// ValidateMessage iterates through all wire fields of a serialized Protobuf
// message b, verifying every tag, varint, fixed field, length-delimited bound,
// and nested group iteratively up to maxDepth.
func ValidateMessage(b []byte, maxDepth int) error {
	if maxDepth < 0 {
		return ErrInvalidDepthLimit
	}
	pos := 0
	for pos < len(b) {
		num, typ, tn, err := ConsumeTag(b[pos:])
		if err != nil {
			return err
		}
		pos += tn
		sn, err := SkipFieldWithLimit(b[pos:], num, typ, maxDepth)
		if err != nil {
			return err
		}
		pos += sn
	}
	return nil
}
