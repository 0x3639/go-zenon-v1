package proto

import (
	"bytes"
	"encoding/binary"
	"errors"
	"math"
	"testing"
)

func TestVarintAndZigZagRoundTrip(t *testing.T) {
	t.Parallel()

	values := []uint64{
		0, 1, 2, 127, 128, 129, 255, 256, 16383, 16384,
		(1 << 21) - 1, 1 << 21,
		math.MaxUint32, uint64(math.MaxUint32) + 1,
		(1 << 63) - 1, 1 << 63, math.MaxUint64 - 1, math.MaxUint64,
	}
	for _, want := range values {
		buf := AppendVarint(nil, want)
		if len(buf) != SizeVarint(want) {
			t.Fatalf("SizeVarint(%d) = %d, encoded len = %d", want, SizeVarint(want), len(buf))
		}
		got, n, err := ConsumeVarint(buf)
		if err != nil || got != want || n != len(buf) {
			t.Fatalf("ConsumeVarint(%d) = (%d, %d, %v), want (%d, %d, nil)", want, got, n, err, want, len(buf))
		}
		// Verify trailing bytes are untouched.
		withTail := append(append([]byte(nil), buf...), 0xaa, 0xbb)
		got2, n2, err2 := ConsumeVarint(withTail)
		if err2 != nil || got2 != want || n2 != len(buf) {
			t.Fatalf("ConsumeVarint with tail failed: (%d, %d, %v)", got2, n2, err2)
		}
	}

	// ZigZag signed int64 (spec/08 §1.2 nodeDB version = ZigZagVarint(4) == 8).
	signedVals := []int64{0, -1, 1, -2, 2, 4, -4, 127, -128, math.MaxInt32, math.MinInt32, math.MaxInt64, math.MinInt64}
	for _, want := range signedVals {
		buf := AppendZigZag(nil, want)
		got, n, err := ConsumeZigZag(buf)
		if err != nil || got != want || n != len(buf) {
			t.Fatalf("ZigZag(%d) = (%d, %d, %v)", want, got, n, err)
		}
	}
	if !bytes.Equal(AppendZigZag(nil, 4), []byte{0x08}) {
		t.Fatalf("ZigZag(4) = %x, want 08", AppendZigZag(nil, 4))
	}

	// Truncated and overflowing varints.
	if _, _, err := ConsumeVarint(nil); !errors.Is(err, ErrTruncated) {
		t.Fatalf("empty varint err = %v, want ErrTruncated", err)
	}
	if _, _, err := ConsumeVarint([]byte{0x80}); !errors.Is(err, ErrTruncated) {
		t.Fatalf("1B truncated varint err = %v, want ErrTruncated", err)
	}
	if _, _, err := ConsumeVarint(bytes.Repeat([]byte{0x80}, 9)); !errors.Is(err, ErrTruncated) {
		t.Fatalf("9B truncated varint err = %v, want ErrTruncated", err)
	}
	// 10th byte > 0x01 overflows uint64.
	ov10 := append(bytes.Repeat([]byte{0xff}, 9), 0x02)
	if _, _, err := ConsumeVarint(ov10); !errors.Is(err, ErrVarintOverflow) {
		t.Fatalf("10th byte 0x02 err = %v, want ErrVarintOverflow", err)
	}
	// 11-byte varint overflows uint64.
	ov11 := append(bytes.Repeat([]byte{0x80}, 10), 0x01)
	if _, _, err := ConsumeVarint(ov11); !errors.Is(err, ErrVarintOverflow) {
		t.Fatalf("11B varint err = %v, want ErrVarintOverflow", err)
	}
	if _, _, err := ConsumeZigZag(nil); !errors.Is(err, ErrTruncated) {
		t.Fatalf("ConsumeZigZag(nil) err = %v", err)
	}
}

func TestTagsFixed32Fixed64BytesAndStrings(t *testing.T) {
	t.Parallel()

	// ProducerDetailProto layout (spec/03 §3.1.4):
	// tag 1 string name, tag 2 fixed32 factualNum (wire type 5), tag 3 fixed32 expectedNum (wire type 5), tag 4 bytes weight.
	var msg []byte
	msg = AppendTagString(msg, 1, "pillar-alpha")
	msg = AppendTagFixed32(msg, 2, 0x01020304)
	msg = AppendTagFixed32(msg, 3, 288)
	msg = AppendTagBytes(msg, 4, []byte{0xde, 0xad, 0xbe, 0xef})
	msg = AppendTagFixed64(msg, 5, 0x0102030405060708)
	msg = AppendTagVarint(msg, 15, 42)
	msg = AppendTagVarint(msg, 16, 999) // unknown tag 16 skipped in AccountBlockProto (spec/03 §3.1.2)
	msg = AppendTagVarint(msg, 17, 777)

	if SizeTag(1) != 1 || SizeTag(15) != 1 || SizeTag(16) != 2 || SizeBytes(4) != 5 {
		t.Fatalf("size helper mismatch")
	}

	if err := ValidateMessage(msg, MaxDefaultDepth); err != nil {
		t.Fatalf("ValidateMessage failed: %v", err)
	}

	var gotName string
	var gotFactual, gotExpected uint32
	var gotWeight []byte
	var gotF64, gotFused, gotDiff uint64
	var skippedUnknown int

	pos := 0
	for pos < len(msg) {
		num, typ, tn, err := ConsumeTag(msg[pos:])
		if err != nil {
			t.Fatalf("ConsumeTag at %d: %v", pos, err)
		}
		pos += tn
		switch num {
		case 1:
			if typ != WireBytes {
				t.Fatalf("tag 1 wire type = %d", typ)
			}
			s, n, err := ConsumeString(msg[pos:])
			if err != nil {
				t.Fatalf("ConsumeString: %v", err)
			}
			gotName = s
			pos += n
		case 2:
			if typ != WireFixed32 {
				t.Fatalf("tag 2 wire type = %d, want WireFixed32 (5)", typ)
			}
			// Verify raw little-endian bytes on wire.
			if binary.LittleEndian.Uint32(msg[pos:pos+4]) != 0x01020304 {
				t.Fatalf("fixed32 bytes not little-endian: %x", msg[pos:pos+4])
			}
			v, n, err := ConsumeFixed32(msg[pos:])
			if err != nil {
				t.Fatalf("ConsumeFixed32: %v", err)
			}
			gotFactual = v
			pos += n
		case 3:
			if typ != WireFixed32 {
				t.Fatalf("tag 3 wire type = %d, want WireFixed32 (5)", typ)
			}
			v, n, err := ConsumeFixed32(msg[pos:])
			if err != nil {
				t.Fatalf("ConsumeFixed32: %v", err)
			}
			gotExpected = v
			pos += n
		case 4:
			b, n, err := ConsumeBytes(msg[pos:])
			if err != nil {
				t.Fatalf("ConsumeBytes: %v", err)
			}
			gotWeight = b
			pos += n
		case 5:
			if typ != WireFixed64 {
				t.Fatalf("tag 5 wire type = %d", typ)
			}
			v, n, err := ConsumeFixed64(msg[pos:])
			if err != nil {
				t.Fatalf("ConsumeFixed64: %v", err)
			}
			gotF64 = v
			pos += n
		case 15:
			v, n, err := ConsumeVarint(msg[pos:])
			if err != nil {
				t.Fatalf("ConsumeVarint: %v", err)
			}
			gotFused = v
			pos += n
		case 17:
			v, n, err := ConsumeVarint(msg[pos:])
			if err != nil {
				t.Fatalf("ConsumeVarint: %v", err)
			}
			gotDiff = v
			pos += n
		default:
			n, err := SkipField(msg[pos:], num, typ)
			if err != nil {
				t.Fatalf("SkipField(tag=%d, typ=%d): %v", num, typ, err)
			}
			skippedUnknown++
			pos += n
		}
	}

	if gotName != "pillar-alpha" || gotFactual != 0x01020304 || gotExpected != 288 ||
		!bytes.Equal(gotWeight, []byte{0xde, 0xad, 0xbe, 0xef}) ||
		gotF64 != 0x0102030405060708 || gotFused != 42 || gotDiff != 777 || skippedUnknown != 1 {
		t.Fatalf("decoded fields mismatch")
	}

	// Tag validation errors.
	if _, _, _, err := ConsumeTag(AppendVarint(nil, 0)); !errors.Is(err, ErrInvalidTag) {
		t.Fatalf("field num 0 err = %v, want ErrInvalidTag", err)
	}
	if _, _, _, err := ConsumeTag(AppendVarint(nil, uint64(math.MaxUint32)+1)); !errors.Is(err, ErrInvalidTag) {
		t.Fatalf("field num > MaxFieldNumber err = %v, want ErrInvalidTag", err)
	}
	if _, _, _, err := ConsumeTag(AppendVarint(nil, (1<<3)|6)); !errors.Is(err, ErrInvalidWireType) {
		t.Fatalf("wire type 6 err = %v, want ErrInvalidWireType", err)
	}
	if _, _, _, err := ConsumeTag(AppendVarint(nil, (1<<3)|7)); !errors.Is(err, ErrInvalidWireType) {
		t.Fatalf("wire type 7 err = %v, want ErrInvalidWireType", err)
	}

	// Truncation checks on fixed32, fixed64, bytes, string.
	if _, _, err := ConsumeFixed32([]byte{1, 2, 3}); !errors.Is(err, ErrTruncated) {
		t.Fatalf("short fixed32 err = %v", err)
	}
	if _, _, err := ConsumeFixed64([]byte{1, 2, 3, 4, 5, 6, 7}); !errors.Is(err, ErrTruncated) {
		t.Fatalf("short fixed64 err = %v", err)
	}
	if _, _, err := ConsumeBytes(AppendVarint(nil, math.MaxUint64)); !errors.Is(err, ErrTruncated) {
		t.Fatalf("huge bytes len err = %v, want ErrTruncated", err)
	}
	if _, _, err := ConsumeString([]byte{0x05, 'a', 'b'}); !errors.Is(err, ErrTruncated) {
		t.Fatalf("short string err = %v, want ErrTruncated", err)
	}
}

func TestSkipFieldIterativeDepth10000GroupsAndSubmessages(t *testing.T) {
	t.Parallel()

	// 1. Build 10,000-deep nested groups iteratively (zero recursion) and skip via SkipField.
	const depth = 10_000
	var deepGroup []byte
	for i := 1; i <= depth; i++ {
		fieldNum := int32((i % 100) + 1)
		deepGroup = AppendTag(deepGroup, fieldNum, WireStartGroup)
	}
	// Put all wire types inside the innermost group.
	deepGroup = AppendTagVarint(deepGroup, 1, 123456)
	deepGroup = AppendTagFixed64(deepGroup, 2, 0x1122334455667788)
	deepGroup = AppendTagBytes(deepGroup, 3, []byte("leaf-payload"))
	deepGroup = AppendTagFixed32(deepGroup, 4, 0xaabbccdd)
	for i := depth; i >= 1; i-- {
		fieldNum := int32((i % 100) + 1)
		deepGroup = AppendTag(deepGroup, fieldNum, WireEndGroup)
	}
	// Append trailing field after the 10,000-deep group to verify exact consumed byte count.
	trailerOffset := len(deepGroup)
	deepGroup = AppendTagVarint(deepGroup, 99, 777)

	num, typ, tn, err := ConsumeTag(deepGroup)
	if err != nil || typ != WireStartGroup {
		t.Fatalf("ConsumeTag outer group: (%d, %d, %v)", num, typ, err)
	}
	skipped, err := SkipField(deepGroup[tn:], num, typ)
	if err != nil {
		t.Fatalf("SkipField at depth %d failed: %v", depth, err)
	}
	if tn+skipped != trailerOffset {
		t.Fatalf("consumed = %d, want %d", tn+skipped, trailerOffset)
	}
	// Verify trailer parses cleanly right after skipped group.
	tNum, tTyp, tLen, err := ConsumeTag(deepGroup[tn+skipped:])
	if err != nil || tNum != 99 || tTyp != WireVarint {
		t.Fatalf("trailer tag = (%d, %d, %v)", tNum, tTyp, err)
	}
	tVal, _, err := ConsumeVarint(deepGroup[tn+skipped+tLen:])
	if err != nil || tVal != 777 {
		t.Fatalf("trailer val = (%d, %v), want 777", tVal, err)
	}

	// 2. Depth 10,001 MUST fail with ErrMaxDepthExceeded.
	var tooDeep []byte
	for i := 0; i < depth+1; i++ {
		tooDeep = AppendTag(tooDeep, 1, WireStartGroup)
	}
	for i := 0; i < depth+1; i++ {
		tooDeep = AppendTag(tooDeep, 1, WireEndGroup)
	}
	if err := ValidateMessage(tooDeep, MaxDefaultDepth); !errors.Is(err, ErrMaxDepthExceeded) {
		t.Fatalf("depth 10001 err = %v, want ErrMaxDepthExceeded", err)
	}

	// 3. 10,000-deep nested length-delimited submessages (modeling AccountBlockProto.descendantBlocks tag 13).
	cur := AppendTagVarint(nil, 6, uint64(depth))
	for level := depth - 1; level >= 0; level-- {
		var parent []byte
		parent = AppendTagVarint(parent, 6, uint64(level))
		parent = AppendTagBytes(parent, 13, cur)
		cur = parent
	}
	// Unwrap all 10,000 levels iteratively using ConsumeTag + ConsumeBytes.
	slice := cur
	for level := 0; level <= depth; level++ {
		var gotHeight uint64
		var child []byte
		pos := 0
		for pos < len(slice) {
			fnum, ftyp, n, err := ConsumeTag(slice[pos:])
			if err != nil {
				t.Fatalf("level %d ConsumeTag: %v", level, err)
			}
			pos += n
			switch fnum {
			case 6:
				v, vn, err := ConsumeVarint(slice[pos:])
				if err != nil {
					t.Fatalf("level %d height: %v", level, err)
				}
				gotHeight = v
				pos += vn
			case 13:
				b, bn, err := ConsumeBytes(slice[pos:])
				if err != nil {
					t.Fatalf("level %d descendant: %v", level, err)
				}
				child = b
				pos += bn
			default:
				sn, err := SkipField(slice[pos:], fnum, ftyp)
				if err != nil {
					t.Fatalf("level %d skip: %v", level, err)
				}
				pos += sn
			}
		}
		if gotHeight != uint64(level) {
			t.Fatalf("level %d gotHeight = %d", level, gotHeight)
		}
		slice = child
	}
	if slice != nil {
		t.Fatalf("expected nil after leaf level")
	}

	// 4. Group error cases: mismatched end group, stray end group, unclosed group, bad wire type, bad depth.
	mismatched := AppendTag(nil, 2, WireEndGroup)
	if _, err := SkipField(mismatched, 1, WireStartGroup); !errors.Is(err, ErrMismatchedEndGroup) {
		t.Fatalf("mismatched end group err = %v, want ErrMismatchedEndGroup", err)
	}
	if _, err := SkipField(nil, 1, WireEndGroup); !errors.Is(err, ErrUnexpectedEndGroup) {
		t.Fatalf("stray end group err = %v, want ErrUnexpectedEndGroup", err)
	}
	if _, err := SkipField(AppendTagVarint(nil, 2, 1), 1, WireStartGroup); !errors.Is(err, ErrTruncated) {
		t.Fatalf("unclosed group err = %v, want ErrTruncated", err)
	}
	if _, err := SkipFieldWithLimit(nil, 1, WireStartGroup, 0); !errors.Is(err, ErrMaxDepthExceeded) {
		t.Fatalf("maxDepth=0 group err = %v, want ErrMaxDepthExceeded", err)
	}
	if _, err := SkipFieldWithLimit(nil, 1, WireVarint, -1); !errors.Is(err, ErrInvalidDepthLimit) {
		t.Fatalf("maxDepth=-1 err = %v, want ErrInvalidDepthLimit", err)
	}
	if _, err := SkipField(nil, 0, WireVarint); !errors.Is(err, ErrInvalidTag) {
		t.Fatalf("field num 0 err = %v, want ErrInvalidTag", err)
	}
	if _, err := SkipField(nil, 1, WireType(6)); !errors.Is(err, ErrInvalidWireType) {
		t.Fatalf("wire type 6 err = %v, want ErrInvalidWireType", err)
	}
	if err := ValidateMessage(nil, -1); !errors.Is(err, ErrInvalidDepthLimit) {
		t.Fatalf("ValidateMessage(-1) err = %v", err)
	}
}

var (
	benchProtoSinkU64 uint64
	benchProtoSinkU32 uint32
	benchProtoSinkB   []byte
)

func BenchmarkProtoConsumeVarint(b *testing.B) {
	raw := AppendVarint(nil, 14_567_887)
	b.ReportAllocs()
	for i := 0; i < b.N; i++ {
		benchProtoSinkU64, _, _ = ConsumeVarint(raw)
	}
}

func BenchmarkProtoConsumeFixed32(b *testing.B) {
	raw := AppendFixed32(nil, 288)
	b.ReportAllocs()
	for i := 0; i < b.N; i++ {
		benchProtoSinkU32, _, _ = ConsumeFixed32(raw)
	}
}

func BenchmarkProtoConsumeBytes(b *testing.B) {
	raw := AppendBytes(nil, make([]byte, 32))
	b.ReportAllocs()
	for i := 0; i < b.N; i++ {
		benchProtoSinkB, _, _ = ConsumeBytes(raw)
	}
}
