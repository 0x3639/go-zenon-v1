package main

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"runtime"
	"testing"
)

func buildRawWSFrame(fin bool, rsv, opcode byte, maskKey *[4]byte, payload []byte) []byte {
	var out bytes.Buffer
	b0 := (rsv & 0x70) | (opcode & 0x0F)
	if fin {
		b0 |= 0x80
	}
	out.WriteByte(b0)

	maskBit := byte(0)
	if maskKey != nil {
		maskBit = 0x80
	}
	n := len(payload)
	switch {
	case n < 126:
		out.WriteByte(maskBit | byte(n))
	case n < 65536:
		out.WriteByte(maskBit | 126)
		var b [2]byte
		binary.BigEndian.PutUint16(b[:], uint16(n))
		out.Write(b[:])
	default:
		out.WriteByte(maskBit | 127)
		var b [8]byte
		binary.BigEndian.PutUint64(b[:], uint64(n))
		out.Write(b[:])
	}
	if maskKey != nil {
		out.Write(maskKey[:])
		masked := make([]byte, n)
		for i, v := range payload {
			masked[i] = v ^ maskKey[i&3]
		}
		out.Write(masked)
	} else {
		out.Write(payload)
	}
	return out.Bytes()
}

func buildRawWSHeader64(fin bool, opcode byte, declaredLen uint64) []byte {
	var hdr [10]byte
	hdr[0] = opcode & 0x0F
	if fin {
		hdr[0] |= 0x80
	}
	hdr[1] = 127
	binary.BigEndian.PutUint64(hdr[2:], declaredLen)
	return hdr[:]
}

func TestWSReadMessageRejectsMSBAndOversizedFrames(t *testing.T) {
	t.Run("64bit_length_msb_all_ones", func(t *testing.T) {
		raw := buildRawWSHeader64(true, 0x1, ^uint64(0))
		_, err := wsReadMessage(io.Discard, bufio.NewReader(bytes.NewReader(raw)))
		if !errors.Is(err, errWSProtocolError) {
			t.Fatalf("MSB=1 (^uint64(0)) err = %v, want errWSProtocolError", err)
		}
	})

	t.Run("64bit_length_msb_min", func(t *testing.T) {
		raw := buildRawWSHeader64(true, 0x1, 1<<63)
		_, err := wsReadMessage(io.Discard, bufio.NewReader(bytes.NewReader(raw)))
		if !errors.Is(err, errWSProtocolError) {
			t.Fatalf("MSB=1 (1<<63) err = %v, want errWSProtocolError", err)
		}
	})

	t.Run("single_frame_exceeds_default_cap", func(t *testing.T) {
		raw := buildRawWSHeader64(true, 0x1, wsMaxMessageSize+1)
		_, err := wsReadMessage(io.Discard, bufio.NewReader(bytes.NewReader(raw)))
		if !errors.Is(err, errWSFrameTooBig) {
			t.Fatalf("single frame > max err = %v, want errWSFrameTooBig", err)
		}
	})

	t.Run("continuation_exceeds_cumulative_cap", func(t *testing.T) {
		var wire bytes.Buffer
		wire.Write(buildRawWSFrame(false, 0, 0x1, nil, bytes.Repeat([]byte("a"), 60)))
		wire.Write(buildRawWSFrame(true, 0, 0x0, nil, bytes.Repeat([]byte("b"), 41)))
		_, err := wsReadMessageWithLimit(io.Discard, bufio.NewReader(&wire), 100)
		if !errors.Is(err, errWSFrameTooBig) {
			t.Fatalf("continuation > cumulative cap err = %v, want errWSFrameTooBig", err)
		}
	})

	t.Run("continuation_exact_cap_succeeds", func(t *testing.T) {
		var wire bytes.Buffer
		var pong bytes.Buffer
		wire.Write(buildRawWSFrame(false, 0, 0x1, nil, bytes.Repeat([]byte("a"), 1)))
		// Interleaved ping control frame must be answered and not corrupt message reassembly.
		wire.Write(buildRawWSFrame(true, 0, 0x9, nil, []byte("hi")))
		wire.Write(buildRawWSFrame(true, 0, 0x0, nil, bytes.Repeat([]byte("b"), 99)))
		got, err := wsReadMessageWithLimit(&pong, bufio.NewReader(&wire), 100)
		if err != nil {
			t.Fatalf("exact cap continuation err = %v, want nil", err)
		}
		want := append([]byte("a"), bytes.Repeat([]byte("b"), 99)...)
		if !bytes.Equal(got, want) {
			t.Fatalf("payload len=%d mismatch", len(got))
		}
		if pong.Len() == 0 {
			t.Fatalf("expected pong response for interleaved ping")
		}
	})

	t.Run("protocol_violations", func(t *testing.T) {
		cases := []struct {
			name string
			raw  []byte
		}{
			{"rsv_nonzero", buildRawWSFrame(true, 0x40, 0x1, nil, []byte("x"))},
			{"fragmented_ping", buildRawWSFrame(false, 0, 0x9, nil, []byte("x"))},
			{"oversized_ping", buildRawWSFrame(true, 0, 0x9, nil, make([]byte, 126))},
			{"stray_continuation", buildRawWSFrame(true, 0, 0x0, nil, []byte("x"))},
			{"nested_data_in_fragment", append(
				buildRawWSFrame(false, 0, 0x1, nil, []byte("a")),
				buildRawWSFrame(true, 0, 0x1, nil, []byte("b"))...,
			)},
			{"unsupported_data_opcode", buildRawWSFrame(true, 0, 0x3, nil, []byte("x"))},
			{"unsupported_control_opcode", buildRawWSFrame(true, 0, 0xB, nil, nil)},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				_, err := wsReadMessage(io.Discard, bufio.NewReader(bytes.NewReader(tc.raw)))
				if !errors.Is(err, errWSProtocolError) {
					t.Fatalf("%s err = %v, want errWSProtocolError", tc.name, err)
				}
			})
		}
	})

	t.Run("masked_multi_chunk_payload", func(t *testing.T) {
		// Exceed wsReadChunkBytes (32 KiB) with a non-multiple-of-4 size so chunk
		// boundaries exercise mask offset alignment across multiple reads.
		want := make([]byte, wsReadChunkBytes*2+777)
		for i := range want {
			want[i] = byte((i*31 + 17) & 0xFF)
		}
		mask := [4]byte{0x12, 0x34, 0x56, 0x78}
		raw := buildRawWSFrame(true, 0, 0x2, &mask, want)
		got, err := wsReadMessage(io.Discard, bufio.NewReader(bytes.NewReader(raw)))
		if err != nil {
			t.Fatalf("masked multi-chunk err = %v", err)
		}
		if !bytes.Equal(got, want) {
			t.Fatalf("masked multi-chunk payload mismatch")
		}
	})

	t.Run("truncated_max_frame_avoids_full_preallocation", func(t *testing.T) {
		// Declare a full 15 MiB frame but provide only 100 payload bytes before EOF.
		raw := append(buildRawWSHeader64(true, 0x1, wsMaxMessageSize), bytes.Repeat([]byte("z"), 100)...)
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		_, err := wsReadMessage(io.Discard, bufio.NewReader(bytes.NewReader(raw)))
		runtime.ReadMemStats(&after)
		if !errors.Is(err, io.ErrUnexpectedEOF) {
			t.Fatalf("truncated 15 MiB frame err = %v, want io.ErrUnexpectedEOF", err)
		}
		// Incremental chunked reading must allocate far less than the declared 15 MiB.
		if allocDelta := after.TotalAlloc - before.TotalAlloc; allocDelta > 1<<20 {
			t.Fatalf("truncated 15 MiB frame allocated %d bytes, want < 1 MiB", allocDelta)
		}
	})
}
