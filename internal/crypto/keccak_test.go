package crypto

import (
	"crypto/sha3"
	"encoding/hex"
	"testing"
)

func TestKeccakEmptyVectors(t *testing.T) {
	t.Parallel()

	const (
		wantSHA3Empty   = "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
		wantKeccakEmpty = "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
	)

	h1 := SHA3256()
	if got := hex.EncodeToString(h1[:]); got != wantSHA3Empty {
		t.Fatalf("SHA3256(\"\") = %s, want %s", got, wantSHA3Empty)
	}
	h2 := Keccak256()
	if got := hex.EncodeToString(h2[:]); got != wantKeccakEmpty {
		t.Fatalf("Keccak256(\"\") = %s, want %s", got, wantKeccakEmpty)
	}

	var zeroSponge KeccakSponge
	h3 := zeroSponge.CloneSum()
	if got := hex.EncodeToString(h3[:]); got != wantSHA3Empty {
		t.Fatalf("zero KeccakSponge.CloneSum() = %s, want %s", got, wantSHA3Empty)
	}
	k := NewKeccak256()
	h4 := k.CloneSum()
	if got := hex.EncodeToString(h4[:]); got != wantKeccakEmpty {
		t.Fatalf("NewKeccak256().CloneSum() = %s, want %s", got, wantKeccakEmpty)
	}
}

func TestSHA3CrossCheckStdlib(t *testing.T) {
	t.Parallel()

	// Check every length 0..600 including all 136-byte rate boundaries (134, 135, 136, 137, 271, 272, 273).
	buf := make([]byte, 600)
	for i := range buf {
		buf[i] = byte((i*37 + 13) & 0xff)
	}
	for n := 0; n <= len(buf); n++ {
		in := buf[:n]
		want := sha3.Sum256(in)
		got := SHA3256(in)
		if got != want {
			t.Fatalf("len=%d: SHA3256 = %x, stdlib = %x", n, got, want)
		}
	}

	// Verify multi-part and byte-by-byte streaming match stdlib.
	for _, n := range []int{0, 1, 134, 135, 136, 137, 271, 272, 273, 409} {
		in := buf[:n]
		want := sha3.Sum256(in)

		s := NewSHA3256()
		for _, b := range in {
			if err := s.WriteByte(b); err != nil {
				t.Fatalf("WriteByte: %v", err)
			}
		}
		if got := s.Sum(); got != want {
			t.Fatalf("byte-by-byte len=%d: got %x, want %x", n, got, want)
		}

		if n >= 3 {
			gotParts := SHA3256(in[:1], in[1:n/2], in[n/2:])
			if gotParts != want {
				t.Fatalf("multi-part len=%d: got %x, want %x", n, gotParts, want)
			}
		}
	}
}

func TestKeccak256KnownVectors(t *testing.T) {
	t.Parallel()

	cases := []struct {
		in   string
		want string
	}{
		{"", "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"},
		{"abc", "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"},
		{"testing", "5f16f4c7f149ac4f9510d9cf8cf384038ad348b3bcdc01915f95de12df9d1b02"},
		{"hello", "1c8aff950685c2ed4bc3174f3472287b56d9517b9c948127319a09a7a36deac8"},
		{"The quick brown fox jumps over the lazy dog", "4d741b6f1eb29cb2a9b9911c82f56fa8d73b04959d3d9d222895df6c0b28aa15"},
	}
	for _, tc := range cases {
		sum := Keccak256([]byte(tc.in))
		got := hex.EncodeToString(sum[:])
		if got != tc.want {
			t.Fatalf("Keccak256(%q) = %s, want %s", tc.in, got, tc.want)
		}
	}
}

func TestKeccakZenonABISelectors(t *testing.T) {
	t.Parallel()

	// Cross-check Zenon FIPS-202 SHA3-256 4-byte method selectors from spec/06 & spec/07.
	selectors := []struct {
		sig  string
		want string
	}{
		{"Fuse(address)", "5ac942e8"},
		{"CancelFuse(hash)", "f9ca9dc3"},
		{"Register(string,address,address,uint8,uint8)", "644de927"},
		{"CollectReward()", "af43d3f0"},
		{"Update()", "20093ea6"},
		{"RetrieveAssets(string,string)", "47f12c81"},
		{"WrapToken(uint32,uint32,string)", "61d224bc"},
		{"Create(int64,uint8,bytes,address)", "22cec8ee"},
	}
	for _, tc := range selectors {
		sum := SHA3256([]byte(tc.sig))
		if got := hex.EncodeToString(sum[:4]); got != tc.want {
			t.Fatalf("selector(%q) = %s, want %s", tc.sig, got, tc.want)
		}
	}
}

func TestKeccakCloneSumNonDestructiveAndReset(t *testing.T) {
	t.Parallel()

	p1 := make([]byte, 135)
	p2 := []byte{0x42}
	p3 := make([]byte, 200)
	for i := range p1 {
		p1[i] = byte(i)
	}
	for i := range p3 {
		p3[i] = byte(255 - i)
	}

	for _, legacy := range []bool{false, true} {
		var s KeccakSponge
		if legacy {
			s = NewKeccak256()
		} else {
			s = NewSHA3256()
		}

		_, _ = s.Write(p1)
		snap1a := s.CloneSum()
		snap1b := s.Sum()
		if snap1a != snap1b {
			t.Fatalf("legacy=%v: repeated CloneSum diverged", legacy)
		}

		_, _ = s.Write(p2)
		snap2 := s.CloneSum()
		_, _ = s.Write(p3)
		snap3 := s.CloneSum()

		var want1, want2, want3 [32]byte
		if legacy {
			want1 = Keccak256(p1)
			want2 = Keccak256(p1, p2)
			want3 = Keccak256(p1, p2, p3)
		} else {
			want1 = SHA3256(p1)
			want2 = SHA3256(p1, p2)
			want3 = SHA3256(p1, p2, p3)
		}
		if snap1a != want1 || snap2 != want2 || snap3 != want3 {
			t.Fatalf("legacy=%v: running MAC mismatch", legacy)
		}

		s.Reset()
		_, _ = s.Write(p2)
		var wantReset [32]byte
		if legacy {
			wantReset = Keccak256(p2)
		} else {
			wantReset = SHA3256(p2)
		}
		if got := s.CloneSum(); got != wantReset {
			t.Fatalf("legacy=%v: after Reset got %x, want %x", legacy, got, wantReset)
		}
	}
}

func TestKeccakZeroAllocs(t *testing.T) {
	p1 := make([]byte, 306) // AccountBlock.ComputeHash preimage size
	p2 := make([]byte, 64)

	if allocs := testing.AllocsPerRun(100, func() {
		_ = SHA3256(p1)
	}); allocs != 0 {
		t.Fatalf("SHA3256(single) allocated %.1f allocs/op, want 0", allocs)
	}

	if allocs := testing.AllocsPerRun(100, func() {
		_ = SHA3256(p1, p2)
	}); allocs != 0 {
		t.Fatalf("SHA3256(multi) allocated %.1f allocs/op, want 0", allocs)
	}

	if allocs := testing.AllocsPerRun(100, func() {
		_ = Keccak256(p1)
	}); allocs != 0 {
		t.Fatalf("Keccak256(single) allocated %.1f allocs/op, want 0", allocs)
	}

	if allocs := testing.AllocsPerRun(100, func() {
		_ = Keccak256(p1, p2)
	}); allocs != 0 {
		t.Fatalf("Keccak256(multi) allocated %.1f allocs/op, want 0", allocs)
	}

	var st [25]uint64
	if allocs := testing.AllocsPerRun(100, func() {
		keccakF1600(&st)
	}); allocs != 0 {
		t.Fatalf("keccakF1600 allocated %.1f allocs/op, want 0", allocs)
	}
}

var benchDigestSink [32]byte

func BenchmarkSHA3256(b *testing.B) {
	data := make([]byte, 306)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		benchDigestSink = SHA3256(data)
	}
}

func BenchmarkSHA3256MultiPart(b *testing.B) {
	p1 := make([]byte, 160)
	p2 := make([]byte, 146)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		benchDigestSink = SHA3256(p1, p2)
	}
}

func BenchmarkKeccak256(b *testing.B) {
	data := make([]byte, 306)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		benchDigestSink = Keccak256(data)
	}
}

func BenchmarkKeccak256MultiPart(b *testing.B) {
	p1 := make([]byte, 160)
	p2 := make([]byte, 146)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		benchDigestSink = Keccak256(p1, p2)
	}
}

func BenchmarkKeccakF1600(b *testing.B) {
	var state [25]uint64
	for i := range state {
		state[i] = uint64(i+1) * 0x9e3779b97f4a7c15
	}
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		keccakF1600(&state)
	}
	benchDigestSink[0] = byte(state[0])
}
