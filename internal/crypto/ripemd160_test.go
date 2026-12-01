package crypto

import (
	"bytes"
	"encoding/hex"
	"strings"
	"testing"
)

func TestRIPEMD160StandardVectors(t *testing.T) {
	t.Parallel()

	cases := []struct {
		in   string
		want string
	}{
		{"", "9c1185a5c5e9fc54612808977ee8f548b2258d31"},
		{"a", "0bdc9d2d256b3ee9daae347be6f4dc835a467ffe"},
		{"abc", "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"},
		{"message digest", "5d0689ef49d2fae572b881b123a85ffa21595f36"},
		{"abcdefghijklmnopqrstuvwxyz", "f71c27109c692c1b56bbdceb5b9d2865b3708dbc"},
		{"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", "12a053384a9c0c88e405a06c27dcf49ada62eb2b"},
		{"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789", "b0e20b6e3116640286ed3a87a5713079b21f5189"},
		{strings.Repeat("1234567890", 8), "9b752e45573d4b39f4dbd3323cab82bf63326bfb"},
		{strings.Repeat("a", 1_000_000), "52783243c1697bdbe16d37f97f68f08325dc1528"},
	}

	for _, tc := range cases {
		sum := RIPEMD160([]byte(tc.in))
		got := hex.EncodeToString(sum[:])
		if got != tc.want {
			t.Fatalf("RIPEMD160(len=%d) = %s, want %s", len(tc.in), got, tc.want)
		}
	}
}

func TestRIPEMD160StreamingAndBoundaries(t *testing.T) {
	t.Parallel()

	// Exercise padding boundaries around 55, 56, 57, 63, 64, 65, 119, 120, 128 bytes.
	for _, n := range []int{0, 1, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129} {
		data := bytes.Repeat([]byte{0xab}, n)
		want := RIPEMD160(data)

		d := NewRIPEMD160()
		for i := 0; i < n; i++ {
			_, _ = d.Write(data[i : i+1])
			// Ensure non-destructive Sum mid-stream does not corrupt subsequent writes.
			if i == n/2 {
				_ = d.Sum()
			}
		}
		if got := d.Sum(); got != want {
			t.Fatalf("streaming len=%d: got %x, want %x", n, got, want)
		}
	}
}

func TestHash160BitcoinVector(t *testing.T) {
	t.Parallel()

	// Compressed secp256k1 generator G (k = 1) -> well-known Bitcoin P2PKH Hash160.
	pub, err := hex.DecodeString("0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
	if err != nil {
		t.Fatal(err)
	}
	const want = "751e76e8199196d454941c45d1b3a323f1433bd6"
	h := Hash160(pub)
	if got := hex.EncodeToString(h[:]); got != want {
		t.Fatalf("Hash160(G_compressed) = %s, want %s", got, want)
	}
}
