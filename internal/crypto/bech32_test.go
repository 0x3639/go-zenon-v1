package crypto

import (
	"bytes"
	"encoding/hex"
	"strings"
	"testing"
)

func TestBech32ZenonAddressAndZTSVectors(t *testing.T) {
	t.Parallel()

	// All 18 Zenon Address and ZTS vectors from spec/03 §2.3.
	vectors := []struct {
		name   string
		hrp    string
		bech32 string
		rawHex string
	}{
		{"ZeroAddress", "z", "z1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqsggv2f", "0000000000000000000000000000000000000000"},
		{"ZeroTokenStandard", "zts", "zts1qqqqqqqqqqqqqqqqtq587y", "00000000000000000000"},
		{"ZnnTokenStandard", "zts", "zts1znnxxxxxxxxxxxxx9z4ulx", "14e66318c6318c6318c6"},
		{"QsrTokenStandard", "zts", "zts1qsrxxxxxxxxxxxxxmrhjll", "04066318c6318c6318c6"},
		{"PlasmaContract", "z", "z1qxemdeddedxplasmaxxxxxxxxxxxxxxxxsctrp", "01b3b6e5adcb4c1ff61be98c6318c6318c6318c6"},
		{"PillarContract", "z", "z1qxemdeddedxpyllarxxxxxxxxxxxxxxxsy3fmg", "01b3b6e5adcb4c127ffd198c6318c6318c6318c6"},
		{"TokenContract", "z", "z1qxemdeddedxt0kenxxxxxxxxxxxxxxxxh9amk0", "01b3b6e5adcb4cb7db33318c6318c6318c6318c6"},
		{"SentinelContract", "z", "z1qxemdeddedxsentynelxxxxxxxxxxxxxwy0r2r", "01b3b6e5adcb4d0ccd649e7e6318c6318c6318c6"},
		{"SwapContract", "z", "z1qxemdeddedxswapxxxxxxxxxxxxxxxxxxl4yww", "01b3b6e5adcb4d077426318c6318c6318c6318c6"},
		{"StakeContract", "z", "z1qxemdeddedxstakexxxxxxxxxxxxxxxxjv8v62", "01b3b6e5adcb4d05f6d9318c6318c6318c6318c6"},
		{"SporkContract", "z", "z1qxemdeddedxsp0rkxxxxxxxxxxxxxxxx956u48", "01b3b6e5adcb4d00bc76318c6318c6318c6318c6"},
		{"LiquidityContract", "z", "z1qxemdeddedxlyquydytyxxxxxxxxxxxxflaaae", "01b3b6e5adcb4df2038469164318c6318c6318c6"},
		{"AcceleratorContract", "z", "z1qxemdeddedxaccelerat0rxxxxxxxxxxp4tk22", "01b3b6e5adcb4ddc633fc8fab78cc6318c6318c6"},
		{"HtlcContract", "z", "z1qxemdeddedxhtlcxxxxxxxxxxxxxxxxxygecvw", "01b3b6e5adcb4d75ff06318c6318c6318c6318c6"},
		{"PtlcContract", "z", "z1qxemdeddedxptlcxxxxxxxxxxxxxxxxx6lqady", "01b3b6e5adcb4c15ff06318c6318c6318c6318c6"},
		{"BridgeContract", "z", "z1qxemdeddedxdrydgexxxxxxxxxxxxxxxmqgr0d", "01b3b6e5adcb4cd191a8c98c6318c6318c6318c6"},
		{"InitialBridgeAdministrator", "z", "z1qr9vtwsfr2n0nsxl2nfh6l5esqjh2wfj85cfq9", "00cac5ba091aa6f9c0df54d37d7e998025753932"},
		{"CommunitySporkAddress", "z", "z1qqvwzz2xq7q5gwk6uhcddgrpxlfcyzc8rsu82s", "0018e109460781443adae5f0d6a06137d3820b07"},
	}

	for _, tc := range vectors {
		raw, err := hex.DecodeString(tc.rawHex)
		if err != nil {
			t.Fatal(err)
		}

		encoded, err := EncodeBech32Bytes(tc.hrp, raw)
		if err != nil {
			t.Fatalf("%s EncodeBech32Bytes: %v", tc.name, err)
		}
		if encoded != tc.bech32 {
			t.Fatalf("%s encoded = %s, want %s", tc.name, encoded, tc.bech32)
		}

		// Decode lowercase and uppercase.
		for _, s := range []string{tc.bech32, strings.ToUpper(tc.bech32)} {
			hrp, payload, err := DecodeBech32Bytes(s)
			if err != nil {
				t.Fatalf("%s DecodeBech32Bytes(%s): %v", tc.name, s, err)
			}
			if hrp != tc.hrp || !bytes.Equal(payload, raw) {
				t.Fatalf("%s decoded (%s, %x), want (%s, %x)", tc.name, hrp, payload, tc.hrp, raw)
			}
		}
	}
}

func TestBech32DualChecksumAndPadTrueQuirk(t *testing.T) {
	t.Parallel()

	rawAddr, _ := hex.DecodeString("0018e109460781443adae5f0d6a06137d3820b07")
	data5, err := ConvertBits(rawAddr, 8, 5, true)
	if err != nil {
		t.Fatal(err)
	}

	// BIP-173 Bech32
	b32, err := EncodeBech32("z", data5)
	if err != nil {
		t.Fatal(err)
	}
	hrp, d5, ver, err := DecodeBech32WithVersion(b32)
	if err != nil || hrp != "z" || ver != Bech32Const || !bytes.Equal(d5, data5) {
		t.Fatalf("Bech32 decode failed: hrp=%s ver=%#x err=%v", hrp, ver, err)
	}

	// BIP-350 Bech32m must ALSO be accepted by DecodeBech32Any / DecodeBech32Bytes!
	b32m, err := EncodeBech32m("z", data5)
	if err != nil {
		t.Fatal(err)
	}
	if b32m == b32 {
		t.Fatal("Bech32m and Bech32 encodings should differ")
	}
	hrp, d5m, verM, err := DecodeBech32WithVersion(b32m)
	if err != nil || hrp != "z" || verM != Bech32mConst || !bytes.Equal(d5m, data5) {
		t.Fatalf("Bech32m decode failed: hrp=%s ver=%#x err=%v", hrp, verM, err)
	}
	_, payloadM, err := DecodeBech32Bytes(b32m)
	if err != nil || !bytes.Equal(payloadM, rawAddr) {
		t.Fatalf("DecodeBech32Bytes rejected valid Bech32m string: err=%v", err)
	}

	// CRITICAL pad=true quirk: appending 1 trailing 5-bit group (even 0!) yields an extra output byte.
	extraZero := append(append([]byte(nil), data5...), 0)
	outPadTrue, err := ConvertBits(extraZero, 5, 8, true)
	if err != nil {
		t.Fatalf("ConvertBits(pad=true) error: %v", err)
	}
	if len(outPadTrue) != 21 {
		t.Fatalf("expected 21 bytes under pad=true with extra 5-bit group, got %d", len(outPadTrue))
	}
	// Under pad=false, 5 leftover bits (>= fromBits=5) must be rejected.
	if _, err := ConvertBits(extraZero, 5, 8, false); err != ErrInvalidBitGroup {
		t.Fatalf("ConvertBits(pad=false) with excess bits err = %v, want %v", err, ErrInvalidBitGroup)
	}

	// Invalid strings rejected
	invalid := []string{
		"",
		"z1qqqqq", // < 8 chars
		"Z1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqsggv2f", // mixed case
		"z1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqsggv2a", // bad checksum
		"1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqsggv2f",  // empty HRP
		"z1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqsggv2b", // invalid char 'b'
		"z1" + strings.Repeat("q", 90),             // > 90 chars
		"z\x1f1qqqqqq",                             // control char < 33
	}
	for _, s := range invalid {
		if _, _, err := DecodeBech32Any(s); err == nil {
			t.Fatalf("DecodeBech32Any accepted invalid string %q", s)
		}
	}

	// Exhaustively verify bech32Rev lookup table for all 128 ASCII bytes.
	for c := 0; c < 128; c++ {
		lc := byte(c)
		if lc >= 'A' && lc <= 'Z' {
			lc += 'a' - 'A'
		}
		want := int8(strings.IndexByte(Bech32Charset, lc))
		if bech32Rev[c] != want {
			t.Fatalf("bech32Rev[%d (%q)] = %d, want %d", c, rune(c), bech32Rev[c], want)
		}
	}

	// ConvertBits edge cases: empty slice and value out of fromBits range.
	if empty, err := ConvertBits(nil, 8, 5, true); err != nil || len(empty) != 0 {
		t.Fatalf("ConvertBits(nil) = (%v, %v)", empty, err)
	}
	if _, err := ConvertBits([]byte{32}, 5, 8, true); err != ErrInvalidBitGroup {
		t.Fatalf("ConvertBits(32, 5, 8) err = %v, want %v", err, ErrInvalidBitGroup)
	}
}
