package abi

import (
	"bytes"
	"encoding/hex"
	"errors"
	"fmt"
	"math"
	"math/big"
	"strings"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func TestABIZenonSelectorsAndSchemaValidation(t *testing.T) {
	t.Parallel()

	schema := `[
		{"type":"function","name":"Fuse","inputs":[{"name":"address","type":"address"}]},
		{"type":"function","name":"CancelFuse","inputs":[{"name":"id","type":"hash"}]},
		{"type":"function","name":"SetVariables","inputs":[{"name":"maxBase","type":"uint64"},{"name":"fusedTarget","type":"uint64"},{"name":"powTarget","type":"uint64"},{"name":"maxPct","type":"uint8"},{"name":"denom","type":"uint8"}]},
		{"type":"function","name":"Burn","inputs":[]},
		{"type":"function","name":"CollectReward","inputs":[]},
		{"type":"function","name":"Update","inputs":[]},
		{"type":"function","name":"Donate","inputs":[]},
		{"type":"function","name":"CreateSpork","inputs":[{"name":"name","type":"string"},{"name":"description","type":"string"}]},
		{"type":"function","name":"ActivateSpork","inputs":[{"name":"id","type":"hash"}]},
		{"type":"function","name":"WrapToken","inputs":[{"name":"networkClass","type":"uint32"},{"name":"chainId","type":"uint32"},{"name":"toAddress","type":"string"}]},
		{"type":"function","name":"Create","inputs":[{"name":"expirationTime","type":"int64"},{"name":"pointType","type":"uint8"},{"name":"pointLock","type":"bytes"},{"name":"destination","type":"address"}]},
		{"type":"function","name":"IssueToken","inputs":[{"name":"tokenName","type":"string"},{"name":"tokenSymbol","type":"string"},{"name":"tokenDomain","type":"string"},{"name":"totalSupply","type":"uint256"},{"name":"maxSupply","type":"uint256"},{"name":"decimals","type":"uint8"},{"name":"isMintable","type":"bool"},{"name":"isBurnable","type":"bool"},{"name":"isUtility","type":"bool"}]},
		{"type":"function","name":"Mint","inputs":[{"name":"tokenStandard","type":"tokenStandard"},{"name":"amount","type":"uint256"},{"name":"receiveAddress","type":"address"}]},
		{"type":"function","name":"RetrieveAssets","inputs":[{"name":"publicKey","type":"string"},{"name":"signature","type":"string"}]},
		{"type":"variable","name":"fusionInfo","inputs":[{"name":"amount","type":"uint256"},{"name":"expirationHeight","type":"uint64"},{"name":"beneficiary","type":"address"}]}
	]`

	parsed, err := JSON(strings.NewReader(schema))
	if err != nil {
		t.Fatalf("JSON parse failed: %v", err)
	}

	wantSelectors := map[string]string{
		"Fuse":           "5ac942e8",
		"CancelFuse":     "f9ca9dc3",
		"SetVariables":   "15db3894",
		"Burn":           "3395ab94",
		"CollectReward":  "af43d3f0",
		"Update":         "20093ea6",
		"Donate":         "cb7f8b2a",
		"CreateSpork":    "b602e311",
		"ActivateSpork":  "25c54e96",
		"WrapToken":      "61d224bc",
		"Create":         "22cec8ee",
		"IssueToken":     "bc410b91",
		"Mint":           "cd70f9bc",
		"RetrieveAssets": "47f12c81",
	}

	for name, wantHex := range wantSelectors {
		m, ok := parsed.Methods[name]
		if !ok {
			t.Fatalf("missing method %s", name)
		}
		id := m.Id()
		if got := hex.EncodeToString(id[:]); got != wantHex {
			t.Fatalf("%s selector = %s, want %s (sig=%s)", name, got, wantHex, m.Sig())
		}
		// Ensure FIPS-202 SHA3-256 selector differs from legacy Keccak-256.
		keccakSum := crypto.Keccak256([]byte(m.Sig()))
		if bytes.Equal(id[:], keccakSum[:4]) {
			t.Fatalf("%s selector unexpectedly matched legacy Keccak-256", name)
		}
		byID, err := parsed.MethodById(id[:])
		if err != nil || byID.Name != name {
			t.Fatalf("MethodById(%s) = (%v, %v)", name, byID, err)
		}
	}

	// Reject variable with 0 inputs with exact spec error message.
	_, err = ParseJSON([]byte(`[{"type":"variable","name":"emptyVar","inputs":[]}]`))
	if !errors.Is(err, ErrEmptyVariableInputs) || err.Error() != "abi: variable inputs should not be empty" {
		t.Fatalf("empty variable err = %v, want exact %q", err, "abi: variable inputs should not be empty")
	}

	// Reject unknown entry type.
	if _, err := ParseJSON([]byte(`[{"type":"event","name":"Foo","inputs":[]}]`)); err == nil {
		t.Fatal("expected error for unsupported entry type")
	}
}

func TestABITypeGrammarRejection(t *testing.T) {
	t.Parallel()

	invalid := []string{
		"",
		"uint",
		"int",
		"uint0",
		"int0",
		"uint7",
		"uint257",
		"uint08",
		"int016",
		"bytes0",
		"bytes33",
		"bytes01",
		"uint256[0]",
		"uint256[-1]",
		"uint256[][]",
		"string[2][3]",
		"bytes[1][]",
		"uint256[",
		"uint256]",
		"[2]",
		"uint256[2]extra",
		"uint256[999999999999999999999]",
		"uint256[1000000000000000000]",
		"unknown",
	}
	for _, s := range invalid {
		if _, err := NewType(s); err == nil {
			t.Fatalf("NewType(%q) unexpectedly succeeded", s)
		}
	}

	valid := []string{
		"bool", "address", "tokenStandard", "hash", "string", "bytes",
		"uint8", "uint16", "uint24", "uint32", "uint64", "uint128", "uint256",
		"int8", "int16", "int24", "int32", "int64", "int128", "int256",
		"bytes1", "bytes4", "bytes20", "bytes32",
		"address[]", "hash[]", "bytes[]", "string[]", "uint256[3]", "string[2]", "bytes[2]",
	}
	for _, s := range valid {
		typ, err := NewType(s)
		if err != nil {
			t.Fatalf("NewType(%q) failed: %v", s, err)
		}
		if typ.String() != s {
			t.Fatalf("NewType(%q).String() = %q", s, typ.String())
		}
	}
}

func TestABIQuirk1ArrayTyDynamicNoOuterOffset(t *testing.T) {
	t.Parallel()

	parsed, err := ParseJSON([]byte(`[
		{"type":"function","name":"SetNames","inputs":[{"name":"names","type":"string[2]"}]},
		{"type":"function","name":"SetBlobs","inputs":[{"name":"blobs","type":"bytes[2]"}]},
		{"type":"function","name":"StaticArr","inputs":[{"name":"a","type":"uint256"},{"name":"arr","type":"address[2]"},{"name":"tag","type":"string"}]}
	]`))
	if err != nil {
		t.Fatal(err)
	}

	// Quirk 1: string[2] MUST NOT emit an outer offset word (0x20)!
	// First 32B word after 4B selector must be element 0 offset = 64 (0x40 = 32*2).
	packed, err := parsed.PackMethod("SetNames", [2]string{"ab", "cd"})
	if err != nil {
		t.Fatalf("PackMethod(SetNames): %v", err)
	}
	if len(packed) != 4+192 {
		t.Fatalf("SetNames packed len = %d, want %d (4 selector + 2*32 offsets + 2*64 strings)", len(packed), 4+192)
	}
	off0, err := readOffsetOrLen(packed[4:36])
	if err != nil || off0 != 64 {
		t.Fatalf("Quirk 1 violated: first word = %d, want 64 (no outer 0x20 offset word!)", off0)
	}
	off1, err := readOffsetOrLen(packed[36:68])
	if err != nil || off1 != 128 {
		t.Fatalf("second element offset = %d, want 128", off1)
	}

	var outNames [2]string
	if err := parsed.UnpackMethod(&outNames, "SetNames", packed); err != nil {
		t.Fatalf("UnpackMethod(SetNames): %v", err)
	}
	if outNames != [2]string{"ab", "cd"} {
		t.Fatalf("SetNames unpacked = %v", outNames)
	}

	// Same for bytes[2]
	blobs := [2][]byte{{0x01, 0x02}, {0xaa, 0xbb, 0xcc}}
	packedBlobs, err := parsed.PackMethod("SetBlobs", blobs)
	if err != nil {
		t.Fatal(err)
	}
	var outBlobs [2][]byte
	if err := parsed.UnpackMethod(&outBlobs, "SetBlobs", packedBlobs); err != nil {
		t.Fatalf("UnpackMethod(SetBlobs): %v", err)
	}
	if !bytes.Equal(outBlobs[0], blobs[0]) || !bytes.Equal(outBlobs[1], blobs[1]) {
		t.Fatalf("SetBlobs mismatch: %v", outBlobs)
	}

	// Static array address[2] inside a tuple with trailing dynamic string
	type staticArrParam struct {
		A   common.Uint256
		Arr [2]types.Address
		Tag string
	}
	in := staticArrParam{
		A:   common.FromUint64(99),
		Arr: [2]types.Address{types.PlasmaContract, types.PillarContract},
		Tag: "zenon",
	}
	pStatic, err := parsed.PackMethod("StaticArr", in.A, in.Arr, in.Tag)
	if err != nil {
		t.Fatal(err)
	}
	var out staticArrParam
	if err := parsed.UnpackMethod(&out, "StaticArr", pStatic); err != nil {
		t.Fatalf("UnpackMethod(StaticArr): %v", err)
	}
	if out != in {
		t.Fatalf("StaticArr mismatch: got %+v want %+v", out, in)
	}
}

func TestABIQuirk2Int256UnpacksUnsigned(t *testing.T) {
	t.Parallel()

	parsed, err := ParseJSON([]byte(`[
		{"type":"function","name":"Signed256","inputs":[{"name":"x","type":"int256"}]},
		{"type":"function","name":"Signed64","inputs":[{"name":"x","type":"int64"}]}
	]`))
	if err != nil {
		t.Fatal(err)
	}

	// Pack int256(-1) -> 32 bytes of 0xff.
	packed, err := parsed.PackMethod("Signed256", big.NewInt(-1))
	if err != nil {
		t.Fatalf("PackMethod(Signed256, -1): %v", err)
	}
	if !bytes.Equal(packed[4:], bytes.Repeat([]byte{0xff}, 32)) {
		t.Fatalf("int256(-1) encoding = %x, want 32*0xff", packed[4:])
	}

	// Quirk 2: Unpack int256 MUST return unsigned 2^256 - 1!
	var gotBig *big.Int
	if err := parsed.UnpackMethod(&gotBig, "Signed256", packed); err != nil {
		t.Fatalf("UnpackMethod(Signed256): %v", err)
	}
	if gotBig.Cmp(maxU256) != 0 {
		t.Fatalf("Quirk 2 violated: int256(0xff*32) unpacked as %s, want 2^256-1", gotBig.String())
	}

	// Also works into common.Uint256 and repacks identically (PL-8 idempotence).
	var gotU256 common.Uint256
	if err := parsed.UnpackMethod(&gotU256, "Signed256", packed); err != nil {
		t.Fatalf("UnpackMethod(Signed256 -> Uint256): %v", err)
	}
	if gotU256 != common.MaxUint256() {
		t.Fatalf("Uint256 mismatch: %v", gotU256)
	}
	repacked, err := parsed.PackMethod("Signed256", gotBig)
	if err != nil || !bytes.Equal(repacked, packed) {
		t.Fatalf("int256 repack not idempotent: err=%v", err)
	}

	// Meanwhile int64(-42) unpacks signed (-42).
	p64, err := parsed.PackMethod("Signed64", int64(-42))
	if err != nil {
		t.Fatal(err)
	}
	var got64 int64
	if err := parsed.UnpackMethod(&got64, "Signed64", p64); err != nil || got64 != -42 {
		t.Fatalf("int64(-42) unpack = (%d, %v)", got64, err)
	}
}

func TestABIQuirk3StrictBoolVsLaxScalarPadding(t *testing.T) {
	t.Parallel()

	parsed, err := ParseJSON([]byte(`[
		{"type":"function","name":"Flag","inputs":[{"name":"b","type":"bool"}]},
		{"type":"function","name":"Scalars","inputs":[{"name":"u","type":"uint8"},{"name":"a","type":"address"},{"name":"z","type":"tokenStandard"},{"name":"fb","type":"bytes4"}]}
	]`))
	if err != nil {
		t.Fatal(err)
	}

	// Strict bool: reject dirty high byte and reject value 2.
	pBool, err := parsed.PackMethod("Flag", true)
	if err != nil {
		t.Fatal(err)
	}
	var gotBool bool
	if err := parsed.UnpackMethod(&gotBool, "Flag", pBool); err != nil || !gotBool {
		t.Fatalf("valid bool failed: got=%v err=%v", gotBool, err)
	}

	dirtyHigh := append([]byte(nil), pBool...)
	dirtyHigh[4] = 0x01 // byte 0 of word is non-zero
	if err := parsed.UnpackMethod(&gotBool, "Flag", dirtyHigh); !errors.Is(err, ErrInvalidBool) || !strings.Contains(err.Error(), "abi: improperly encoded boolean value") {
		t.Fatalf("dirty high bool byte err = %v, want ErrInvalidBool", err)
	}

	valTwo := append([]byte(nil), pBool...)
	valTwo[35] = 0x02
	if err := parsed.UnpackMethod(&gotBool, "Flag", valTwo); !errors.Is(err, ErrInvalidBool) {
		t.Fatalf("bool=2 err = %v, want ErrInvalidBool", err)
	}

	// Lax scalar padding: dirty high bytes in uint8, address, tokenStandard and trailing bytes in bytes4
	// MUST unpack cleanly, and canonical repack clears dirty bytes!
	type scalarArgs struct {
		U  uint8
		A  types.Address
		Z  types.ZenonTokenStandard
		FB [4]byte
	}
	in := scalarArgs{U: 7, A: types.PillarContract, Z: types.ZnnTokenStandard, FB: [4]byte{1, 2, 3, 4}}
	pScalars, err := parsed.PackMethod("Scalars", in.U, in.A, in.Z, in.FB)
	if err != nil {
		t.Fatal(err)
	}
	dirty := append([]byte(nil), pScalars...)
	dirty[4] = 0xaa      // uint8 high byte 0
	dirty[4+32] = 0xbb   // address high byte 0 (in 12B pad)
	dirty[4+64] = 0xcc   // tokenStandard high byte 0 (in 22B pad)
	dirty[4+96+4] = 0xdd // bytes4 trailing byte 4 (in 28B pad)

	var out scalarArgs
	if err := parsed.UnpackMethod(&out, "Scalars", dirty); err != nil {
		t.Fatalf("Quirk 3 violated: dirty scalar padding rejected: %v", err)
	}
	if out != in {
		t.Fatalf("dirty scalar unpack mismatch: got %+v want %+v", out, in)
	}
	repacked, err := parsed.PackMethod("Scalars", out.U, out.A, out.Z, out.FB)
	if err != nil || !bytes.Equal(repacked, pScalars) || bytes.Equal(repacked, dirty) {
		t.Fatal("canonical repack must strip dirty scalar padding")
	}
}

func TestABIQuirk4RawStringBytesNoUTF8Mangling(t *testing.T) {
	t.Parallel()

	parsed, err := ParseJSON([]byte(`[{"type":"function","name":"Echo","inputs":[{"name":"s","type":"string"}]}]`))
	if err != nil {
		t.Fatal(err)
	}

	raw := string([]byte{0xff, 0xfe, 0x00, 0x80, 0xc3, 0x28, 0xf0, 0x28, 0x8c, 0xbc})
	packed, err := parsed.PackMethod("Echo", raw)
	if err != nil {
		t.Fatal(err)
	}
	var out string
	if err := parsed.UnpackMethod(&out, "Echo", packed); err != nil {
		t.Fatalf("UnpackMethod(raw string): %v", err)
	}
	if out != raw {
		t.Fatalf("Quirk 4 violated: raw string mangled: got %x want %x", []byte(out), []byte(raw))
	}
}

func TestABIQuirk5AntiAliasingBudgetGuard(t *testing.T) {
	t.Parallel()

	parsed, err := ParseJSON([]byte(`[
		{"type":"function","name":"ManyStrings","inputs":[{"name":"ss","type":"string[]"}]},
		{"type":"function","name":"ManyBytes","inputs":[{"name":"bs","type":"bytes[]"}]},
		{"type":"function","name":"FixedStrings","inputs":[{"name":"ss","type":"string[4]"}]}
	]`))
	if err != nil {
		t.Fatal(err)
	}

	// Disjoint string[] and bytes[] succeed.
	pOK, err := parsed.PackMethod("ManyStrings", []string{"alpha", "beta", "", "gamma"})
	if err != nil {
		t.Fatal(err)
	}
	var outStrings []string
	if err := parsed.UnpackMethod(&outStrings, "ManyStrings", pOK); err != nil {
		t.Fatalf("disjoint string[] failed: %v", err)
	}
	if len(outStrings) != 4 || outStrings[0] != "alpha" || outStrings[2] != "" || outStrings[3] != "gamma" {
		t.Fatalf("disjoint string[] mismatch: %v", outStrings)
	}

	// Craft Issue #269 aliasing attack on string[]:
	// 16 elements all pointing to the same 64-byte string at offset 16*32 = 512.
	// Total sub-buffer length = 512 + 32 + 64 = 608 bytes, but 16 * 64 = 1024 > 608!
	mStr := parsed.Methods["ManyStrings"]
	var attack []byte
	id := mStr.Id()
	attack = append(attack, id[:]...)
	w32 := packWordUint64(32)
	attack = append(attack, w32[:]...) // outer offset = 32
	w16 := packWordUint64(16)
	attack = append(attack, w16[:]...) // slice length = 16
	w512 := packWordUint64(512)
	for i := 0; i < 16; i++ {
		attack = append(attack, w512[:]...) // all 16 point to same payload!
	}
	w64 := packWordUint64(64)
	attack = append(attack, w64[:]...)
	attack = append(attack, bytes.Repeat([]byte{'A'}, 64)...)

	if err := parsed.UnpackMethod(&outStrings, "ManyStrings", attack); !errors.Is(err, ErrAliasedDynamicElements) {
		t.Fatalf("Quirk 5 violated: aliased string[] err = %v, want ErrAliasedDynamicElements", err)
	}

	// Same aliasing attack on bytes[]
	mBytes := parsed.Methods["ManyBytes"]
	attackBytes := append([]byte(nil), attack...)
	idB := mBytes.Id()
	copy(attackBytes[:4], idB[:])
	var outBytes [][]byte
	if err := parsed.UnpackMethod(&outBytes, "ManyBytes", attackBytes); !errors.Is(err, ErrAliasedDynamicElements) {
		t.Fatalf("Quirk 5 violated: aliased bytes[] err = %v, want ErrAliasedDynamicElements", err)
	}

	// Same aliasing attack on fixed array string[4]:
	// 4 elements pointing to same 96-byte string at offset 128; total output = 128+32+96 = 256, 4*96 = 384 > 256!
	mFixed := parsed.Methods["FixedStrings"]
	var attackFixed []byte
	idF := mFixed.Id()
	attackFixed = append(attackFixed, idF[:]...)
	w128 := packWordUint64(128)
	for i := 0; i < 4; i++ {
		attackFixed = append(attackFixed, w128[:]...)
	}
	w96 := packWordUint64(96)
	attackFixed = append(attackFixed, w96[:]...)
	attackFixed = append(attackFixed, bytes.Repeat([]byte{'B'}, 96)...)
	var outFixed [4]string
	if err := parsed.UnpackMethod(&outFixed, "FixedStrings", attackFixed); !errors.Is(err, ErrAliasedDynamicElements) {
		t.Fatalf("Quirk 5 violated: aliased string[4] err = %v, want ErrAliasedDynamicElements", err)
	}
}

func TestABIQuirk6MethodVariableGuardsAndTrailingBytes(t *testing.T) {
	t.Parallel()

	parsed, err := ParseJSON([]byte(`[
		{"type":"function","name":"Donate","inputs":[]},
		{"type":"function","name":"Fuse","inputs":[{"name":"beneficiary","type":"address"}]},
		{"type":"function","name":"Pair","inputs":[{"name":"a","type":"string"},{"name":"b","type":"string"}]},
		{"type":"variable","name":"networkInfo","inputs":[{"name":"networkClass","type":"uint32"},{"name":"id","type":"uint32"},{"name":"name","type":"string"},{"name":"contractAddress","type":"string"},{"name":"metadata","type":"string"},{"name":"tokenPairs","type":"bytes[]"}]}
	]`))
	if err != nil {
		t.Fatal(err)
	}

	// Empty method guards
	donateData, err := parsed.PackMethod("Donate")
	if err != nil || len(donateData) != 4 {
		t.Fatalf("PackMethod(Donate) = (%x, %v)", donateData, err)
	}
	if err := parsed.UnpackEmptyMethod("Donate", donateData); err != nil {
		t.Fatalf("UnpackEmptyMethod(Donate): %v", err)
	}
	if err := parsed.UnpackEmptyMethod("Donate", append(donateData, 0x00)); err == nil {
		t.Fatal("UnpackEmptyMethod must reject len != 4")
	}
	var unused any
	if err := parsed.UnpackMethod(&unused, "Donate", append(append([]byte(nil), donateData...), make([]byte, 32)...)); err == nil {
		t.Fatal("UnpackMethod must reject 0-input methods")
	}
	mDonate := parsed.Methods["Donate"]
	if trailing, err := HasTrailingBytes(&mDonate, donateData); err != nil || trailing {
		t.Fatalf("HasTrailingBytes(Donate canonical) = (%v, %v)", trailing, err)
	}
	if trailing, err := HasTrailingBytes(&mDonate, append(donateData, 0x00)); err != nil || !trailing {
		t.Fatalf("HasTrailingBytes(Donate +1B) = (%v, %v), want (true, nil)", trailing, err)
	}

	// Non-empty method guards (len <= 4 rejected)
	fuseData, err := parsed.PackMethod("Fuse", types.PillarContract)
	if err != nil {
		t.Fatal(err)
	}
	var ben types.Address
	if err := parsed.UnpackMethod(&ben, "Fuse", fuseData[:4]); err == nil {
		t.Fatal("UnpackMethod must reject len == 4")
	}
	if err := parsed.UnpackMethod(&ben, "Fuse", fuseData); err != nil || ben != types.PillarContract {
		t.Fatalf("UnpackMethod(Fuse) = (%v, %v)", ben, err)
	}

	// Trailing bytes detection on canonical vs +32B trailing words
	mFuse := parsed.Methods["Fuse"]
	if trailing, err := HasTrailingBytes(&mFuse, fuseData); err != nil || trailing {
		t.Fatalf("HasTrailingBytes(Fuse canonical) = (%v, %v)", trailing, err)
	}
	fuseTrailing := append(append([]byte(nil), fuseData...), make([]byte, 32)...)
	if trailing, err := HasTrailingBytes(&mFuse, fuseTrailing); err != nil || !trailing {
		t.Fatalf("HasTrailingBytes(Fuse +32B) = (%v, %v), want (true, nil)", trailing, err)
	}

	// Overlapping tuple strings (a and b point to same tail): canonical repack lengthens -> detected!
	mPair := parsed.Methods["Pair"]
	var aliasedPair []byte
	idPair := mPair.Id()
	aliasedPair = append(aliasedPair, idPair[:]...)
	w64 := packWordUint64(64)
	aliasedPair = append(aliasedPair, w64[:]...)
	aliasedPair = append(aliasedPair, w64[:]...)
	w5 := packWordUint64(5)
	aliasedPair = append(aliasedPair, w5[:]...)
	aliasedPair = append(aliasedPair, padRight32([]byte("hello"))...)
	if trailing, err := HasTrailingBytes(&mPair, aliasedPair); err != nil || !trailing {
		t.Fatalf("HasTrailingBytes(aliased pair) = (%v, %v), want (true, nil)", trailing, err)
	}

	// Variable pack/unpack + empty data rejection
	type netInfo struct {
		NetworkClass    uint32
		ID              uint32
		Name            string
		ContractAddress string
		Metadata        string
		TokenPairs      [][]byte
	}
	inNet := netInfo{
		NetworkClass:    2,
		ID:              1,
		Name:            "Ethereum",
		ContractAddress: "0x1234",
		Metadata:        "{}",
		TokenPairs:      [][]byte{{0x01, 0x02}, {}, {0xff}},
	}
	vBytes, err := parsed.PackVariable("networkInfo", inNet.NetworkClass, inNet.ID, inNet.Name, inNet.ContractAddress, inNet.Metadata, inNet.TokenPairs)
	if err != nil {
		t.Fatalf("PackVariable: %v", err)
	}
	var outNet netInfo
	if err := parsed.UnpackVariable(&outNet, "networkInfo", nil); err == nil {
		t.Fatal("UnpackVariable must reject empty data")
	}
	if err := parsed.UnpackVariable(&outNet, "networkInfo", vBytes); err != nil {
		t.Fatalf("UnpackVariable(networkInfo): %v", err)
	}
	if outNet.NetworkClass != inNet.NetworkClass || outNet.ID != inNet.ID ||
		outNet.Name != inNet.Name || len(outNet.TokenPairs) != 3 ||
		!bytes.Equal(outNet.TokenPairs[0], inNet.TokenPairs[0]) ||
		len(outNet.TokenPairs[1]) != 0 ||
		!bytes.Equal(outNet.TokenPairs[2], inNet.TokenPairs[2]) {
		t.Fatalf("networkInfo round-trip mismatch: got %+v", outNet)
	}
}

func TestABIDynamicArrayMultiArgTuples(t *testing.T) {
	t.Parallel()

	parsed, err := ParseJSON([]byte(`[
		{"type":"function","name":"PrefixScalar","inputs":[{"name":"x","type":"uint256"},{"name":"arr","type":"string[2]"}]},
		{"type":"function","name":"SuffixScalar","inputs":[{"name":"arr","type":"string[2]"},{"name":"x","type":"uint256"}]},
		{"type":"function","name":"SuffixString","inputs":[{"name":"arr","type":"string[2]"},{"name":"tail","type":"string"}]},
		{"type":"function","name":"MidBytesArr","inputs":[{"name":"tag","type":"uint8"},{"name":"blobs","type":"bytes[2]"},{"name":"addr","type":"address"}]},
		{"type":"function","name":"PrefixAlias","inputs":[{"name":"x","type":"uint256"},{"name":"arr","type":"string[4]"}]}
	]`))
	if err != nil {
		t.Fatal(err)
	}

	// 1. (uint256, string[2])
	type prefixStruct struct {
		X   common.Uint256
		Arr [2]string
	}
	in1 := prefixStruct{X: common.FromUint64(42), Arr: [2]string{"hello", "world"}}
	p1, err := parsed.PackMethod("PrefixScalar", in1.X, in1.Arr)
	if err != nil {
		t.Fatalf("PackMethod(PrefixScalar): %v", err)
	}
	var out1 prefixStruct
	if err := parsed.UnpackMethod(&out1, "PrefixScalar", p1); err != nil {
		t.Fatalf("UnpackMethod(PrefixScalar): %v", err)
	}
	if out1 != in1 {
		t.Fatalf("PrefixScalar mismatch: got %+v want %+v", out1, in1)
	}
	m1 := parsed.Methods["PrefixScalar"]
	if tr, err := HasTrailingBytes(&m1, p1); err != nil || tr {
		t.Fatalf("HasTrailingBytes(PrefixScalar canonical) = (%v, %v)", tr, err)
	}
	if tr, err := HasTrailingBytes(&m1, append(append([]byte(nil), p1...), make([]byte, 32)...)); err != nil || !tr {
		t.Fatalf("HasTrailingBytes(PrefixScalar +32B) = (%v, %v)", tr, err)
	}

	// 2. (string[2], uint256)
	type suffixStruct struct {
		Arr [2]string
		X   common.Uint256
	}
	in2 := suffixStruct{Arr: [2]string{"foo", "barbaz"}, X: common.FromUint64(999999)}
	p2, err := parsed.PackMethod("SuffixScalar", in2.Arr, in2.X)
	if err != nil {
		t.Fatalf("PackMethod(SuffixScalar): %v", err)
	}
	var out2 suffixStruct
	if err := parsed.UnpackMethod(&out2, "SuffixScalar", p2); err != nil {
		t.Fatalf("UnpackMethod(SuffixScalar): %v", err)
	}
	if out2 != in2 {
		t.Fatalf("SuffixScalar mismatch: got %+v want %+v", out2, in2)
	}
	m2 := parsed.Methods["SuffixScalar"]
	if tr, err := HasTrailingBytes(&m2, p2); err != nil || tr {
		t.Fatalf("HasTrailingBytes(SuffixScalar canonical) = (%v, %v)", tr, err)
	}

	// 3. (string[2], string)
	type strStrStruct struct {
		Arr  [2]string
		Tail string
	}
	in3 := strStrStruct{Arr: [2]string{"one", "two"}, Tail: "three"}
	p3, err := parsed.PackMethod("SuffixString", in3.Arr, in3.Tail)
	if err != nil {
		t.Fatalf("PackMethod(SuffixString): %v", err)
	}
	var out3 strStrStruct
	if err := parsed.UnpackMethod(&out3, "SuffixString", p3); err != nil {
		t.Fatalf("UnpackMethod(SuffixString): %v", err)
	}
	if out3 != in3 {
		t.Fatalf("SuffixString mismatch: got %+v want %+v", out3, in3)
	}
	m3 := parsed.Methods["SuffixString"]
	if tr, err := HasTrailingBytes(&m3, p3); err != nil || tr {
		t.Fatalf("HasTrailingBytes(SuffixString canonical) = (%v, %v)", tr, err)
	}

	// 4. (uint8, bytes[2], address)
	type midStruct struct {
		Tag   uint8
		Blobs [2][]byte
		Addr  types.Address
	}
	in4 := midStruct{Tag: 7, Blobs: [2][]byte{{0xde, 0xad}, {0xbe, 0xef, 0x01}}, Addr: types.BridgeContract}
	p4, err := parsed.PackMethod("MidBytesArr", in4.Tag, in4.Blobs, in4.Addr)
	if err != nil {
		t.Fatalf("PackMethod(MidBytesArr): %v", err)
	}
	var out4 midStruct
	if err := parsed.UnpackMethod(&out4, "MidBytesArr", p4); err != nil {
		t.Fatalf("UnpackMethod(MidBytesArr): %v", err)
	}
	if out4.Tag != in4.Tag || out4.Addr != in4.Addr ||
		!bytes.Equal(out4.Blobs[0], in4.Blobs[0]) || !bytes.Equal(out4.Blobs[1], in4.Blobs[1]) {
		t.Fatalf("MidBytesArr mismatch: got %+v want %+v", out4, in4)
	}

	// 5. Quirk 5 aliasing attack inside (uint256, string[4]):
	// head = 1*32 + 4*32 = 160; payload at 160 has len=96 + 96B body => total output 288B, 4*96 = 384 > 288!
	mAlias := parsed.Methods["PrefixAlias"]
	idA := mAlias.Id()
	var attack []byte
	attack = append(attack, idA[:]...)
	w1 := packWordUint64(1)
	attack = append(attack, w1[:]...)
	w160 := packWordUint64(160)
	for i := 0; i < 4; i++ {
		attack = append(attack, w160[:]...)
	}
	w96 := packWordUint64(96)
	attack = append(attack, w96[:]...)
	attack = append(attack, bytes.Repeat([]byte{'X'}, 96)...)
	var outAlias struct {
		X   common.Uint256
		Arr [4]string
	}
	if err := parsed.UnpackMethod(&outAlias, "PrefixAlias", attack); !errors.Is(err, ErrAliasedDynamicElements) {
		t.Fatalf("PrefixAlias err = %v, want ErrAliasedDynamicElements", err)
	}
}

func TestABINarrowIntegerBigIntAndUint256Bounds(t *testing.T) {
	t.Parallel()

	parsed, err := ParseJSON([]byte(`[
		{"type":"function","name":"U8","inputs":[{"name":"v","type":"uint8"}]},
		{"type":"function","name":"U64","inputs":[{"name":"v","type":"uint64"}]},
		{"type":"function","name":"I8","inputs":[{"name":"v","type":"int8"}]},
		{"type":"function","name":"I64","inputs":[{"name":"v","type":"int64"}]}
	]`))
	if err != nil {
		t.Fatal(err)
	}

	// uint8 bounds: [0, 255]
	if p, err := parsed.PackMethod("U8", big.NewInt(255)); err != nil || p[35] != 255 || p[34] != 0 {
		t.Fatalf("U8(big 255) = (%x, %v)", p, err)
	}
	if p, err := parsed.PackMethod("U8", common.FromUint64(255)); err != nil || p[35] != 255 {
		t.Fatalf("U8(Uint256 255) = (%x, %v)", p, err)
	}
	for _, bad := range []any{big.NewInt(-1), big.NewInt(256), big.NewInt(300), common.FromUint64(256), common.FromUint64(300)} {
		if _, err := parsed.PackMethod("U8", bad); err == nil {
			t.Fatalf("U8 unexpectedly accepted out-of-range value %T(%v)", bad, bad)
		}
	}

	// uint64 bounds: [0, 2^64-1]
	u64Max := new(big.Int).SetUint64(math.MaxUint64)
	if _, err := parsed.PackMethod("U64", u64Max); err != nil {
		t.Fatalf("U64(MaxUint64 big): %v", err)
	}
	if _, err := parsed.PackMethod("U64", common.FromUint64(math.MaxUint64)); err != nil {
		t.Fatalf("U64(MaxUint64 Uint256): %v", err)
	}
	u64Over := new(big.Int).Add(u64Max, big.NewInt(1))
	if _, err := parsed.PackMethod("U64", u64Over); err == nil {
		t.Fatal("U64 accepted 2^64 *big.Int")
	}
	if _, err := parsed.PackMethod("U64", common.Uint256{0, 1, 0, 0}); err == nil {
		t.Fatal("U64 accepted 2^64 Uint256")
	}

	// int8 bounds: [-128, 127]
	if p, err := parsed.PackMethod("I8", big.NewInt(-128)); err != nil || p[4] != 0xff || p[35] != 0x80 {
		t.Fatalf("I8(-128) = (%x, %v)", p, err)
	}
	if p, err := parsed.PackMethod("I8", big.NewInt(127)); err != nil || p[35] != 127 {
		t.Fatalf("I8(127) = (%x, %v)", p, err)
	}
	if _, err := parsed.PackMethod("I8", common.FromUint64(127)); err != nil {
		t.Fatalf("I8(Uint256 127): %v", err)
	}
	for _, bad := range []any{big.NewInt(-129), big.NewInt(-200), big.NewInt(128), big.NewInt(200), common.FromUint64(128), common.FromUint64(200)} {
		if _, err := parsed.PackMethod("I8", bad); err == nil {
			t.Fatalf("I8 unexpectedly accepted out-of-range value %T(%v)", bad, bad)
		}
	}

	// int64 bounds: [-2^63, 2^63-1]
	if _, err := parsed.PackMethod("I64", big.NewInt(math.MinInt64)); err != nil {
		t.Fatalf("I64(MinInt64): %v", err)
	}
	if _, err := parsed.PackMethod("I64", big.NewInt(math.MaxInt64)); err != nil {
		t.Fatalf("I64(MaxInt64): %v", err)
	}
	i64Over := new(big.Int).Add(big.NewInt(math.MaxInt64), big.NewInt(1))
	i64Under := new(big.Int).Sub(big.NewInt(math.MinInt64), big.NewInt(1))
	if _, err := parsed.PackMethod("I64", i64Over); err == nil {
		t.Fatal("I64 accepted MaxInt64+1")
	}
	if _, err := parsed.PackMethod("I64", i64Under); err == nil {
		t.Fatal("I64 accepted MinInt64-1")
	}
	if _, err := parsed.PackMethod("I64", common.FromUint64(uint64(math.MaxInt64)+1)); err == nil {
		t.Fatal("I64 accepted Uint256(MaxInt64+1)")
	}
}

func TestABIUnpackRejectsNonEmptyInterfaceSliceWithoutPanic(t *testing.T) {
	t.Parallel()

	parsed, err := ParseJSON([]byte(`[{"type":"function","name":"Fuse","inputs":[{"name":"beneficiary","type":"address"}]}]`))
	if err != nil {
		t.Fatal(err)
	}
	data, err := parsed.PackMethod("Fuse", types.PlasmaContract)
	if err != nil {
		t.Fatal(err)
	}

	// *[]any succeeds
	var anySlice []any
	if err := parsed.UnpackMethod(&anySlice, "Fuse", data); err != nil || len(anySlice) != 1 || anySlice[0] != types.PlasmaContract {
		t.Fatalf("UnpackMethod(*[]any) = (%v, %v)", anySlice, err)
	}

	// *[]fmt.Stringer and *[]error must return an error cleanly without panicking!
	var stringers []fmt.Stringer
	if err := parsed.UnpackMethod(&stringers, "Fuse", data); err == nil {
		t.Fatal("expected error when unpacking into *[]fmt.Stringer")
	}
	var errs []error
	if err := parsed.UnpackMethod(&errs, "Fuse", data); err == nil {
		t.Fatal("expected error when unpacking into *[]error")
	}
}
