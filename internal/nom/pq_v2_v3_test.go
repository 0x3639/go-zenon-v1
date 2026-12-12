package nom_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"strings"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/codec/proto"
	"github.com/0x3639/go-zenon-v1/internal/codec/rlp"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func sampleV2UserBlock() *nom.AccountBlock {
	pk := make([]byte, crypto.WireMLDSA44PubSize)
	pk[0] = crypto.AlgMLDSA44
	for i := 1; i < len(pk); i++ {
		pk[i] = byte((i*37 + 11) & 0xff)
	}
	sig := make([]byte, crypto.WireMLDSA44SigSize)
	sig[0] = crypto.AlgMLDSA44
	for i := 1; i < len(sig); i++ {
		sig[i] = byte((i*53 + 7) & 0xff)
	}
	proof := make([]byte, 512)
	proof[0] = crypto.AlgProofWHIRSha3V1
	for i := 1; i < len(proof); i++ {
		proof[i] = byte((i*19 + 3) & 0xff)
	}
	equix := make([]byte, crypto.EquiXSolutionSize)
	for i := range equix {
		equix[i] = byte(0xa0 + i)
	}
	addr, err := types.DerivePQAddressFromWire(pk)
	if err != nil {
		panic(err)
	}
	blk := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeUserSend,
		PreviousHash:         types.Hash{0x12, 0x34},
		Height:               7,
		MomentumAcknowledged: types.HashHeight{Hash: types.Hash{0xaa, 0xbb}, Height: 42},
		Address:              addr,
		ToAddress:            types.AuthRegistryContract,
		Amount:               common.FromUint64(123_456),
		TokenStandard:        types.ZnnTokenStandard,
		FromBlockHash:        types.ZeroHash,
		Data:                 []byte{0xeb, 0x35, 0xf1, 0x42},
		FusedPlasma:          52_500,
		Difficulty:           1 << 16,
		Nonce:                nom.Nonce{Data: [8]byte{1, 2, 3, 4, 5, 6, 7, 8}},
		BasePlasma:           73_500,
		TotalPlasma:          126_000,
		ChangesHash:          types.Hash{0xcc, 0xdd},
		PublicKey:            pk,
		Signature:            sig,
		ProofWitness:         proof,
		EquiXSolution:        equix,
	}
	blk.Hash = blk.ComputeHash()
	return blk
}

func TestAccountBlockV2HashAndWitnessCommitment(t *testing.T) {
	v2 := sampleV2UserBlock()
	baseHash := v2.ComputeHash()
	baseWC := v2.WitnessCommitment()

	// ComputeHash() must stay 100% invariant to all 4 witness fields (306B header-only).
	mut := v2.Copy()
	mut.PublicKey[10] ^= 0xff
	mut.Signature[10] ^= 0xff
	mut.ProofWitness[10] ^= 0xff
	mut.EquiXSolution[3] ^= 0xff
	if got := mut.ComputeHash(); got != baseHash {
		t.Fatalf("ComputeHash changed when mutating uncommitted witness fields: %s != %s", got, baseHash)
	}
	if mut.WitnessCommitment() == baseWC {
		t.Fatal("WitnessCommitment did not change after witness mutation")
	}

	// M12: changing Version 1 <-> 2 MUST change ComputeHash().
	asV1 := v2.Copy()
	asV1.Version = 1
	if asV1.ComputeHash() == baseHash {
		t.Fatal("Version=1 and Version=2 produced identical ComputeHash()")
	}

	// Length framing (LP(x) = be_u32(len(x))||x) prevents boundary shift collisions.
	a := &nom.AccountBlock{Version: 2, PublicKey: []byte{0xaa, 0xbb}, Signature: []byte{}}
	b := &nom.AccountBlock{Version: 2, PublicKey: []byte{0xaa}, Signature: []byte{0xbb}}
	if a.WitnessCommitment() == b.WitnessCommitment() {
		t.Fatal("WitnessCommitment collided across adjacent field boundary shift")
	}

	// Zero heap allocations on WitnessCommitment() and Momentum v3 ComputeHash().
	allocs := testing.AllocsPerRun(100, func() {
		_ = v2.WitnessCommitment()
	})
	if allocs != 0 {
		t.Fatalf("WitnessCommitment allocs = %.1f, want 0", allocs)
	}
}

func TestAccountBlockV2CodecsAndStrippedStorage(t *testing.T) {
	t.Parallel()

	v2 := sampleV2UserBlock()

	// 1. Full Protobuf round-trip (tags 24, 25).
	rawProto, err := v2.SerializeProto()
	if err != nil {
		t.Fatalf("SerializeProto: %v", err)
	}
	decProto, err := nom.DeserializeAccountBlockProto(rawProto)
	if err != nil {
		t.Fatalf("DeserializeAccountBlockProto: %v", err)
	}
	if !v2.EqualBytes(decProto) || decProto.HasStoredWitnessCommitment {
		t.Fatal("SerializeProto round-trip mismatch")
	}

	// 2. Stripped-body storage Protobuf: Version==1 is 100% byte-identical to SerializeProto();
	// Version==2 strips tags 22..25 and writes tag 26 (WitnessCommitment).
	v1 := v2.Copy()
	v1.Version = 1
	v1.PublicKey = bytes.Repeat([]byte{0x11}, 32)
	v1.Signature = bytes.Repeat([]byte{0x22}, 64)
	v1.ProofWitness = nil
	v1.EquiXSolution = nil
	v1.Hash = v1.ComputeHash()

	v1Full, err := v1.SerializeProto()
	if err != nil {
		t.Fatalf("v1 SerializeProto: %v", err)
	}
	v1Stripped, err := v1.SerializeStrippedBodyProto()
	if err != nil {
		t.Fatalf("v1 SerializeStrippedBodyProto: %v", err)
	}
	if !bytes.Equal(v1Full, v1Stripped) {
		t.Fatal("Version=1 SerializeStrippedBodyProto differed from Phase-0 SerializeProto")
	}

	// Nested ContractReceive (v2) with ContractSend descendant (v2) + v2 user block.
	desc := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeContractSend,
		Height:               1,
		Address:              types.AuthRegistryContract,
		ToAddress:            v2.Address,
		TokenStandard:        types.ZnnTokenStandard,
		MomentumAcknowledged: v2.MomentumAcknowledged,
		ChangesHash:          types.Hash{0xee},
	}
	desc.Hash = desc.ComputeHash()
	v2WithDesc := v2.Copy()
	v2WithDesc.DescendantBlocks = []*nom.AccountBlock{desc}
	v2WithDesc.Hash = v2WithDesc.ComputeHash()

	stripped, err := v2WithDesc.SerializeStrippedBodyProto()
	if err != nil {
		t.Fatalf("v2 SerializeStrippedBodyProto: %v", err)
	}
	if len(stripped) >= len(rawProto) {
		t.Fatalf("stripped v2 proto (%d B) was not smaller than full witness proto (%d B)", len(stripped), len(rawProto))
	}
	decStripped, err := nom.DeserializeAccountBlockProto(stripped)
	if err != nil {
		t.Fatalf("DeserializeAccountBlockProto(stripped): %v", err)
	}
	if !decStripped.HasStoredWitnessCommitment || decStripped.StoredWitnessCommitment != v2WithDesc.WitnessCommitment() {
		t.Fatalf("stripped tag 26 commitment = (%v, %s), want (true, %s)",
			decStripped.HasStoredWitnessCommitment, decStripped.StoredWitnessCommitment, v2WithDesc.WitnessCommitment())
	}
	if len(decStripped.PublicKey) != 0 || len(decStripped.Signature) != 0 ||
		len(decStripped.ProofWitness) != 0 || len(decStripped.EquiXSolution) != 0 {
		t.Fatal("stripped v2 proto still carried raw witness bytes")
	}
	// Re-serializing an already-stripped block via SerializeStrippedBodyProto must be byte-identical.
	restripped, err := decStripped.SerializeStrippedBodyProto()
	if err != nil {
		t.Fatalf("re-strip SerializeStrippedBodyProto: %v", err)
	}
	if !bytes.Equal(stripped, restripped) {
		t.Fatal("re-serializing stripped v2 block changed bytes")
	}

	// Reject malformed mixed tag 26 + raw witness tag 22.
	mixed := append([]byte(nil), stripped...)
	mixed = proto.AppendTagBytes(mixed, 22, []byte{0x01})
	if _, err := nom.DeserializeAccountBlockProto(mixed); !errors.Is(err, nom.ErrInvalidAccountBlock) {
		t.Fatalf("mixed tag 26 + tag 22 err = %v, want ErrInvalidAccountBlock", err)
	}
	// Reject tag 24 on Version=1.
	v1WithTag24 := append([]byte(nil), v1Full...)
	v1WithTag24 = proto.AppendTagBytes(v1WithTag24, 24, []byte{0x10})
	if _, err := nom.DeserializeAccountBlockProto(v1WithTag24); !errors.Is(err, nom.ErrInvalidAccountBlock) {
		t.Fatalf("Version=1 with tag 24 err = %v, want ErrInvalidAccountBlock", err)
	}
	// Reject duplicate tags 22..25 on Version=2 and duplicate tag 26 on stripped Version=2 (L-2).
	for _, dupTag := range []int32{22, 23, 24, 25} {
		dupProto := append([]byte(nil), rawProto...)
		dupProto = proto.AppendTagBytes(dupProto, dupTag, []byte{0x01})
		if _, err := nom.DeserializeAccountBlockProto(dupProto); !errors.Is(err, nom.ErrInvalidAccountBlock) {
			t.Fatalf("duplicate tag %d err = %v, want ErrInvalidAccountBlock", dupTag, err)
		}
	}
	dupTag26 := append([]byte(nil), stripped...)
	dupTag26 = proto.AppendTagBytes(dupTag26, 26, make([]byte, 32))
	if _, err := nom.DeserializeAccountBlockProto(dupTag26); !errors.Is(err, nom.ErrInvalidAccountBlock) {
		t.Fatalf("duplicate tag 26 err = %v, want ErrInvalidAccountBlock", err)
	}

	// 3. Strict Versioned RLP Arity (F-07): v1 = exact 22 elems, v2 = exact 24 elems.
	v1RLP, err := v1.EncodeRLP()
	if err != nil {
		t.Fatalf("v1 EncodeRLP: %v", err)
	}
	v2RLP, err := v2WithDesc.EncodeRLP()
	if err != nil {
		t.Fatalf("v2 EncodeRLP: %v", err)
	}
	decV2RLP, err := nom.DecodeAccountBlockRLP(v2RLP)
	if err != nil {
		t.Fatalf("DecodeAccountBlockRLP(v2): %v", err)
	}
	if !v2WithDesc.EqualBytes(decV2RLP) {
		t.Fatal("v2 RLP round-trip mismatch")
	}

	// Mutate v1 RLP list to 23 elements -> must fail on Version=1.
	v1Inner, _, err := rlp.SplitList(v1RLP)
	if err != nil {
		t.Fatalf("SplitList(v1RLP): %v", err)
	}
	v1Extra := rlp.AppendList(nil, append(append([]byte(nil), v1Inner...), 0x80))
	if _, err := nom.DecodeAccountBlockRLP(v1Extra); !errors.Is(err, nom.ErrInvalidAccountBlockRLP) {
		t.Fatalf("23-element v1 RLP err = %v, want ErrInvalidAccountBlockRLP", err)
	}

	// Mutate v1 22-element RLP header version from 1 -> 2 (making a 22-element v2 list) -> must fail!
	v2With22Elems := rlp.AppendList(nil, append([]byte{0x02}, v1Inner[1:]...))
	if _, err := nom.DecodeAccountBlockRLP(v2With22Elems); !errors.Is(err, nom.ErrInvalidAccountBlockRLP) {
		t.Fatalf("22-element v2 RLP err = %v, want ErrInvalidAccountBlockRLP", err)
	}
	// 23-element v2 list -> must fail!
	v2With23Elems := rlp.AppendList(nil, append(append([]byte{0x02}, v1Inner[1:]...), 0x80))
	if _, err := nom.DecodeAccountBlockRLP(v2With23Elems); !errors.Is(err, nom.ErrInvalidAccountBlockRLP) {
		t.Fatalf("23-element v2 RLP err = %v, want ErrInvalidAccountBlockRLP", err)
	}
	// 25-element v2 list -> must fail!
	v2Inner, _, err := rlp.SplitList(v2RLP)
	if err != nil {
		t.Fatalf("SplitList(v2RLP): %v", err)
	}
	v2With25Elems := rlp.AppendList(nil, append(append([]byte(nil), v2Inner...), 0x80))
	if _, err := nom.DecodeAccountBlockRLP(v2With25Elems); !errors.Is(err, nom.ErrInvalidAccountBlockRLP) {
		t.Fatalf("25-element v2 RLP err = %v, want ErrInvalidAccountBlockRLP", err)
	}

	// 4. JSON: v1 omits proofWitness/equiXSolution; v2 emits & round-trips them.
	v1JSON, err := json.Marshal(v1)
	if err != nil {
		t.Fatalf("v1 json.Marshal: %v", err)
	}
	if strings.Contains(string(v1JSON), "proofWitness") || strings.Contains(string(v1JSON), "equiXSolution") {
		t.Fatalf("Version=1 JSON unexpectedly contained v2 fields: %s", v1JSON)
	}
	v2JSON, err := json.Marshal(v2WithDesc)
	if err != nil {
		t.Fatalf("v2 json.Marshal: %v", err)
	}
	if !strings.Contains(string(v2JSON), `"proofWitness"`) || !strings.Contains(string(v2JSON), `"equiXSolution"`) {
		t.Fatalf("Version=2 JSON missing v2 witness fields: %s", v2JSON)
	}
	var decV2JSON nom.AccountBlock
	if err := json.Unmarshal(v2JSON, &decV2JSON); err != nil {
		t.Fatalf("v2 json.Unmarshal: %v", err)
	}
	if !v2WithDesc.EqualBytes(&decV2JSON) {
		t.Fatal("v2 JSON round-trip mismatch")
	}

	// L-5 / LOW-3: v1 JSON containing unknown/injected proofWitness or equiXSolution keys
	// (including non-base64/numeric values or keys appearing before "version")
	// must ignore them completely so the decoded v1 block matches legacy decoder behavior.
	v1WithInjectedV2Keys := `{"proofWitness":123,"equiXSolution":"!!!not-base64!!!",` + string(v1JSON[1:len(v1JSON)-1]) + `}`
	var decV1Injected nom.AccountBlock
	if err := json.Unmarshal([]byte(v1WithInjectedV2Keys), &decV1Injected); err != nil {
		t.Fatalf("v1 json.Unmarshal with malformed injected v2 keys: %v", err)
	}
	if len(decV1Injected.ProofWitness) != 0 || len(decV1Injected.EquiXSolution) != 0 {
		t.Fatal("v1 UnmarshalJSON retained v2 witness fields")
	}
	if _, err := decV1Injected.EncodeRLP(); err != nil {
		t.Fatalf("v1 EncodeRLP failed after UnmarshalJSON: %v", err)
	}
}

func TestValidateAccountBlockWitnessCapsExhaustive(t *testing.T) {
	t.Parallel()

	base := sampleV2UserBlock()
	if err := nom.ValidateAccountBlockWitnessCaps(base); err != nil {
		t.Fatalf("valid v2 block rejected: %v", err)
	}

	// Cached-PK repeat v2 block (PublicKey omitted, Signature non-empty).
	cachedPK := base.Copy()
	cachedPK.PublicKey = nil
	if err := nom.ValidateAccountBlockWitnessCaps(cachedPK); err != nil {
		t.Fatalf("cached-PK v2 block rejected: %v", err)
	}

	// All 5 wire signature suites {0x00, 0x01, 0x02, 0x03, 0x81}.
	for _, alg := range []uint8{
		crypto.AlgEd25519,
		crypto.AlgMLDSA44,
		crypto.AlgFNDSA512,
		crypto.AlgSLHDSA128s,
		crypto.AlgHybridEdMLDSA44,
	} {
		pkSz, _ := crypto.ExpectedWirePubKeySize(alg)
		sigSz, _ := crypto.ExpectedWireSigSize(alg)
		b := base.Copy()
		b.PublicKey = make([]byte, pkSz)
		b.PublicKey[0] = alg
		b.Signature = make([]byte, sigSz)
		b.Signature[0] = alg
		if err := nom.ValidateAccountBlockWitnessCaps(b); err != nil {
			t.Fatalf("alg 0x%02x valid sizes (%d, %d) rejected: %v", alg, pkSz, sigSz, err)
		}
	}

	// Invalid cases.
	badCases := []struct {
		name string
		mut  func(b *nom.AccountBlock)
	}{
		{"pk_sig_alg_mismatch", func(b *nom.AccountBlock) {
			b.PublicKey = make([]byte, crypto.WireEd25519PubSize)
			b.PublicKey[0] = crypto.AlgEd25519
		}},
		{"wrong_pk_len", func(b *nom.AccountBlock) { b.PublicKey = b.PublicKey[:len(b.PublicKey)-1] }},
		{"empty_user_sig", func(b *nom.AccountBlock) { b.Signature = nil }},
		{"wrong_sig_len", func(b *nom.AccountBlock) { b.Signature = append(b.Signature, 0) }},
		{"proof_wrong_recipient", func(b *nom.AccountBlock) { b.ToAddress = types.PillarContract }},
		{"proof_on_receive", func(b *nom.AccountBlock) { b.BlockType = nom.BlockTypeUserReceive }},
		{"proof_wrong_alg", func(b *nom.AccountBlock) { b.ProofWitness[0] = 0x99 }},
		{"proof_over_128KiB", func(b *nom.AccountBlock) {
			b.ProofWitness = make([]byte, crypto.MaxSingleProofWitnessBytes+1)
			b.ProofWitness[0] = crypto.AlgProofWHIRSha3V1
		}},
		{"equix_missing_when_diff_gt_0", func(b *nom.AccountBlock) { b.EquiXSolution = nil }},
		{"equix_present_when_diff_eq_0", func(b *nom.AccountBlock) { b.Difficulty = 0 }},
		{"equix_wrong_len", func(b *nom.AccountBlock) { b.EquiXSolution = make([]byte, 15) }},
		{"embedded_with_sig", func(b *nom.AccountBlock) {
			b.Address = types.PillarContract
			b.PublicKey = nil
			b.ProofWitness = nil
			b.Difficulty = 0
			b.EquiXSolution = nil
		}},
		{"v1_with_proof", func(b *nom.AccountBlock) {
			b.Version = 1
			b.EquiXSolution = nil
		}},
	}
	for _, tc := range badCases {
		b := base.Copy()
		tc.mut(b)
		if err := nom.ValidateAccountBlockWitnessCaps(b); err == nil {
			t.Fatalf("%s: expected error from ValidateAccountBlockWitnessCaps, got nil", tc.name)
		}
	}

	// M-2 & L-1: ValidateAccountBlockWitnessCaps MUST descend recursively into
	// nested DescendantBlocks, even when the parent block is Version == 1!
	v1Parent := &nom.AccountBlock{
		Version:         1,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeContractReceive,
		Height:          2,
		Address:         types.PillarContract,
		DescendantBlocks: []*nom.AccountBlock{{
			Version:         2,
			ChainIdentifier: 1,
			BlockType:       nom.BlockTypeContractSend,
			Height:          1,
			Address:         types.PillarContract,
			Signature:       []byte{0x01, 0x02}, // forbidden on ContractSend
		}},
	}
	if err := nom.ValidateAccountBlockWitnessCaps(v1Parent); err == nil {
		t.Fatal("ValidateAccountBlockWitnessCaps missed invalid v2 descendant under v1 parent")
	}
}

func TestMomentumV3HashAndCodecs(t *testing.T) {
	m3 := &nom.Momentum{
		Version:         3,
		ChainIdentifier: 1,
		PreviousHash:    types.Hash{0x01, 0x02},
		Height:          100,
		TimestampUnix:   1_750_000_000,
		Data:            nil,
		Content: nom.MomentumContent{
			{Address: types.Address{0x02, 0xaa}, HashHeight: types.HashHeight{Hash: types.Hash{0x99}, Height: 3}},
		},
		ChangesHash:     types.Hash{0x44, 0x55},
		PublicKey:       bytes.Repeat([]byte{0x01}, crypto.WireMLDSA44PubSize),
		Signature:       bytes.Repeat([]byte{0x01}, crypto.WireMLDSA44SigSize),
		NextFusionPrice: 0, // intentionally 0 to verify F-07 no-trim 14-elem RLP!
		NextWorkPrice:   0,
		StateRoot:       types.Hash{0xde, 0xad, 0xbe, 0xef},
	}
	m3.Hash = m3.ComputeHash()

	allocs := testing.AllocsPerRun(100, func() {
		_ = m3.ComputeHash()
	})
	if allocs != 0 {
		t.Fatalf("Momentum v3 ComputeHash allocs = %.1f, want 0", allocs)
	}

	// Mutating StateRoot MUST change Momentum v3 ComputeHash(), whereas on v2 it does not.
	m3Alt := m3.Copy()
	m3Alt.StateRoot[31] ^= 0x01
	if m3Alt.ComputeHash() == m3.Hash {
		t.Fatal("Momentum v3 ComputeHash did not commit to StateRoot")
	}

	// Protobuf round-trip (tag 14) including header-only decoder.
	rawProto, err := m3.SerializeProto()
	if err != nil {
		t.Fatalf("m3 SerializeProto: %v", err)
	}
	decProto, err := nom.DeserializeMomentumProto(rawProto)
	if err != nil {
		t.Fatalf("DeserializeMomentumProto: %v", err)
	}
	if decProto.StateRoot != m3.StateRoot || decProto.Hash != m3.Hash {
		t.Fatalf("m3 Proto round-trip StateRoot=%s, want %s", decProto.StateRoot, m3.StateRoot)
	}
	hdrProto, err := nom.DeserializeMomentumHeaderProto(rawProto)
	if err != nil {
		t.Fatalf("DeserializeMomentumHeaderProto: %v", err)
	}
	if hdrProto.StateRoot != m3.StateRoot || hdrProto.Content != nil {
		t.Fatal("m3 HeaderProto round-trip mismatch")
	}

	// Version < 3 with non-zero StateRoot must fail SerializeProto & EncodeRLP,
	// AND raw wire Protobuf must reject tag 14 on Version < 3 and require tag 14 on Version >= 3 (M-2).
	m2Bad := m3.Copy()
	m2Bad.Version = 2
	if _, err := m2Bad.SerializeProto(); !errors.Is(err, nom.ErrInvalidMomentumProto) {
		t.Fatalf("v2 with StateRoot SerializeProto err = %v, want ErrInvalidMomentumProto", err)
	}
	if _, err := m2Bad.EncodeRLP(); !errors.Is(err, nom.ErrInvalidMomentumRLP) {
		t.Fatalf("v2 with StateRoot EncodeRLP err = %v, want ErrInvalidMomentumRLP", err)
	}
	m2Clean := m3.Copy()
	m2Clean.Version = 2
	m2Clean.StateRoot = types.ZeroHash
	m2Proto, err := m2Clean.SerializeProto()
	if err != nil {
		t.Fatalf("m2Clean.SerializeProto: %v", err)
	}
	// Strip tag 14 from v3 by replacing version tag (1, varint 2 -> 3) on m2Proto: v3 missing tag 14 MUST fail!
	v3MissingTag14 := append([]byte{0x08, 0x03}, m2Proto[2:]...)
	if _, err := nom.DeserializeMomentumProto(v3MissingTag14); !errors.Is(err, nom.ErrInvalidMomentumProto) {
		t.Fatalf("v3 proto missing tag 14 err = %v, want ErrInvalidMomentumProto", err)
	}
	// Append tag 14 onto v2Proto: v2 carrying tag 14 MUST fail!
	v2WithTag14 := proto.AppendTagBytes(append([]byte(nil), m2Proto...), 14, nom.AppendHashProto(nil, types.Hash{0xaa}))
	if _, err := nom.DeserializeMomentumProto(v2WithTag14); !errors.Is(err, nom.ErrInvalidMomentumProto) {
		t.Fatalf("v2 proto carrying tag 14 err = %v, want ErrInvalidMomentumProto", err)
	}
	// Duplicate tag 14 on v3 MUST fail!
	v3DupTag14 := proto.AppendTagBytes(append([]byte(nil), rawProto...), 14, nom.AppendHashProto(nil, m3.StateRoot))
	if _, err := nom.DeserializeMomentumProto(v3DupTag14); !errors.Is(err, nom.ErrInvalidMomentumProto) {
		t.Fatalf("v3 proto duplicate tag 14 err = %v, want ErrInvalidMomentumProto", err)
	}

	// Strict 14-element RLP arity on Version >= 3 even when prices == 0 (F-07).
	rawRLP, err := m3.EncodeRLP()
	if err != nil {
		t.Fatalf("m3 EncodeRLP: %v", err)
	}
	decRLP, err := nom.DecodeMomentumRLP(rawRLP)
	if err != nil {
		t.Fatalf("DecodeMomentumRLP(m3): %v", err)
	}
	if decRLP.StateRoot != m3.StateRoot || decRLP.NextFusionPrice != 0 || decRLP.NextWorkPrice != 0 {
		t.Fatalf("m3 RLP round-trip mismatch: %+v", decRLP)
	}

	// Verify 11-, 12-, 13-, and 15-element RLP lists are all rejected when Version == 3!
	m1 := m3.Copy()
	m1.Version = 1
	m1.StateRoot = types.ZeroHash
	m1RLP11, err := m1.EncodeRLP()
	if err != nil {
		t.Fatalf("m1 EncodeRLP: %v", err)
	}
	m1Inner, _, err := rlp.SplitList(m1RLP11)
	if err != nil {
		t.Fatalf("SplitList(m1): %v", err)
	}
	v3Elems11 := rlp.AppendList(nil, append([]byte{0x03}, m1Inner[1:]...))
	if _, err := nom.DecodeMomentumRLP(v3Elems11); !errors.Is(err, nom.ErrInvalidMomentumRLP) {
		t.Fatalf("11-elem v3 RLP err = %v, want ErrInvalidMomentumRLP", err)
	}
	v3Elems13 := rlp.AppendList(nil, append(append([]byte{0x03}, m1Inner[1:]...), 0x80, 0x80))
	if _, err := nom.DecodeMomentumRLP(v3Elems13); !errors.Is(err, nom.ErrInvalidMomentumRLP) {
		t.Fatalf("13-elem v3 RLP err = %v, want ErrInvalidMomentumRLP", err)
	}
	m3Inner, _, err := rlp.SplitList(rawRLP)
	if err != nil {
		t.Fatalf("SplitList(m3): %v", err)
	}
	v3Elems15 := rlp.AppendList(nil, append(append([]byte(nil), m3Inner...), 0x80))
	if _, err := nom.DecodeMomentumRLP(v3Elems15); !errors.Is(err, nom.ErrInvalidMomentumRLP) {
		t.Fatalf("15-elem v3 RLP err = %v, want ErrInvalidMomentumRLP", err)
	}

	// JSON: v1/v2 omit "stateRoot"; v3 emits & round-trips "stateRoot".
	m1JSON, err := json.Marshal(m1)
	if err != nil {
		t.Fatalf("m1 json.Marshal: %v", err)
	}
	if strings.Contains(string(m1JSON), "stateRoot") {
		t.Fatalf("Version=1 Momentum JSON unexpectedly contained stateRoot: %s", m1JSON)
	}
	m3JSON, err := json.Marshal(m3)
	if err != nil {
		t.Fatalf("m3 json.Marshal: %v", err)
	}
	if !strings.Contains(string(m3JSON), `"stateRoot"`) {
		t.Fatalf("Version=3 Momentum JSON missing stateRoot: %s", m3JSON)
	}
	var decJSON nom.Momentum
	if err := json.Unmarshal(m3JSON, &decJSON); err != nil {
		t.Fatalf("m3 json.Unmarshal: %v", err)
	}
	if decJSON.StateRoot != m3.StateRoot {
		t.Fatalf("m3 JSON StateRoot = %s, want %s", decJSON.StateRoot, m3.StateRoot)
	}

	// L-5 / LOW-3: v1/v2 JSON containing injected "stateRoot" (even malformed or before "version")
	// must ignore it so legacy decoding and EncodeRLP/SerializeProto succeed.
	m1Injected := `{"stateRoot":12345,` + string(m1JSON[1:len(m1JSON)-1]) + `}`
	var decM1Injected nom.Momentum
	if err := json.Unmarshal([]byte(m1Injected), &decM1Injected); err != nil {
		t.Fatalf("m1 json.Unmarshal with malformed injected stateRoot: %v", err)
	}
	if decM1Injected.StateRoot != types.ZeroHash {
		t.Fatalf("v1 UnmarshalJSON retained StateRoot %s", decM1Injected.StateRoot)
	}
	if _, err := decM1Injected.EncodeRLP(); err != nil {
		t.Fatalf("v1 Momentum EncodeRLP failed after UnmarshalJSON: %v", err)
	}
}

func FuzzAccountBlockV2RLPAndProto(f *testing.F) {
	v2 := sampleV2UserBlock()
	if raw, err := v2.EncodeRLP(); err == nil {
		f.Add(raw)
	}
	if raw, err := v2.SerializeProto(); err == nil {
		f.Add(raw)
	}
	if raw, err := v2.SerializeStrippedBodyProto(); err == nil {
		f.Add(raw)
	}
	f.Fuzz(func(t *testing.T, data []byte) {
		if blk, err := nom.DecodeAccountBlockRLP(data); err == nil {
			re, encErr := blk.EncodeRLP()
			if encErr != nil {
				t.Fatalf("EncodeRLP failed after valid DecodeAccountBlockRLP: %v", encErr)
			}
			if !bytes.Equal(re, data) {
				t.Fatalf("non-canonical RLP accepted by DecodeAccountBlockRLP")
			}
		}
		if blk, err := nom.DeserializeAccountBlockProto(data); err == nil {
			if blk.HasStoredWitnessCommitment {
				_, _ = blk.SerializeStrippedBodyProto()
			} else {
				_, _ = blk.SerializeProto()
			}
		}
		_, _ = nom.DecodeWitnessSidecar(data)
	})
}

func FuzzMomentumV3RLPAndProto(f *testing.F) {
	m3 := &nom.Momentum{
		Version:         3,
		ChainIdentifier: 1,
		Hash:            types.Hash{0x01},
		PreviousHash:    types.Hash{0x02},
		Height:          5,
		TimestampUnix:   1000,
		ChangesHash:     types.Hash{0x03},
		StateRoot:       types.Hash{0x04},
	}
	if raw, err := m3.EncodeRLP(); err == nil {
		f.Add(raw)
	}
	if raw, err := m3.SerializeProto(); err == nil {
		f.Add(raw)
	}
	// Seed legacy 12-element Version=1 RLP with explicit trailing 0 NextFusionPrice (LOW-1).
	m1 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		Hash:            types.Hash{0x11},
		PreviousHash:    types.Hash{0x22},
		Height:          2,
		TimestampUnix:   1000,
		ChangesHash:     types.Hash{0x33},
	}
	if m1Raw, err := m1.EncodeRLP(); err == nil {
		if inner, _, err := rlp.SplitList(m1Raw); err == nil {
			f.Add(rlp.AppendList(nil, append(append([]byte(nil), inner...), 0x80)))
		}
	}
	f.Fuzz(func(t *testing.T, data []byte) {
		if m, err := nom.DecodeMomentumRLP(data); err == nil {
			re, encErr := m.EncodeRLP()
			if encErr != nil {
				t.Fatalf("Momentum.EncodeRLP failed after valid DecodeMomentumRLP: %v", encErr)
			}
			// Version >= 3 enforces exact 14-element canonical RLP arity; legacy
			// Version < 3 permits optional trailing 0 NextFusionPrice/NextWorkPrice (11..13 elems).
			if m.Version >= 3 && !bytes.Equal(re, data) {
				t.Fatalf("non-canonical Version >= 3 Momentum RLP accepted")
			}
		}
		if m, err := nom.DeserializeMomentumProto(data); err == nil {
			_, _ = m.SerializeProto()
		}
	})
}
