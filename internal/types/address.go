package types

import (
	"bytes"
	"encoding/json"
	"errors"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
)

const (
	// AddressSize is the fixed byte length of a Zenon address.
	AddressSize = 20
	// AddressHRP is the Bech32 human-readable part for Zenon addresses.
	AddressHRP = "z"
	// UserAddrByte is the class byte (addr[0]) for user Ed25519 (or rotated AuthRegistry) addresses.
	UserAddrByte byte = 0x00
	// ContractAddrByte is the class byte (addr[0]) for embedded contract addresses.
	ContractAddrByte byte = 0x01
	// PQUserAddrByte is the class byte (addr[0]) for native Post-Quantum user addresses (z1q{2,f,g,t}...).
	PQUserAddrByte byte = 0x02
)

var (
	ErrInvalidAddressLength     = errors.New("types: invalid address byte length")
	ErrInvalidAddressHRP        = errors.New("types: invalid address Bech32 HRP")
	ErrUnsupportedPQAddressAlg  = errors.New("types: unsupported PQ address algorithm ID")
	ErrInvalidPQPublicKeyLength = errors.New("types: invalid PQ public key byte length")
)

// Address is a 20-byte Zenon address encoded in BIP-173 Bech32 with HRP "z" (40 chars).
type Address [AddressSize]byte

// ZeroAddress is the all-zero 20-byte address (z1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqsggv2f).
var ZeroAddress Address

// All 12 Embedded Contract addresses and governance addresses (spec/03 §2.3).
var (
	// PlasmaContract = z1qxemdeddedxplasmaxxxxxxxxxxxxxxxxsctrp
	PlasmaContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4c, 0x1f, 0xf6, 0x1b,
		0xe9, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// PillarContract = z1qxemdeddedxpyllarxxxxxxxxxxxxxxxsy3fmg
	PillarContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4c, 0x12, 0x7f, 0xfd,
		0x19, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// TokenContract = z1qxemdeddedxt0kenxxxxxxxxxxxxxxxxh9amk0
	TokenContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4c, 0xb7, 0xdb, 0x33,
		0x31, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// SentinelContract = z1qxemdeddedxsentynelxxxxxxxxxxxxxwy0r2r
	SentinelContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0x0c, 0xcd, 0x64,
		0x9e, 0x7e, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// SwapContract = z1qxemdeddedxswapxxxxxxxxxxxxxxxxxxl4yww
	SwapContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0x07, 0x74, 0x26,
		0x31, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// StakeContract = z1qxemdeddedxstakexxxxxxxxxxxxxxxxjv8v62
	StakeContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0x05, 0xf6, 0xd9,
		0x31, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// SporkContract = z1qxemdeddedxsp0rkxxxxxxxxxxxxxxxx956u48
	SporkContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0x00, 0xbc, 0x76,
		0x31, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// LiquidityContract = z1qxemdeddedxlyquydytyxxxxxxxxxxxxflaaae
	LiquidityContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0xf2, 0x03, 0x84,
		0x69, 0x16, 0x43, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// AcceleratorContract = z1qxemdeddedxaccelerat0rxxxxxxxxxxp4tk22
	AcceleratorContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0xdc, 0x63, 0x3f,
		0xc8, 0xfa, 0xb7, 0x8c, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// HtlcContract = z1qxemdeddedxhtlcxxxxxxxxxxxxxxxxxygecvw
	HtlcContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0x75, 0xff, 0x06,
		0x31, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// PtlcContract = z1qxemdeddedxptlcxxxxxxxxxxxxxxxxx6lqady
	PtlcContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4c, 0x15, 0xff, 0x06,
		0x31, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// BridgeContract = z1qxemdeddedxdrydgexxxxxxxxxxxxxxxmqgr0d
	BridgeContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4c, 0xd1, 0x91, 0xa8,
		0xc9, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}

	// Phase 1A–1D Embedded Contract addresses (#13..#15, ZNN-SPEC-PHASE1-v4 / ZNN-IMP-PQ-V1 §1.2, §4.2.2).
	// SettlementContract (#13, reserved Phase 1C) = z1qxemdeddedxsettlementxxxxxxxxxxxh5rx6j
	SettlementContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0x0c, 0xad, 0x7f,
		0xce, 0xf3, 0x35, 0x98, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// AuthRegistryContract (#14, Phase 1A Spork #10) = z1qxemdeddedxauthxxxxxxxxxxxxxxxxx2a36sk
	AuthRegistryContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0xde, 0x2e, 0xe6,
		0x31, 0x8c, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}
	// ChannelContract (#15, reserved Phase 1D) = z1qxemdeddedxchannelxxxxxxxxxxxxxxr7xsx2
	ChannelContract = Address{
		0x01, 0xb3, 0xb6, 0xe5, 0xad, 0xcb, 0x4d, 0x8b, 0xf6, 0x73,
		0xcf, 0xcc, 0x63, 0x18, 0xc6, 0x31, 0x8c, 0x63, 0x18, 0xc6,
	}

	// InitialBridgeAdministrator = z1qr9vtwsfr2n0nsxl2nfh6l5esqjh2wfj85cfq9
	InitialBridgeAdministrator = Address{
		0x00, 0xca, 0xc5, 0xba, 0x09, 0x1a, 0xa6, 0xf9, 0xc0, 0xdf,
		0x54, 0xd3, 0x7d, 0x7e, 0x99, 0x80, 0x25, 0x75, 0x39, 0x32,
	}
	// CommunitySporkAddress = z1qqvwzz2xq7q5gwk6uhcddgrpxlfcyzc8rsu82s
	CommunitySporkAddress = Address{
		0x00, 0x18, 0xe1, 0x09, 0x46, 0x07, 0x81, 0x44, 0x3a, 0xda,
		0xe5, 0xf0, 0xd6, 0xa0, 0x61, 0x37, 0xd3, 0x82, 0x0b, 0x07,
	}
	// DefaultSporkAddress = z1qpxswrfnlll355wrx868xh58j7e2gu2n2u5czv (Alphanet genesis spork authority)
	DefaultSporkAddress = Address{
		0x00, 0x4d, 0x07, 0x0d, 0x33, 0xff, 0xff, 0x1a, 0x51, 0xc3,
		0x31, 0xf4, 0x73, 0x5e, 0x87, 0x97, 0xb2, 0xa4, 0x71, 0x53,
	}

	// embeddedContracts lists all 12 embedded contract addresses in canonical spec/03 §2.3 order.
	embeddedContracts = [...]Address{
		PlasmaContract,
		PillarContract,
		TokenContract,
		SentinelContract,
		SwapContract,
		StakeContract,
		SporkContract,
		LiquidityContract,
		AcceleratorContract,
		HtlcContract,
		PtlcContract,
		BridgeContract,
	}

	// embeddedWUpdate lists the 5 embedded contracts supporting Update() in canonical Pillar
	// updater scheduling order (spec/08 §2.3).
	embeddedWUpdate = [...]Address{
		PillarContract,
		StakeContract,
		SentinelContract,
		LiquidityContract,
		AcceleratorContract,
	}
)

// EmbeddedContractsList returns a fresh defensive copy of all 12 canonical Phase 0 embedded contract addresses.
func EmbeddedContractsList() []Address {
	out := make([]Address, len(embeddedContracts))
	copy(out, embeddedContracts[:])
	return out
}

// EmbeddedContractsForSporkMask returns a fresh slice of all embedded contract addresses
// active under normalized uint64 spork mask (preserving the 12 Phase 0 contracts at indices
// 0..11 and appending Phase 1 contracts in chronological spork-activation order:
// AuthRegistryContract #14 on SporkBitPQAccounts, SettlementContract #13 on SporkBitProofFirstZeno,
// and ChannelContract #15 on SporkBitBitcoinAndEdge so slice indices stay prefix-stable
// across sequential spork activations; F-02, Landmine #6).
func EmbeddedContractsForSporkMask(mask uint64) []Address {
	norm := common.NormalizeSporkMask64(mask)
	extra := 0
	if norm&common.SporkBitPQAccounts != 0 {
		extra++
	}
	if norm&common.SporkBitProofFirstZeno != 0 {
		extra++
	}
	if norm&common.SporkBitBitcoinAndEdge != 0 {
		extra++
	}
	out := make([]Address, len(embeddedContracts), len(embeddedContracts)+extra)
	copy(out, embeddedContracts[:])
	if norm&common.SporkBitPQAccounts != 0 {
		out = append(out, AuthRegistryContract)
	}
	if norm&common.SporkBitProofFirstZeno != 0 {
		out = append(out, SettlementContract)
	}
	if norm&common.SporkBitBitcoinAndEdge != 0 {
		out = append(out, ChannelContract)
	}
	return out
}

// EmbeddedWUpdateList returns a fresh defensive copy of the 5 embedded contracts supporting Update().
func EmbeddedWUpdateList() []Address {
	out := make([]Address, len(embeddedWUpdate))
	copy(out, embeddedWUpdate[:])
	return out
}

// BytesToAddress converts a 20-byte slice into an Address.
func BytesToAddress(b []byte) (Address, error) {
	if len(b) != AddressSize {
		return ZeroAddress, ErrInvalidAddressLength
	}
	var a Address
	copy(a[:], b)
	return a, nil
}

// PubKeyToAddress derives a Zenon user Address from an Ed25519 public key:
// [0x00] || SHA3-256(ed25519Pub)[0..19] (stack-only, 0 allocs/op).
func PubKeyToAddress(ed25519Pub []byte) Address {
	sum := crypto.SHA3256(ed25519Pub)
	var a Address
	a[0] = UserAddrByte
	copy(a[1:], sum[:AddressSize-1])
	return a
}

// DerivePQAddress derives a native 20-byte Post-Quantum user Address (class byte 0x02,
// Bech32 z1q{2,f,g,t}...) from algID in {0x01, 0x02, 0x03, 0x81} and rawPubKey:
//
//	[0x02] || SHA3-256("zenon-pq-addr:v1" || [algID] || rawPubKey)[0..19]
//
// Legacy AlgEd25519 (0x00) and malformed public-key byte lengths are rejected fail-closed
// (ZNN-SPEC-PHASE1-v4 / ZNN-IMP-PQ-V1 §4.2.2). Runs stack-only with 0 heap allocs/op.
func DerivePQAddress(algID uint8, rawPubKey []byte) (Address, error) {
	switch algID {
	case crypto.AlgMLDSA44, crypto.AlgFNDSA512, crypto.AlgSLHDSA128s, crypto.AlgHybridEdMLDSA44:
	default:
		return ZeroAddress, ErrUnsupportedPQAddressAlg
	}
	wantWireLen, ok := crypto.ExpectedWirePubKeySize(algID)
	if !ok || len(rawPubKey) != wantWireLen-1 {
		return ZeroAddress, ErrInvalidPQPublicKeyLength
	}
	h := crypto.NewSHA3256()
	_, _ = h.Write([]byte(crypto.DomainPQAddressV1))
	_ = h.WriteByte(algID)
	_, _ = h.Write(rawPubKey)
	sum := h.Sum()

	var a Address
	a[0] = PQUserAddrByte
	copy(a[1:], sum[:AddressSize-1])
	return a, nil
}

// DerivePQAddressFromWire derives a 0x02 Post-Quantum user Address from a canonical
// wire-encoded public key ([algID] || rawPubKey), rejecting AlgEd25519 (0x00) and
// invalid wire lengths fail-closed.
func DerivePQAddressFromWire(pubWire []byte) (Address, error) {
	if len(pubWire) == 0 {
		return ZeroAddress, ErrInvalidPQPublicKeyLength
	}
	return DerivePQAddress(pubWire[0], pubWire[1:])
}

// ParseAddress decodes a Bech32 or Bech32m Zenon address ("z1...") using pad=true
// 5-to-8 bit conversion followed by exact 20-byte length verification (spec/03 §1.5.1).
func ParseAddress(s string) (Address, error) {
	hrp, payload, err := crypto.DecodeBech32Bytes(s)
	if err != nil {
		return ZeroAddress, err
	}
	if hrp != AddressHRP {
		return ZeroAddress, ErrInvalidAddressHRP
	}
	return BytesToAddress(payload)
}

// IsEmbeddedAddress reports whether a has the embedded contract class byte (0x01).
func IsEmbeddedAddress(a Address) bool {
	return a[0] == ContractAddrByte
}

// IsEmbeddedAddress reports whether a has the embedded contract class byte (0x01).
func (a Address) IsEmbeddedAddress() bool {
	return a[0] == ContractAddrByte
}

// IsUserAddress reports whether a has the legacy/rotated user account class byte (0x00).
func (a Address) IsUserAddress() bool {
	return a[0] == UserAddrByte
}

// IsPQUserAddress reports whether a has the native Post-Quantum user account class byte (0x02).
func IsPQUserAddress(a Address) bool {
	return a[0] == PQUserAddrByte
}

// IsPQUserAddress reports whether a has the native Post-Quantum user account class byte (0x02).
func (a Address) IsPQUserAddress() bool {
	return a[0] == PQUserAddrByte
}

// IsAllowedUserSenderClass reports whether a belongs to the user-sender class allowlist
// {0x00, 0x02} (M12; 0x02 additionally requires SporkBitPQAccounts at H_inc — see IsAllowedUserSenderForSporkMask).
func IsAllowedUserSenderClass(a Address) bool {
	return a[0] == UserAddrByte || a[0] == PQUserAddrByte
}

// IsAllowedUserSenderClass reports whether a belongs to the user-sender class allowlist {0x00, 0x02}.
func (a Address) IsAllowedUserSenderClass() bool {
	return IsAllowedUserSenderClass(a)
}

// IsAllowedUserSenderForSporkMask reports whether user address a is permitted as a
// non-embedded AccountBlock sender under normalized spork mask (allowing 0x00 in all eras
// so rotated AuthRegistry accounts remain valid post-sunset, and gating 0x02 on SporkBitPQAccounts).
func IsAllowedUserSenderForSporkMask(a Address, mask uint64) bool {
	if a[0] == UserAddrByte {
		return true
	}
	if a[0] == PQUserAddrByte {
		return common.NormalizeSporkMask64(mask)&common.SporkBitPQAccounts != 0
	}
	return false
}

// IsZero reports whether a equals ZeroAddress.
func (a Address) IsZero() bool {
	return a == ZeroAddress
}

// Bytes returns a fresh 20-byte slice copy of a.
func (a Address) Bytes() []byte {
	out := make([]byte, AddressSize)
	copy(out, a[:])
	return out
}

// Cmp compares a and other lexicographically by raw 20-byte order.
func (a Address) Cmp(other Address) int {
	return bytes.Compare(a[:], other[:])
}

// String encodes a as a 40-character lowercase BIP-173 Bech32 string with HRP "z".
func (a Address) String() string {
	s, err := crypto.EncodeBech32Bytes(AddressHRP, a[:])
	if err != nil {
		return ""
	}
	return s
}

// MarshalText implements encoding.TextMarshaler.
func (a Address) MarshalText() ([]byte, error) {
	s, err := crypto.EncodeBech32Bytes(AddressHRP, a[:])
	if err != nil {
		return nil, err
	}
	return []byte(s), nil
}

// UnmarshalText implements encoding.TextUnmarshaler.
func (a *Address) UnmarshalText(text []byte) error {
	parsed, err := ParseAddress(string(text))
	if err != nil {
		return err
	}
	*a = parsed
	return nil
}

// MarshalJSON implements json.Marshaler as a BIP-173 Bech32 JSON string.
func (a Address) MarshalJSON() ([]byte, error) {
	s, err := crypto.EncodeBech32Bytes(AddressHRP, a[:])
	if err != nil {
		return nil, err
	}
	out := make([]byte, len(s)+2)
	out[0] = '"'
	copy(out[1:], s)
	out[len(out)-1] = '"'
	return out, nil
}

// UnmarshalJSON implements json.Unmarshaler.
func (a *Address) UnmarshalJSON(data []byte) error {
	if bytes.Equal(bytes.TrimSpace(data), []byte("null")) {
		return nil
	}
	var s string
	if err := json.Unmarshal(data, &s); err != nil {
		return err
	}
	parsed, err := ParseAddress(s)
	if err != nil {
		return err
	}
	*a = parsed
	return nil
}
