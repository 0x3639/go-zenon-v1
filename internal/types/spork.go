package types

// SporkId is a 32-byte identifier for a Zenon protocol spork.
type SporkId = Hash

// All 8 implemented Zenon spork IDs (spec/05 §1.1).
var (
	// AcceleratorSpork = 6d2b1e6cb4025f2f45533f0fe22e9b7ce2014d91cc960471045fa64eee5a6ba3
	AcceleratorSpork = SporkId{
		0x6d, 0x2b, 0x1e, 0x6c, 0xb4, 0x02, 0x5f, 0x2f,
		0x45, 0x53, 0x3f, 0x0f, 0xe2, 0x2e, 0x9b, 0x7c,
		0xe2, 0x01, 0x4d, 0x91, 0xcc, 0x96, 0x04, 0x71,
		0x04, 0x5f, 0xa6, 0x4e, 0xee, 0x5a, 0x6b, 0xa3,
	}
	// HtlcSpork = ceb7e3808ef17ea910adda2f3ab547be4cdfb54de8400ce3683258d06be1354b
	HtlcSpork = SporkId{
		0xce, 0xb7, 0xe3, 0x80, 0x8e, 0xf1, 0x7e, 0xa9,
		0x10, 0xad, 0xda, 0x2f, 0x3a, 0xb5, 0x47, 0xbe,
		0x4c, 0xdf, 0xb5, 0x4d, 0xe8, 0x40, 0x0c, 0xe3,
		0x68, 0x32, 0x58, 0xd0, 0x6b, 0xe1, 0x35, 0x4b,
	}
	// PtlcSpork = e59f1e97f1096a18c2bc8421345b2633b11b839adb153e96dc65034c95f83f8d
	PtlcSpork = SporkId{
		0xe5, 0x9f, 0x1e, 0x97, 0xf1, 0x09, 0x6a, 0x18,
		0xc2, 0xbc, 0x84, 0x21, 0x34, 0x5b, 0x26, 0x33,
		0xb1, 0x1b, 0x83, 0x9a, 0xdb, 0x15, 0x3e, 0x96,
		0xdc, 0x65, 0x03, 0x4c, 0x95, 0xf8, 0x3f, 0x8d,
	}
	// BridgeAndLiquiditySpork = ddd43466769461c5b5d109c639da0f50a7eeb96ad6e7274b1928a35c431d7b1b
	BridgeAndLiquiditySpork = SporkId{
		0xdd, 0xd4, 0x34, 0x66, 0x76, 0x94, 0x61, 0xc5,
		0xb5, 0xd1, 0x09, 0xc6, 0x39, 0xda, 0x0f, 0x50,
		0xa7, 0xee, 0xb9, 0x6a, 0xd6, 0xe7, 0x27, 0x4b,
		0x19, 0x28, 0xa3, 0x5c, 0x43, 0x1d, 0x7b, 0x1b,
	}
	// Libp2pSpork = 0000000000000000000000000000000000000000000000000000000000000001
	Libp2pSpork = SporkId{31: 0x01}
	// DynamicPlasmaSpork = 0000000000000000000000000000000000000000000000000000000000000002
	DynamicPlasmaSpork = SporkId{31: 0x02}
	// EmbeddedRefundSpork = 0000000000000000000000000000000000000000000000000000000000000004
	EmbeddedRefundSpork = SporkId{31: 0x04}
	// EpochRewardTermsSpork = 0000000000000000000000000000000000000000000000000000000000000007
	EpochRewardTermsSpork = SporkId{31: 0x07}

	// Phase 1A–1E Post-Quantum & Proof-First Spork IDs (ZNN-SPEC-PHASE1-v4 / ZNN-IMP-PQ-V1 §4.2.1).
	// StateRootSpork (#9) = 0000000000000000000000000000000000000000000000000000000000000009
	StateRootSpork = SporkId{31: 0x09}
	// PQAccountsSpork (#10) = 000000000000000000000000000000000000000000000000000000000000000a
	PQAccountsSpork = SporkId{31: 0x0a}
	// MomentumMahiPQSpork (#11, reserved Phase 1B) = 000000000000000000000000000000000000000000000000000000000000000b
	MomentumMahiPQSpork = SporkId{31: 0x0b}
	// ProofFirstZenoSpork (#12, reserved Phase 1C) = 000000000000000000000000000000000000000000000000000000000000000c
	ProofFirstZenoSpork = SporkId{31: 0x0c}
	// BitcoinAndEdgeSpork (#13, reserved Phase 1D) = 000000000000000000000000000000000000000000000000000000000000000d
	BitcoinAndEdgeSpork = SporkId{31: 0x0d}
	// LegacyCryptoSunsetSpork (#14, Phase 1E) = 000000000000000000000000000000000000000000000000000000000000000e
	LegacyCryptoSunsetSpork = SporkId{31: 0x0e}

	// implementedSporks lists all 8 Phase 0 / 1.0 implemented spork IDs in canonical spec/05 §1.1 order.
	implementedSporks = [...]SporkId{
		AcceleratorSpork,
		HtlcSpork,
		PtlcSpork,
		BridgeAndLiquiditySpork,
		Libp2pSpork,
		DynamicPlasmaSpork,
		EmbeddedRefundSpork,
		EpochRewardTermsSpork,
	}

	// phase1ASporks lists the 3 Phase 1A/1E PQ spork IDs implemented in ZNN-IMP-PQ-V1.
	phase1ASporks = [...]SporkId{
		StateRootSpork,
		PQAccountsSpork,
		LegacyCryptoSunsetSpork,
	}
)

// ImplementedSporksList returns a fresh defensive copy of all 8 canonical implemented spork IDs.
func ImplementedSporksList() []SporkId {
	out := make([]SporkId, len(implementedSporks))
	copy(out, implementedSporks[:])
	return out
}

// IsImplementedSporkIn reports whether id matches any spork ID in list.
func IsImplementedSporkIn(id SporkId, list []SporkId) bool {
	for _, s := range list {
		if s == id {
			return true
		}
	}
	return false
}

// IsImplementedSpork reports whether id matches one of the 8 Phase 0 / 1.0 implemented spork IDs.
func IsImplementedSpork(id Hash) bool {
	switch id {
	case AcceleratorSpork,
		HtlcSpork,
		PtlcSpork,
		BridgeAndLiquiditySpork,
		Libp2pSpork,
		DynamicPlasmaSpork,
		EmbeddedRefundSpork,
		EpochRewardTermsSpork:
		return true
	default:
		return false
	}
}

// Phase1ASporksList returns a fresh defensive copy of the 3 Phase 1A/1E PQ spork IDs (#9, #10, #14).
func Phase1ASporksList() []SporkId {
	out := make([]SporkId, len(phase1ASporks))
	copy(out, phase1ASporks[:])
	return out
}

// IsPhase1ASpork reports whether id matches one of the 3 Phase 1A/1E PQ spork IDs (#9, #10, #14).
func IsPhase1ASpork(id Hash) bool {
	switch id {
	case StateRootSpork, PQAccountsSpork, LegacyCryptoSunsetSpork:
		return true
	default:
		return false
	}
}

// IsPhase1Spork reports whether id matches any canonical Phase 1A–1E spork ID (#9..#14).
func IsPhase1Spork(id Hash) bool {
	switch id {
	case StateRootSpork,
		PQAccountsSpork,
		MomentumMahiPQSpork,
		ProofFirstZenoSpork,
		BitcoinAndEdgeSpork,
		LegacyCryptoSunsetSpork:
		return true
	default:
		return false
	}
}

// RequiresHardForkDelay reports whether activating canonical spork id enforces
// HardForkEnforcementDelay (24h = 8,640 momentums) instead of SporkEnforcementDelay (6 momentums),
// covering all Phase 1A–1E consensus hard-fork sporks #9..#14 (ZNN-IMP-PQ-V1 §1.1(4), L-5).
func RequiresHardForkDelay(id Hash) bool {
	return IsPhase1Spork(id)
}

// RequiresHardForkReadinessGate reports whether activating canonical spork id requires
// >= 85% active-stake MaxProtocolVersion readiness signaling across 2 epochs
// (Sporks #10..#14 per D-2; bootstrap Spork #9 unlocks Pillar.SetMaxProtocolVersion
// via standard governance while still enforcing RequiresHardForkDelay).
func RequiresHardForkReadinessGate(id Hash) bool {
	switch id {
	case PQAccountsSpork,
		MomentumMahiPQSpork,
		ProofFirstZenoSpork,
		BitcoinAndEdgeSpork,
		LegacyCryptoSunsetSpork:
		return true
	default:
		return false
	}
}
