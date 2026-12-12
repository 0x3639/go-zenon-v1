package supervisor

import (
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/accelerator"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/htlc"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/liquidity"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/ptlc"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/swap"
)

// NewFullRegistryBuilder creates a RegistryBuilder pre-populated with ALL 12
// embedded contracts across all 32 spork variants per the exact spec/05 §1.2
// 5-bit spork implication ladder (Htlc => BridgeAndLiquidity => Accelerator):
//   - Origin (0): Plasma (Fuse, CancelFuse), Pillar (10), Token (4),
//     Sentinel (6), Swap (1), Stake (4), Spork (2), Liquidity (LegacyUpdate,
//     Donate), Accelerator (Donate). (Bridge, Htlc, Ptlc absent -> ErrContractDoesntExist.)
//   - +AcceleratorSpork (bit 0): full Accelerator (7 methods) + Liquidity (Fund, BurnZnn).
//   - +BridgeAndLiquiditySpork (bit 1): Bridge (20 active methods; SetRedeemDelay unwired)
//   - full Liquidity (15 active methods, swapping Update to post-spork UpdateMethod).
//   - +HtlcSpork (bit 2): Htlc (5 methods; Unlock enforces post-DP 255B preimage cap when
//     DynamicPlasmaSpork is also active) + downward closure into bits 1 and 0.
//   - +DynamicPlasmaSpork (bit 3): Plasma.SetVariables.
//   - +PtlcSpork (bit 4): Ptlc (6 methods).
func NewFullRegistryBuilder(params *common.ProtocolParams) *RegistryBuilder {
	p := abi_common.ResolveParams(params)
	b := NewCoreRegistryBuilder(p)

	// Origin: SwapContract (RetrieveAssets).
	b.RegisterContract(swap.NewContract(p), 0)

	// Origin (Donate) -> +AcceleratorSpork (all 7 methods).
	b.RegisterContractFactory(types.AcceleratorContract, func(normMask uint64) abi_common.EmbeddedContract {
		return accelerator.NewContract(p, normMask&uint64(pow.SporkBitAccelerator) != 0)
	})

	// Origin (Donate + LegacyUpdate) -> +AcceleratorSpork (+Fund, +BurnZnn)
	// -> +BridgeAndLiquiditySpork (all 15 active methods + post-spork Update).
	b.RegisterContractFactory(types.LiquidityContract, func(normMask uint64) abi_common.EmbeddedContract {
		accelActive := normMask&uint64(pow.SporkBitAccelerator) != 0
		bridgeLiqActive := normMask&uint64(pow.SporkBitBridgeAndLiquidity) != 0
		return liquidity.NewContract(p, accelActive, bridgeLiqActive)
	})

	// +BridgeAndLiquiditySpork (including downward closure from HtlcSpork):
	// BridgeContract (all 20 active methods; SetRedeemDelay intentionally unwired).
	b.RegisterContract(bridge.NewContract(p), uint64(pow.SporkBitBridgeAndLiquidity))

	// +HtlcSpork: HtlcContract (all 5 methods; DP-gated Unlock send preimage length).
	b.RegisterContractFactory(types.HtlcContract, func(normMask uint64) abi_common.EmbeddedContract {
		if normMask&uint64(pow.SporkBitHtlc) == 0 {
			return nil
		}
		return htlc.NewContract(p, normMask&uint64(pow.SporkBitDynamicPlasma) != 0)
	})

	// +PtlcSpork: PtlcContract (all 6 methods; allows 0x02 PQUserAddrByte destinations once SporkBitPQAccounts is active, F-10.2).
	b.RegisterContractFactory(types.PtlcContract, func(normMask uint64) abi_common.EmbeddedContract {
		if normMask&uint64(pow.SporkBitPtlc) == 0 {
			return nil
		}
		return ptlc.NewContractForEra(p, normMask&uint64(pow.SporkBitPQAccounts) != 0)
	})

	// +PQAccountsSpork (#10): AuthRegistryContract (#14, all 5 methods).
	b.RegisterContract(auth_registry.NewContract(p), uint64(pow.SporkBitPQAccounts))

	return b
}

// NewFullRegistry compiles the immutable ContractRegistry containing ALL 12
// embedded contracts across all 32 spork variants (spec/05 §1.2).
func NewFullRegistry(params *common.ProtocolParams) *ContractRegistry {
	return NewFullRegistryBuilder(params).Build()
}
