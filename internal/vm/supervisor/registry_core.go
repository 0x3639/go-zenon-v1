package supervisor

import (
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/sentinel"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/stake"
)

// NewCoreRegistryBuilder creates a RegistryBuilder pre-populated with all 6
// Phase 4 core embedded contracts across all 32 spork variants (spec/05 §1.2):
//   - PlasmaContract (origin: Fuse, CancelFuse; +DynamicPlasmaSpork: SetVariables)
//   - PillarContract (origin: all 10 classic methods; +StateRootSpork: SetMaxProtocolVersion, SetConsensusKeys, TransferStakeAddress)
//   - TokenContract (origin: all 4 methods)
//   - SentinelContract (origin: all 6 methods)
//   - StakeContract (origin: all 4 methods)
//   - SporkContract (origin: CreateSpork, ActivateSpork)
//
// Callers may register Phase 5 extended contracts onto the returned builder
// before calling Build().
func NewCoreRegistryBuilder(params *common.ProtocolParams) *RegistryBuilder {
	p := abi_common.ResolveParams(params)
	b := NewDefaultRegistryBuilder(p)
	b.RegisterContractFactory(types.PillarContract, func(normMask uint64) abi_common.EmbeddedContract {
		return pillar.NewContractForEra(p, normMask&uint64(pow.SporkBitStateRoot) != 0)
	})
	b.RegisterContract(sentinel.NewContract(p), 0)
	b.RegisterContract(stake.NewContract(p), 0)
	return b
}

// NewCoreRegistry compiles the immutable ContractRegistry containing all 6
// Phase 4 core embedded contracts across all 32 spork variants (spec/05 §1.2).
func NewCoreRegistry(params *common.ProtocolParams) *ContractRegistry {
	return NewCoreRegistryBuilder(params).Build()
}
