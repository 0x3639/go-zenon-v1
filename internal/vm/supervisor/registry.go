package supervisor

import (
	"math/bits"
	"slices"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/token"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// NumSporkVariants is the exact number of pre-compiled 5-bit spork variant
// slots in ContractRegistry (spec/05 §1.2).
const NumSporkVariants = 32

// ContractFactory constructs an abi_common.EmbeddedContract for a normalized
// 64-bit spork variant mask (returning nil if the contract is not deployed in
// that variant).
type ContractFactory func(normSporkMask uint64) abi_common.EmbeddedContract

// compiledContract wraps a base abi_common.EmbeddedContract with optional
// per-selector overrides compiled for a specific 5-bit spork variant.
type compiledContract struct {
	addr      types.Address
	base      abi_common.EmbeddedContract
	overrides map[[4]byte]abi_common.EmbeddedMethod
}

func (c *compiledContract) Address() types.Address { return c.addr }

func (c *compiledContract) GetMethod(selector [4]byte) (abi_common.EmbeddedMethod, bool) {
	if c == nil {
		return nil, false
	}
	if m, ok := c.overrides[selector]; ok {
		return m, true
	}
	if c.base != nil {
		return c.base.GetMethod(selector)
	}
	return nil, false
}

type methodRule struct {
	addr         types.Address
	requiredMask uint64 // normalized 64-bit spork mask
	method       abi_common.EmbeddedMethod
	order        int
}

type contractRule struct {
	addr         types.Address
	requiredMask uint64
	contract     abi_common.EmbeddedContract
	factory      ContractFactory
	order        int
}

// RegistryBuilder accumulates embedded contracts, spork-gated method additions,
// and spork-upgraded method overrides, then pre-compiles all 32 immutable
// embeddedVariants[32] tables indexed by the 5-bit sporkVariantKey (spec/05 §1.2).
type RegistryBuilder struct {
	contracts []contractRule
	methods   []methodRule
	nextOrder int
}

// NewRegistryBuilder creates an empty RegistryBuilder.
func NewRegistryBuilder() *RegistryBuilder {
	return &RegistryBuilder{}
}

// NewDefaultRegistryBuilder creates a RegistryBuilder pre-populated with all
// approved Wave A core contracts (PlasmaContract, TokenContract, SporkContract).
// Callers may register Pillar, Sentinel, Stake, and Phase 5 extended contracts
// onto the returned builder before calling Build().
func NewDefaultRegistryBuilder(params *common.ProtocolParams) *RegistryBuilder {
	p := abi_common.ResolveParams(params)
	b := NewRegistryBuilder()
	b.RegisterContractFactory(types.PlasmaContract, func(normMask uint64) abi_common.EmbeddedContract {
		return plasma.NewContract(p, normMask&uint64(pow.SporkBitDynamicPlasma) != 0)
	})
	b.RegisterContract(token.NewContract(p), 0)
	b.RegisterContract(spork.NewContract(p), 0)
	return b
}

// NewDefaultRegistry compiles the default ContractRegistry containing the
// approved core embedded contracts across all spork variants.
func NewDefaultRegistry(params *common.ProtocolParams) *ContractRegistry {
	return NewDefaultRegistryBuilder(params).Build()
}

// RegisterContract registers an EmbeddedContract active in every normalized
// spork variant satisfying (normMask & req) == req (where req = NormalizeSporkMask(requiredSporkMask)).
func (b *RegistryBuilder) RegisterContract(contract abi_common.EmbeddedContract, requiredSporkMask uint64) *RegistryBuilder {
	if contract == nil {
		return b
	}
	b.nextOrder++
	b.contracts = append(b.contracts, contractRule{
		addr:         contract.Address(),
		requiredMask: pow.NormalizeSporkMask(requiredSporkMask),
		contract:     contract,
		order:        b.nextOrder,
	})
	return b
}

// RegisterContractFactory registers a per-variant EmbeddedContract constructor
// evaluated for each normalized spork mask. Returning nil omits the contract
// from that variant (causing ErrContractDoesntExist).
func (b *RegistryBuilder) RegisterContractFactory(addr types.Address, factory ContractFactory) *RegistryBuilder {
	if factory == nil {
		return b
	}
	b.nextOrder++
	b.contracts = append(b.contracts, contractRule{
		addr:    addr,
		factory: factory,
		order:   b.nextOrder,
	})
	return b
}

// RegisterMethod registers method on embedded contract addr in every normalized
// spork variant satisfying (normMask & req) == req.
func (b *RegistryBuilder) RegisterMethod(addr types.Address, requiredSporkMask uint64, method abi_common.EmbeddedMethod) *RegistryBuilder {
	if method == nil {
		return b
	}
	b.nextOrder++
	b.methods = append(b.methods, methodRule{
		addr:         addr,
		requiredMask: pow.NormalizeSporkMask(requiredSporkMask),
		method:       method,
		order:        b.nextOrder,
	})
	return b
}

// RegisterOverride registers a spork-upgraded method implementation replacing
// lower-spork implementations of the same selector (e.g. Liquidity.Update on
// BridgeAndLiquiditySpork or CollectReward plasma drop on AcceleratorSpork).
func (b *RegistryBuilder) RegisterOverride(addr types.Address, requiredSporkMask uint64, method abi_common.EmbeddedMethod) *RegistryBuilder {
	return b.RegisterMethod(addr, requiredSporkMask, method)
}

func compileVariantTable(norm uint64, sortedContracts []contractRule, sortedMethods []methodRule) map[types.Address]*compiledContract {
	table := make(map[types.Address]*compiledContract)
	for _, cr := range sortedContracts {
		var inst abi_common.EmbeddedContract
		if cr.factory != nil {
			inst = cr.factory(norm)
		} else if norm&cr.requiredMask == cr.requiredMask {
			inst = cr.contract
		}
		if inst == nil {
			continue
		}
		cc, ok := table[cr.addr]
		if !ok {
			cc = &compiledContract{addr: cr.addr}
			table[cr.addr] = cc
		}
		cc.base = inst
	}
	for _, mr := range sortedMethods {
		if norm&mr.requiredMask != mr.requiredMask {
			continue
		}
		cc, ok := table[mr.addr]
		if !ok {
			cc = &compiledContract{addr: mr.addr}
			table[mr.addr] = cc
		}
		if cc.overrides == nil {
			cc.overrides = make(map[[4]byte]abi_common.EmbeddedMethod)
		}
		cc.overrides[mr.method.Selector()] = mr.method
	}
	return table
}

// Build pre-compiles all 32 Phase-0 embeddedVariants[32] lookup tables (0-alloc
// lock-free fast path for norm <= 0x1f) and retains the sorted rules so Phase 1A–1E
// normalized 64-bit masks (norm > 0x1f) compile once on demand (Landmine #5).
func (b *RegistryBuilder) Build() *ContractRegistry {
	sortedContracts := append([]contractRule(nil), b.contracts...)
	slices.SortFunc(sortedContracts, func(x, y contractRule) int {
		px, py := bits.OnesCount64(x.requiredMask), bits.OnesCount64(y.requiredMask)
		if px != py {
			return px - py
		}
		return x.order - y.order
	})

	sortedMethods := append([]methodRule(nil), b.methods...)
	slices.SortFunc(sortedMethods, func(x, y methodRule) int {
		px, py := bits.OnesCount64(x.requiredMask), bits.OnesCount64(y.requiredMask)
		if px != py {
			return px - py
		}
		return x.order - y.order
	})

	reg := &ContractRegistry{
		sortedContracts: sortedContracts,
		sortedMethods:   sortedMethods,
		extVariants:     make(map[uint64]map[types.Address]*compiledContract),
	}

	for rawMask := uint64(0); rawMask < NumSporkVariants; rawMask++ {
		norm := pow.NormalizeSporkMask(rawMask)
		reg.embeddedVariants[rawMask] = compileVariantTable(norm, sortedContracts, sortedMethods)
	}

	return reg
}

// ContractRegistry provides lock-free O(1) embedded contract and method
// resolution across all 32 pre-compiled 5-bit Phase-0 spork variants plus
// thread-safe on-demand cached resolution for Phase 1A–1E 64-bit variants (Landmine #5).
type ContractRegistry struct {
	embeddedVariants [NumSporkVariants]map[types.Address]*compiledContract
	sortedContracts  []contractRule
	sortedMethods    []methodRule
	extMu            sync.RWMutex
	extVariants      map[uint64]map[types.Address]*compiledContract
}

func (r *ContractRegistry) variantTable(norm uint64) map[types.Address]*compiledContract {
	if norm < NumSporkVariants {
		return r.embeddedVariants[norm]
	}
	r.extMu.RLock()
	table, ok := r.extVariants[norm]
	r.extMu.RUnlock()
	if ok {
		return table
	}
	compiled := compileVariantTable(norm, r.sortedContracts, r.sortedMethods)
	r.extMu.Lock()
	if existing, exists := r.extVariants[norm]; exists {
		r.extMu.Unlock()
		return existing
	}
	if r.extVariants == nil {
		r.extVariants = make(map[uint64]map[types.Address]*compiledContract)
	}
	r.extVariants[norm] = compiled
	r.extMu.Unlock()
	return compiled
}

// GetContract resolves the embedded contract at addr for sporkMask.
// Returns vmerr.ErrNotContractAddress if !types.IsEmbeddedAddress(addr), or
// vmerr.ErrContractDoesntExist if addr is not deployed in the normalized variant.
func (r *ContractRegistry) GetContract(sporkMask uint64, addr types.Address) (abi_common.EmbeddedContract, error) {
	if !types.IsEmbeddedAddress(addr) {
		return nil, vmerr.ErrNotContractAddress
	}
	if r == nil {
		return nil, vmerr.ErrContractDoesntExist
	}
	norm := pow.NormalizeSporkMask(sporkMask)
	c, ok := r.variantTable(norm)[addr]
	if !ok || c == nil {
		return nil, vmerr.ErrContractDoesntExist
	}
	return c, nil
}

// GetMethod resolves the callable ABI method for (sporkMask, addr, data).
// Returns:
//   - vmerr.ErrNotContractAddress if !types.IsEmbeddedAddress(addr)
//   - vmerr.ErrContractDoesntExist if addr is absent in the normalized variant
//   - vmerr.ErrContractMethodNotFound if len(data) < 4 or the 4-byte selector is absent
func (r *ContractRegistry) GetMethod(sporkMask uint64, addr types.Address, data []byte) (abi_common.EmbeddedMethod, error) {
	c, err := r.GetContract(sporkMask, addr)
	if err != nil {
		return nil, err
	}
	if len(data) < 4 {
		return nil, vmerr.ErrContractMethodNotFound
	}
	var sel [4]byte
	copy(sel[:], data[:4])
	m, ok := c.GetMethod(sel)
	if !ok || m == nil {
		return nil, vmerr.ErrContractMethodNotFound
	}
	return m, nil
}
