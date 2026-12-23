package abi_common

import (
	"math/big"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func defaultArithErr(err error) error {
	if err != nil {
		return err
	}
	return vmerr.ErrInvalidTokenOrAmount
}

// AddUint256 adds a + b under the active embedded-contract arithmetic policy:
//   - Pre-DynamicPlasmaSpork (legacy go-zenon math.U256 ABI packing):
//     wraps modulo 2^256 and returns nil.
//   - Post-DynamicPlasmaSpork (IsConsensusHardeningEnforced(ctx)):
//     returns overflowErr (defaulting to vmerr.ErrInvalidTokenOrAmount) on overflow.
func AddUint256(ctx VmContext, a, b common.Uint256, overflowErr error) (common.Uint256, error) {
	sum, ov := a.Add(b)
	if ov && IsConsensusHardeningEnforced(ctx) {
		return common.ZeroUint256(), defaultArithErr(overflowErr)
	}
	return sum, nil
}

// SubUint256 subtracts a - b under the active embedded-contract arithmetic policy:
//   - Pre-DynamicPlasmaSpork (legacy go-zenon math.U256 ABI packing):
//     wraps modulo 2^256 (two's complement) and returns nil.
//   - Post-DynamicPlasmaSpork (IsConsensusHardeningEnforced(ctx)):
//     returns underflowErr (defaulting to vmerr.ErrInvalidTokenOrAmount) on underflow.
func SubUint256(ctx VmContext, a, b common.Uint256, underflowErr error) (common.Uint256, error) {
	diff, uf := a.Sub(b)
	if uf && IsConsensusHardeningEnforced(ctx) {
		return common.ZeroUint256(), defaultArithErr(underflowErr)
	}
	return diff, nil
}

// MulUint256 multiplies a * b under the active embedded-contract arithmetic policy:
//   - Pre-DynamicPlasmaSpork (legacy go-zenon math.U256 ABI packing):
//     wraps modulo 2^256 and returns nil.
//   - Post-DynamicPlasmaSpork (IsConsensusHardeningEnforced(ctx)):
//     returns overflowErr (defaulting to vmerr.ErrInvalidTokenOrAmount) on overflow.
func MulUint256(ctx VmContext, a, b common.Uint256, overflowErr error) (common.Uint256, error) {
	prod, ov := a.Mul(b)
	if ov && IsConsensusHardeningEnforced(ctx) {
		return common.ZeroUint256(), defaultArithErr(overflowErr)
	}
	return prod, nil
}

// MulDivUint256 computes floor((a * b) / d) using exact 512-bit intermediate
// arithmetic under the active embedded-contract arithmetic policy:
//   - Always returns common.ErrDivisionByZero if d == 0.
//   - Pre-DynamicPlasmaSpork: wraps quotients >= 2^256 modulo 2^256.
//   - Post-DynamicPlasmaSpork: returns overflowErr on quotient overflow.
func MulDivUint256(ctx VmContext, a, b, d common.Uint256, overflowErr error) (common.Uint256, error) {
	q, ov, err := a.MulDivWrap(b, d)
	if err != nil {
		return common.ZeroUint256(), err
	}
	if ov && IsConsensusHardeningEnforced(ctx) {
		return common.ZeroUint256(), defaultArithErr(overflowErr)
	}
	return q, nil
}

// FromBigIntUint256 converts an arbitrary-precision *big.Int to Uint256 under
// the active embedded-contract arithmetic policy:
//   - Pre-DynamicPlasmaSpork: masks two's-complement modulo 2^256 (math.U256).
//   - Post-DynamicPlasmaSpork: returns boundsErr if v < 0 or v >= 2^256.
func FromBigIntUint256(ctx VmContext, v *big.Int, boundsErr error) (common.Uint256, error) {
	val, outOfRange := common.FromBigIntWrap(v)
	if outOfRange && IsConsensusHardeningEnforced(ctx) {
		return common.ZeroUint256(), defaultArithErr(boundsErr)
	}
	return val, nil
}
