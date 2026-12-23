package abi_common_test

import (
	"errors"
	"math/big"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func TestUint256ConsensusArithHelpers(t *testing.T) {
	t.Parallel()

	params := common.AlphanetParams()
	frontier := &nom.Momentum{Height: 100, TimestampUnix: 1_700_000_000}
	ctxPre := newMockVmContext(types.PlasmaContract, frontier, params)
	ctxPost := newMockVmContext(types.PlasmaContract, frontier, params)
	ctxPost.sporks[types.DynamicPlasmaSpork] = true

	maxU := common.MaxUint256()
	one := common.OneUint256()
	two := common.FromUint64(2)

	// AddUint256
	if got, err := abi_common.AddUint256(ctxPre, maxU, one, vmerr.ErrTokenInvalidAmount); err != nil || got != common.ZeroUint256() {
		t.Fatalf("pre AddUint256(max,1) = (%s, %v), want (0, nil)", got, err)
	}
	if _, err := abi_common.AddUint256(ctxPost, maxU, one, vmerr.ErrTokenInvalidAmount); !errors.Is(err, vmerr.ErrTokenInvalidAmount) {
		t.Fatalf("post AddUint256(max,1) = %v, want ErrTokenInvalidAmount", err)
	}
	if _, err := abi_common.AddUint256(ctxPost, maxU, one, nil); !errors.Is(err, vmerr.ErrInvalidTokenOrAmount) {
		t.Fatalf("post AddUint256(nil err) = %v, want default ErrInvalidTokenOrAmount", err)
	}

	// SubUint256
	if got, err := abi_common.SubUint256(ctxPre, common.ZeroUint256(), one, vmerr.ErrInsufficientBalance); err != nil || got != maxU {
		t.Fatalf("pre SubUint256(0,1) = (%s, %v), want (max, nil)", got, err)
	}
	if _, err := abi_common.SubUint256(ctxPost, common.ZeroUint256(), one, vmerr.ErrInsufficientBalance); !errors.Is(err, vmerr.ErrInsufficientBalance) {
		t.Fatalf("post SubUint256(0,1) = %v, want ErrInsufficientBalance", err)
	}

	// MulUint256
	wantMul, _ := maxU.Mul(two)
	if got, err := abi_common.MulUint256(ctxPre, maxU, two, vmerr.ErrInvalidTokenOrAmount); err != nil || got != wantMul {
		t.Fatalf("pre MulUint256(max,2) = (%s, %v), want (%s, nil)", got, err, wantMul)
	}
	if _, err := abi_common.MulUint256(ctxPost, maxU, two, vmerr.ErrInvalidTokenOrAmount); !errors.Is(err, vmerr.ErrInvalidTokenOrAmount) {
		t.Fatalf("post MulUint256(max,2) = %v, want ErrInvalidTokenOrAmount", err)
	}

	// MulDivUint256
	if _, err := abi_common.MulDivUint256(ctxPre, one, one, common.ZeroUint256(), vmerr.ErrInvalidTokenOrAmount); !errors.Is(err, common.ErrDivisionByZero) {
		t.Fatalf("MulDivUint256(/0) = %v, want ErrDivisionByZero", err)
	}
	wantMD, _, _ := maxU.MulDivWrap(common.FromUint64(21), common.FromUint64(10))
	if got, err := abi_common.MulDivUint256(ctxPre, maxU, common.FromUint64(21), common.FromUint64(10), vmerr.ErrInvalidTokenOrAmount); err != nil || got != wantMD {
		t.Fatalf("pre MulDivUint256 overflow = (%s, %v), want (%s, nil)", got, err, wantMD)
	}
	if _, err := abi_common.MulDivUint256(ctxPost, maxU, common.FromUint64(21), common.FromUint64(10), vmerr.ErrInvalidTokenOrAmount); !errors.Is(err, vmerr.ErrInvalidTokenOrAmount) {
		t.Fatalf("post MulDivUint256 overflow = %v, want ErrInvalidTokenOrAmount", err)
	}

	// FromBigIntUint256
	two256Plus7 := new(big.Int).Add(new(big.Int).Lsh(big.NewInt(1), 256), big.NewInt(7))
	if got, err := abi_common.FromBigIntUint256(ctxPre, two256Plus7, vmerr.ErrInvalidRewards); err != nil || got != common.FromUint64(7) {
		t.Fatalf("pre FromBigIntUint256(2^256+7) = (%s, %v), want (7, nil)", got, err)
	}
	if got, err := abi_common.FromBigIntUint256(ctxPre, big.NewInt(-1), vmerr.ErrInvalidRewards); err != nil || got != maxU {
		t.Fatalf("pre FromBigIntUint256(-1) = (%s, %v), want (max, nil)", got, err)
	}
	if _, err := abi_common.FromBigIntUint256(ctxPost, two256Plus7, vmerr.ErrInvalidRewards); !errors.Is(err, vmerr.ErrInvalidRewards) {
		t.Fatalf("post FromBigIntUint256(2^256+7) = %v, want ErrInvalidRewards", err)
	}
	if _, err := abi_common.FromBigIntUint256(ctxPost, big.NewInt(-1), vmerr.ErrInvalidRewards); !errors.Is(err, vmerr.ErrInvalidRewards) {
		t.Fatalf("post FromBigIntUint256(-1) = %v, want ErrInvalidRewards", err)
	}
}
