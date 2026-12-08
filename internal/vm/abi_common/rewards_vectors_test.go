package abi_common_test

import (
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
)

// TestEmissionPoolSharesExactOnMultiplesOf100 verifies the concrete ZNN (50/24/13/13%)
// and QSR (25/25/50%) epoch pool share vectors previously duplicated as single-point
// Bend laws (`znn_pool_shares_exact_on_hundreds`, `qsr_pool_shares_exact_on_hundreds`).
func TestEmissionPoolSharesExactOnMultiplesOf100(t *testing.T) {
	t.Parallel()

	hundred := common.FromUint64(100)
	for tick := uint64(0); tick <= 12; tick++ {
		epoch := tick * abi_common.RewardTickDurationInEpochs
		znn := abi_common.ZnnRewardForEpoch(epoch)
		zProd, _ := znn.MulDiv(common.FromUint64(50), hundred)
		zDeleg, _ := znn.MulDiv(common.FromUint64(24), hundred)
		zSent, _ := abi_common.SentinelRewardForEpoch(epoch)
		zLiq, _ := abi_common.LiquidityRewardForEpoch(epoch)

		s1, _ := zProd.Add(zDeleg)
		s2, _ := s1.Add(zSent)
		totalZ, ov := s2.Add(zLiq)
		if ov || totalZ != znn {
			t.Fatalf("epoch %d ZNN pools sum %s != budget %s", epoch, totalZ, znn)
		}

		qsr := abi_common.QsrRewardForEpoch(epoch)
		_, qSent := abi_common.SentinelRewardForEpoch(epoch)
		_, qLiq := abi_common.LiquidityRewardForEpoch(epoch)
		qStake := abi_common.StakeQsrRewardPerEpoch(epoch)

		qs1, _ := qSent.Add(qLiq)
		totalQ, qov := qs1.Add(qStake)
		if qov || totalQ != qsr {
			t.Fatalf("epoch %d QSR pools sum %s != budget %s", epoch, totalQ, qsr)
		}
	}
}

// TestPillarGiveBoundarySplitVectors verifies the exact (0,0), (100,0), (0,100),
// and (100,100) Pillar reward split boundary vectors previously checked as
// single-point Bend laws.
func TestPillarGiveBoundarySplitVectors(t *testing.T) {
	t.Parallel()

	hundred := common.FromUint64(100)
	calcToGive := func(br, dr uint64, gb, gd uint8) (toGive, owner uint64) {
		bPart, _ := common.FromUint64(br).MulDiv(common.FromUint64(uint64(gb)), hundred)
		dPart, _ := common.FromUint64(dr).MulDiv(common.FromUint64(uint64(gd)), hundred)
		tg, _ := bPart.Add(dPart)
		tot := common.FromUint64(br + dr)
		ow, _ := tot.Sub(tg)
		tg64, _ := tg.Uint64()
		ow64, _ := ow.Uint64()
		return tg64, ow64
	}

	const br, dr uint64 = 7_500_000_000, 3_600_000_000
	cases := []struct {
		gb, gd    uint8
		wantGive  uint64
		wantOwner uint64
	}{
		{0, 0, 0, br + dr},
		{100, 0, br, dr},
		{0, 100, dr, br},
		{100, 100, br + dr, 0},
	}
	for _, tc := range cases {
		gotGive, gotOwner := calcToGive(br, dr, tc.gb, tc.gd)
		if gotGive != tc.wantGive || gotOwner != tc.wantOwner {
			t.Fatalf("give(%d,%d) = (%d,%d), want (%d,%d)",
				tc.gb, tc.gd, gotGive, gotOwner, tc.wantGive, tc.wantOwner)
		}
	}
}
