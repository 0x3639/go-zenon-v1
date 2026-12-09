package abi_common_test

import (
	"math/big"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
)

// TestEmissionPoolSharesExactOnMultiplesOf100 verifies every named ZNN (50/24/13/13%)
// and QSR (25/25/50%) emission allocation through the exact ProtocolParams methods
// called by Pillar/Sentinel/Liquidity/Stake contracts, against independent big.Int
// expectations, and checks that the epoch-pool shares sum exactly to the emission budget.
func TestEmissionPoolSharesExactOnMultiplesOf100(t *testing.T) {
	t.Parallel()

	params := common.AlphanetParams()
	cfg := params.Config()
	big100 := big.NewInt(100)
	bigMoms := new(big.Int).SetUint64(cfg.MomentumsPerEpoch)

	pctOf := func(total common.Uint256, pct uint64) common.Uint256 {
		n := new(big.Int).Mul(total.ToBigInt(), new(big.Int).SetUint64(pct))
		n.Quo(n, big100)
		u, err := common.FromBigInt(n)
		if err != nil {
			t.Fatalf("FromBigInt: %v", err)
		}
		return u
	}
	perMomOf := func(pool common.Uint256) common.Uint256 {
		q := new(big.Int).Quo(pool.ToBigInt(), bigMoms)
		u, err := common.FromBigInt(q)
		if err != nil {
			t.Fatalf("FromBigInt: %v", err)
		}
		return u
	}

	for tick := uint64(0); tick <= 12; tick++ {
		epoch := tick * cfg.RewardTickDurationInEpochs

		znn := params.ZnnRewardForEpoch(epoch)
		wantProdPool := pctOf(znn, 50)
		wantDelegPool := pctOf(znn, 24)
		wantSentZ := pctOf(znn, 13)
		wantLiqZ := pctOf(znn, 13)
		wantDelegMom := perMomOf(wantDelegPool)
		wantProdMom := perMomOf(wantProdPool)

		// Production ProtocolParams contract paths:
		gotDelegMom, gotProdMom := params.PillarRewardPerMomentum(epoch)
		if gotDelegMom != wantDelegMom || gotProdMom != wantProdMom {
			t.Fatalf("epoch %d PillarRewardPerMomentum = (%s, %s), want (%s, %s)",
				epoch, gotDelegMom, gotProdMom, wantDelegMom, wantProdMom)
		}
		gotSentZ, gotSentQ := params.SentinelRewardForEpoch(epoch)
		if gotSentZ != wantSentZ {
			t.Fatalf("epoch %d Sentinel ZNN = %s, want %s", epoch, gotSentZ, wantSentZ)
		}
		gotLiqZ, gotLiqQ := params.LiquidityRewardForEpoch(epoch)
		if gotLiqZ != wantLiqZ {
			t.Fatalf("epoch %d Liquidity ZNN = %s, want %s", epoch, gotLiqZ, wantLiqZ)
		}

		// Cross-check abi_common package wrappers agree with ProtocolParams.
		wDel, wProd := abi_common.PillarRewardPerMomentum(epoch)
		wSentZ, wSentQ := abi_common.SentinelRewardForEpoch(epoch)
		wLiqZ, wLiqQ := abi_common.LiquidityRewardForEpoch(epoch)
		if wDel != gotDelegMom || wProd != gotProdMom || wSentZ != gotSentZ || wSentQ != gotSentQ || wLiqZ != gotLiqZ || wLiqQ != gotLiqQ {
			t.Fatalf("epoch %d abi_common wrappers diverged from ProtocolParams", epoch)
		}

		// Separate epoch-pool conservation check (50% + 24% + 13% + 13% == 100%).
		s1, _ := wantProdPool.Add(wantDelegPool)
		s2, _ := s1.Add(gotSentZ)
		totalZ, ov := s2.Add(gotLiqZ)
		if ov || totalZ != znn {
			t.Fatalf("epoch %d ZNN pools sum %s != budget %s", epoch, totalZ, znn)
		}

		qsr := params.QsrRewardForEpoch(epoch)
		wantSentQ := pctOf(qsr, 25)
		wantLiqQ := pctOf(qsr, 25)
		wantStakeQ := pctOf(qsr, 50)

		if gotSentQ != wantSentQ {
			t.Fatalf("epoch %d Sentinel QSR = %s, want %s", epoch, gotSentQ, wantSentQ)
		}
		if gotLiqQ != wantLiqQ {
			t.Fatalf("epoch %d Liquidity QSR = %s, want %s", epoch, gotLiqQ, wantLiqQ)
		}
		gotStakeQ := params.StakeQsrRewardForEpoch(epoch)
		if gotStakeQ != wantStakeQ {
			t.Fatalf("epoch %d Stake QSR = %s, want %s", epoch, gotStakeQ, wantStakeQ)
		}
		if abi_common.StakeQsrRewardPerEpoch(epoch) != gotStakeQ {
			t.Fatalf("epoch %d abi_common.StakeQsrRewardPerEpoch diverged from ProtocolParams", epoch)
		}

		// Separate epoch-pool conservation check (25% + 25% + 50% == 100%).
		qs1, _ := gotSentQ.Add(gotLiqQ)
		totalQ, qov := qs1.Add(gotStakeQ)
		if qov || totalQ != qsr {
			t.Fatalf("epoch %d QSR pools sum %s != budget %s", epoch, totalQ, qsr)
		}
	}
}
