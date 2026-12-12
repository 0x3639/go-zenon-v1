package main

import (
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func TestPQDevnetTimingBuildsValidProtocolParams(t *testing.T) {
	t.Parallel()
	dt := DefaultPQDevnetTiming(1_700_000_000, types.SporkContract)
	params, err := dt.BuildProtocolParams()
	if err != nil {
		t.Fatalf("BuildProtocolParams: %v", err)
	}
	if !params.Phase1ASporksEnabled() {
		t.Fatal("expected Phase1ASporksEnabled=true")
	}
	if params.ChainIdentifier() != PQChainID {
		t.Fatalf("ChainIdentifier = %d, want %d", params.ChainIdentifier(), PQChainID)
	}
	pc := params.Config()
	if pc.BlockTimeSec != 2 || pc.EpochDurationSec != 16 || pc.HardForkReadinessStakeBps != 8500 || pc.HardForkReadinessEpochs != 2 {
		t.Fatalf("unexpected devnet timing: blockTime=%d epoch=%d bps=%d epochs=%d",
			pc.BlockTimeSec, pc.EpochDurationSec, pc.HardForkReadinessStakeBps, pc.HardForkReadinessEpochs)
	}
	if params.EffectiveMaxProtocolVersion() != common.ProtocolVersionPhase1ESunset {
		t.Fatalf("EffectiveMaxProtocolVersion = %d, want %d", params.EffectiveMaxProtocolVersion(), common.ProtocolVersionPhase1ESunset)
	}
}

func TestAccountBlockToRPCMapIncludesPQFields(t *testing.T) {
	t.Parallel()
	blk := &nom.AccountBlock{
		Version:       2,
		Height:        1,
		Amount:        Coins(10),
		EquiXSolution: make([]byte, 16),
		ProofWitness:  []byte{0x10, 0x01, 0x02},
	}
	m := AccountBlockToRPCMap(blk)
	if _, ok := m["equiXSolution"]; !ok {
		t.Fatal("missing equiXSolution in RPC map")
	}
	if _, ok := m["proofWitness"]; !ok {
		t.Fatal("missing proofWitness in RPC map")
	}
	if m["version"] != uint64(2) {
		t.Fatalf("version = %v, want 2", m["version"])
	}
}
