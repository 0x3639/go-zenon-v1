package main

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pillar"
	"github.com/0x3639/go-zenon-v1/internal/rpc"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/token"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

func TestResolveTargetVariablesProfilesAndOverrides(t *testing.T) {
	stress, err := resolveTargetVariables(cliOptions{profile: "stress"})
	if err != nil {
		t.Fatalf("stress profile: %v", err)
	}
	if stress.MaxBasePlasmaInMomentum != 25_200_000 || stress.FusedPlasmaTarget != 10_500_000 ||
		stress.PowPlasmaTarget != 1_050_000 || stress.MaxPriceChangePercent != 10 || stress.PriceChangeDenominator != 20 {
		t.Fatalf("unexpected stress profile: %+v", stress)
	}

	flat, err := resolveTargetVariables(cliOptions{profile: "flat"})
	if err != nil {
		t.Fatalf("flat profile: %v", err)
	}
	if flat.MaxBasePlasmaInMomentum != 25_200_000 || flat.FusedPlasmaTarget != 21_000_000 ||
		flat.PowPlasmaTarget != 1_050_000 || flat.MaxPriceChangePercent != 10 || flat.PriceChangeDenominator != 20 {
		t.Fatalf("unexpected flat profile: %+v", flat)
	}

	if _, err := resolveTargetVariables(cliOptions{profile: "stress", fusedTarget: 25_000_000, powTarget: 1_050_000}); err == nil {
		t.Fatal("expected error when fusedTarget + powTarget > maxBasePlasmaInMomentum")
	}
	if _, err := resolveTargetVariables(cliOptions{profile: "unknown"}); err == nil {
		t.Fatal("expected error for unknown profile")
	}
}

func TestPlasmaSetVarsEndToEndHTTPAndWS(t *testing.T) {
	const (
		chainID uint64 = 73404
		genTs   uint64 = 1_700_000_000
	)

	ks, err := wallet.NewKeyStoreFromMnemonic("abstract affair idle position alien fluid board ordinary exist afraid chapter wood wood guide sun walnut crew perfect place firm poverty model side million")
	if err != nil {
		t.Fatalf("NewKeyStoreFromMnemonic: %v", err)
	}
	defer ks.Zeroize()

	producerKP, err := ks.DeriveForIndex(0)
	if err != nil {
		t.Fatalf("DeriveForIndex(0): %v", err)
	}
	defer producerKP.Zeroize()

	sporkKP, err := ks.DeriveForIndex(2)
	if err != nil {
		t.Fatalf("DeriveForIndex(2): %v", err)
	}
	defer sporkKP.Zeroize()

	// Write an encrypted Zenon KeyFile + password file to test keyfile decryption end-to-end.
	dir := t.TempDir()
	const pw = "test-spork-pass"
	kf, err := ks.Encrypt(pw)
	if err != nil {
		t.Fatalf("Encrypt keyfile: %v", err)
	}
	keyFilePath := filepath.Join(dir, "spork-wallet.json")
	if err := kf.Write(keyFilePath); err != nil {
		t.Fatalf("Write keyfile: %v", err)
	}
	pwFilePath := filepath.Join(dir, "spork.pw")
	if err := os.WriteFile(pwFilePath, []byte(pw+"\n"), 0o600); err != nil {
		t.Fatalf("Write password file: %v", err)
	}

	params, err := common.AlphanetParams().With(func(c *common.ProtocolParamsConfig) {
		c.ChainIdentifier = chainID
		c.GenesisTimestampSec = int64(genTs)
		c.SporkAddress = sporkKP.Address
	})
	if err != nil {
		t.Fatalf("params.With: %v", err)
	}

	nomEng := storage.NewMemEngine()
	cacheEng := storage.NewMemEngine()
	defer func() {
		_ = cacheEng.Close()
		_ = nomEng.Close()
	}()
	nomStore, err := storage.NewVersionedStore(nomEng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	cc, err := cache.NewChainCache(cacheEng)
	if err != nil {
		t.Fatalf("NewChainCache: %v", err)
	}
	ap := chain.NewAccountPool(nomStore)
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:    nomStore,
		ChainCache:  cc,
		AccountPool: ap,
		Params:      params,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer func() { _ = mp.Close() }()

	sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{
		Registry:   supervisor.NewFullRegistry(params),
		Params:     params,
		ChainCache: cc,
	})
	mvm := supervisor.NewMomentumVM(sup)

	// Seed genesis with ZNN/QSR tokens, DynamicPlasmaSpork active, and fused QSR for sporkKP.
	genPatch := storage.NewPatch()
	putContractStorage := func(contract types.Address, subkey, val []byte) {
		pref := chain.AccountStorePrefix(contract)
		k := make([]byte, len(pref)+1+len(subkey))
		copy(k, pref[:])
		k[len(pref)] = chain.PrefixAccountContractStorage
		copy(k[len(pref)+1:], subkey)
		genPatch.Put(k, val)
	}
	znnRaw, _ := token.ABI().PackVariable("tokenInfo",
		types.TokenContract, "Zenon", "ZNN", "zenon.network",
		common.FromUint64(10_000_000_000), common.FromUint64(100_000_000_000),
		uint8(8), true, true, true,
	)
	zk := token.TokenInfoKey(types.ZnnTokenStandard)
	putContractStorage(types.TokenContract, zk[:], znnRaw)

	fusedRaw, _ := plasma.ABI().PackVariable("fusedAmount", common.FromUint64(500_000_000_000))
	fak := plasma.FusedAmountKey(sporkKP.Address)
	putContractStorage(types.PlasmaContract, fak[:], fusedRaw)

	sporkRaw, _ := chain.SporkRecord{
		ID:                types.DynamicPlasmaSpork,
		Name:              "DynamicPlasma",
		Description:       "Testnet DP",
		Activated:         true,
		EnforcementHeight: 0,
	}.EncodeABI()
	sk := chain.NomSporkKey(types.DynamicPlasmaSpork)
	genPatch.Put(sk[:], sporkRaw)

	genMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: chainID,
		Height:          1,
		TimestampUnix:   genTs,
		ChangesHash:     genPatch.PatchHash(),
		PublicKey:       append([]byte(nil), producerKP.Public...),
	}
	genMom.Hash = genMom.ComputeHash()
	sig, _ := producerKP.Sign(genMom.Hash[:])
	genMom.Signature = sig[:]
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: genMom},
		Changes:  genPatch,
	}); err != nil {
		t.Fatalf("commit genesis: %v", err)
	}

	clk := common.NewMockClock(time.Unix(int64(genTs)+100_000, 0).UTC())
	cs := pillar.NewContentSelector(pillar.ContentSelectorConfig{
		MomentumPool: mp,
		AccountPool:  ap,
		MomentumVM:   mvm,
		Params:       params,
	})
	autoRev, err := pillar.NewAutoReceiver(pillar.AutoReceiverConfig{
		MomentumPool: mp,
		AccountPool:  ap,
		Supervisor:   sup,
	})
	if err != nil {
		t.Fatalf("NewAutoReceiver: %v", err)
	}

	produceOne := func() {
		_, _ = autoRev.GenerateRoundRobin(context.Background(), 16)
		mp.AcquireInsert()
		prev, err := mp.Frontier()
		if err != nil || prev == nil {
			mp.ReleaseInsert()
			return
		}
		res, err := cs.SelectAndBuildMomentum(context.Background(), pillar.BuildRequest{
			SlotStartTime: time.Unix(int64(prev.TimestampUnix+10), 0).UTC(),
			ProducerKey:   producerKP,
			NowUnix:       uint64(clk.Now().Unix()),
		})
		if err != nil {
			mp.ReleaseInsert()
			return
		}
		ev, err := mp.AddMomentumTransactionDeferred(res.Tx)
		mp.ReleaseInsert()
		if err == nil {
			ev.Notify()
		}
	}
	// Commit heights 2 (v1; parent height==1) and 3 (first v2 Dynamic Plasma momentum).
	produceOne()
	produceOne()

	// Start background producer loop simulating 10s momentum slots accelerated to 40ms.
	prodCtx, stopProd := context.WithCancel(context.Background())
	prodDone := make(chan struct{})
	go func() {
		defer close(prodDone)
		tk := time.NewTicker(40 * time.Millisecond)
		defer tk.Stop()
		for {
			select {
			case <-prodCtx.Done():
				return
			case <-tk.C:
				produceOne()
			}
		}
	}()
	defer func() {
		stopProd()
		<-prodDone
	}()

	cfg := rpc.DefaultConfig()
	cfg.EnableHTTP = true
	cfg.EnableWS = true
	cfg.HTTPHost = "127.0.0.1"
	cfg.HTTPPort = 0
	cfg.WSHost = "127.0.0.1"
	cfg.WSPort = 0

	srv := rpc.NewServer(cfg, rpc.Backend{
		MomentumPool: mp,
		AccountPool:  ap,
		ChainCache:   cc,
		Supervisor:   sup,
		Params:       params,
		Clock:        clk,
	})
	if err := srv.Start(context.Background()); err != nil {
		t.Fatalf("rpc.Server.Start: %v", err)
	}
	defer func() { _ = srv.Stop() }()

	httpURL := "http://" + srv.HTTPServer().Addr()
	wsURL := "ws://" + srv.WSServer().Addr()

	// 1. Wrong --chain-id must fail fast before signing.
	var out bytes.Buffer
	err = run(context.Background(), cliOptions{
		rpcURL:        httpURL,
		profile:       "stress",
		expectedChain: 1,
		getOnly:       true,
		timeout:       5 * time.Second,
	}, &out)
	if err == nil || !strings.Contains(err.Error(), "chainId mismatch") {
		t.Fatalf("expected chainId mismatch error, got: %v", err)
	}

	// 2. Submit stress profile over HTTP using encrypted keyfile + password file & verify on-chain.
	out.Reset()
	err = run(context.Background(), cliOptions{
		rpcURL:         httpURL,
		profile:        "stress",
		expectedChain:  chainID,
		keyFile:        keyFilePath,
		passwordFile:   pwFilePath,
		accountIndex:   2,
		plasmaHeadroom: 2,
		waitConfirm:    true,
		timeout:        10 * time.Second,
		pollInterval:   30 * time.Millisecond,
	}, &out)
	if err != nil {
		t.Fatalf("stress profile over HTTP failed: %v\noutput:\n%s", err, out.String())
	}
	if !strings.Contains(out.String(), "Verified Active On-Chain PlasmaVariables") ||
		!strings.Contains(out.String(), "MaxBasePlasmaInMomentum = 25200000") ||
		!strings.Contains(out.String(), "FusedPlasmaTarget       = 10500000") {
		t.Fatalf("unexpected HTTP stress output:\n%s", out.String())
	}

	// 3. Submit flat profile over WebSocket & verify on-chain!
	out.Reset()
	err = run(context.Background(), cliOptions{
		rpcURL:         wsURL,
		profile:        "flat",
		expectedChain:  chainID,
		keyFile:        keyFilePath,
		passwordFile:   pwFilePath,
		accountIndex:   2,
		plasmaHeadroom: 2,
		waitConfirm:    true,
		timeout:        10 * time.Second,
		pollInterval:   30 * time.Millisecond,
	}, &out)
	if err != nil {
		t.Fatalf("flat profile over WS failed: %v\noutput:\n%s", err, out.String())
	}
	if !strings.Contains(out.String(), "Verified Active On-Chain PlasmaVariables") ||
		!strings.Contains(out.String(), "FusedPlasmaTarget       = 21000000") {
		t.Fatalf("unexpected WS flat output:\n%s", out.String())
	}

	// 4. Read-only --get over WS reports the updated flat profile without requiring a key.
	out.Reset()
	err = run(context.Background(), cliOptions{
		rpcURL:        wsURL,
		expectedChain: chainID,
		getOnly:       true,
		timeout:       5 * time.Second,
	}, &out)
	if err != nil {
		t.Fatalf("--get over WS failed: %v", err)
	}
	if !strings.Contains(out.String(), "FusedPlasmaTarget       = 21000000") {
		t.Fatalf("--get did not report updated FusedPlasmaTarget:\n%s", out.String())
	}
}
