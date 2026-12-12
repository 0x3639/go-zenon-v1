// Command znn-cli provides Post-Quantum wallet management, AuthRegistry key
// rotation / precommitment / R_PoKoS seed rescue / hybrid stripping, and
// Pillar readiness & consensus-key registration against a Zenon JSON-RPC node.
package main

import (
	"bytes"
	"context"
	"crypto/mlkem"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/signal"
	"path/filepath"
	"strings"
	"syscall"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/rpc"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
	"github.com/0x3639/go-zenon-v1/internal/wallet/pokos"
)

const defaultRPCURL = "http://127.0.0.1:35997"

type rpcClient struct {
	url  string
	http *http.Client
}

func newRPCClient(url string) *rpcClient {
	if strings.TrimSpace(url) == "" {
		url = defaultRPCURL
	}
	return &rpcClient{
		url:  strings.TrimSpace(url),
		http: &http.Client{Timeout: 60 * time.Second},
	}
}

func (c *rpcClient) call(ctx context.Context, method string, params any, out any) error {
	reqPayload, err := json.Marshal(map[string]any{
		"jsonrpc": "2.0",
		"id":      1,
		"method":  method,
		"params":  params,
	})
	if err != nil {
		return err
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, c.url, bytes.NewReader(reqPayload))
	if err != nil {
		return err
	}
	req.Header.Set("Content-Type", "application/json")
	resp, err := c.http.Do(req)
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(io.LimitReader(resp.Body, 8<<20))
	if err != nil {
		return err
	}
	if resp.StatusCode != http.StatusOK {
		return fmt.Errorf("rpc HTTP %d: %s", resp.StatusCode, strings.TrimSpace(string(body)))
	}
	var env struct {
		Result json.RawMessage `json:"result"`
		Error  *struct {
			Code    int    `json:"code"`
			Message string `json:"message"`
		} `json:"error"`
	}
	if err := json.Unmarshal(body, &env); err != nil {
		return fmt.Errorf("rpc decode %s: %w", method, err)
	}
	if env.Error != nil {
		return fmt.Errorf("rpc %s error (%d): %s", method, env.Error.Code, env.Error.Message)
	}
	if out != nil && len(env.Result) > 0 && !bytes.Equal(bytes.TrimSpace(env.Result), []byte("null")) {
		if err := json.Unmarshal(env.Result, out); err != nil {
			return fmt.Errorf("rpc unmarshal %s result: %w", method, err)
		}
	}
	return nil
}

func parseAlgFlag(name string) (uint8, error) {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "", "ed25519", "0", "0x00":
		return crypto.AlgEd25519, nil
	case "mldsa44", "ml-dsa-44", "1", "0x01":
		return crypto.AlgMLDSA44, nil
	case "fndsa512", "fn-dsa-512", "2", "0x02":
		return crypto.AlgFNDSA512, nil
	case "slhdsa128s", "slh-dsa-128s", "3", "0x03":
		return crypto.AlgSLHDSA128s, nil
	case "hybrid", "ed25519+mldsa44", "129", "0x81":
		return crypto.AlgHybridEdMLDSA44, nil
	default:
		return 0, fmt.Errorf("unsupported algorithm %q (want ed25519, mldsa44, fndsa512, slhdsa128s, or hybrid)", name)
	}
}

func openKeyStoreFile(path, password string) (*wallet.KeyStore, error) {
	if strings.TrimSpace(path) == "" {
		return nil, errors.New("--keyfile is required")
	}
	kf, err := wallet.ReadKeyFile(filepath.Clean(path))
	if err != nil {
		return nil, err
	}
	return kf.Decrypt(password)
}

func resolveSignerFromKeyStore(ks *wallet.KeyStore, algFlag string, index uint32, overrideAddr string) (wallet.BlockSigner, error) {
	var alg uint8
	if strings.TrimSpace(algFlag) != "" {
		var err error
		alg, err = parseAlgFlag(algFlag)
		if err != nil {
			return nil, err
		}
	} else {
		alg = ks.DefaultAlgID
	}
	signer, err := ks.DeriveSignerForAlg(alg, index)
	if err != nil {
		return nil, err
	}
	if strings.TrimSpace(overrideAddr) == "" {
		return signer, nil
	}
	addr, err := types.ParseAddress(strings.TrimSpace(overrideAddr))
	if err != nil {
		return nil, err
	}
	if signer.SignerAddress() == addr {
		return signer, nil
	}
	if pqKP, ok := signer.(*wallet.PQKeyPair); ok {
		return wallet.NewPQKeyPairForAddress(addr, pqKP.Key)
	}
	if kp, ok := signer.(*wallet.KeyPair); ok {
		kpCopy := *kp
		kpCopy.Address = addr
		return &kpCopy, nil
	}
	return nil, errors.New("unable to bind signer to override address")
}

type authInfoResp struct {
	Address                string  `json:"address"`
	HasRecord              bool    `json:"hasRecord"`
	ActiveAlgId            uint8   `json:"activeAlgId"`
	ActivePubKeyHash       string  `json:"activePubKeyHash"`
	PendingEffectiveHeight uint64  `json:"pendingEffectiveHeight"`
	RotationNonce          uint64  `json:"rotationNonce"`
	CachedPublicKey        *string `json:"cachedPublicKey"`
	PublicKeyCached        bool    `json:"publicKeyCached"`
	FrontierHeight         uint64  `json:"frontierHeight"`
	GenesisHash            string  `json:"genesisHash"`
	ChainIdentifier        uint64  `json:"chainIdentifier"`
}

type exposureResp struct {
	Address             string               `json:"address"`
	Status              string               `json:"status"`
	HasExposedPublicKey bool                 `json:"hasExposedPublicKey"`
	ExpectedPublicKey   rpc.NullableB64Bytes `json:"expectedPublicKey"`
	FrontierHeight      uint64               `json:"frontierHeight"`
	GenesisHash         string               `json:"genesisHash"`
	ChainIdentifier     uint64               `json:"chainIdentifier"`
}

type securityInfoResp struct {
	StateRootSporkActive          bool   `json:"stateRootSporkActive"`
	PQAccountsSporkActive         bool   `json:"pqAccountsSporkActive"`
	LegacyCryptoSunsetSporkActive bool   `json:"legacyCryptoSunsetSporkActive"`
	FrontierHeight                uint64 `json:"frontierHeight"`
	GenesisHash                   string `json:"genesisHash"`
	ChainIdentifier               uint64 `json:"chainIdentifier"`
}

func fetchSenderNextState(ctx context.Context, client *rpcClient, addr types.Address) (height uint64, prevHash types.Hash, err error) {
	var front *struct {
		Height uint64 `json:"height"`
		Hash   string `json:"hash"`
	}
	if err := client.call(ctx, "ledger.getFrontierAccountBlock", []any{addr.String()}, &front); err != nil {
		return 0, types.ZeroHash, err
	}
	if front == nil || front.Height == 0 {
		return 1, types.ZeroHash, nil
	}
	h, err := types.ParseHash(front.Hash)
	if err != nil {
		return 0, types.ZeroHash, err
	}
	return front.Height + 1, h, nil
}

type pinnedSenderState struct {
	height   uint64
	prevHash types.Hash
}

func buildSignAndPublishUserSend(
	ctx context.Context,
	client *rpcClient,
	signer wallet.BlockSigner,
	toAddr types.Address,
	data []byte,
	proofWitness []byte,
	forceV2 bool,
	postSunsetHybridStrip bool,
) (types.Hash, error) {
	return buildSignAndPublishUserSendPinned(ctx, client, signer, toAddr, data, proofWitness, forceV2, postSunsetHybridStrip, nil)
}

func buildSignAndPublishUserSendPinned(
	ctx context.Context,
	client *rpcClient,
	signer wallet.BlockSigner,
	toAddr types.Address,
	data []byte,
	proofWitness []byte,
	forceV2 bool,
	postSunsetHybridStrip bool,
	pinned *pinnedSenderState,
) (types.Hash, error) {
	var sec securityInfoResp
	if err := client.call(ctx, "embedded.auth.getSecurityInfo", []any{}, &sec); err != nil {
		return types.ZeroHash, err
	}
	var frontMom struct {
		Version         uint64 `json:"version"`
		Height          uint64 `json:"height"`
		Hash            string `json:"hash"`
		ChainIdentifier uint64 `json:"chainIdentifier"`
		NextFusionPrice uint64 `json:"nextFusionPrice"`
		NextWorkPrice   uint64 `json:"nextWorkPrice"`
	}
	if err := client.call(ctx, "ledger.getFrontierMomentum", []any{}, &frontMom); err != nil {
		return types.ZeroHash, err
	}
	momHash, err := types.ParseHash(frontMom.Hash)
	if err != nil {
		return types.ZeroHash, err
	}

	nextH, prevHash, err := fetchSenderNextState(ctx, client, signer.SignerAddress())
	if err != nil {
		return types.ZeroHash, err
	}
	if pinned != nil && (nextH != pinned.height || prevHash != pinned.prevHash) {
		return types.ZeroHash, fmt.Errorf("sender account frontier advanced during proof generation (expected height %d, got %d); please retry", pinned.height, nextH)
	}

	ver := uint64(1)
	if forceV2 || sec.PQAccountsSporkActive || signer.AlgID() != crypto.AlgEd25519 || len(proofWitness) > 0 {
		ver = 2
	}

	var authInfo authInfoResp
	if ver >= 2 {
		if err := client.call(ctx, "embedded.auth.getAuthInfo", []any{signer.SignerAddress().String()}, &authInfo); err != nil {
			return types.ZeroHash, err
		}
	}

	blk := &nom.AccountBlock{
		Version:              ver,
		ChainIdentifier:      frontMom.ChainIdentifier,
		BlockType:            nom.BlockTypeUserSend,
		PreviousHash:         prevHash,
		Height:               nextH,
		MomentumAcknowledged: types.HashHeight{Hash: momHash, Height: frontMom.Height},
		Address:              signer.SignerAddress(),
		ToAddress:            toAddr,
		Amount:               common.ZeroUint256(),
		TokenStandard:        types.ZeroTokenStandard,
		Data:                 data,
		ProofWitness:         proofWitness,
	}
	omitV2PubKey := ver >= 2 && authInfo.PublicKeyCached
	if ver >= 2 {
		if !omitV2PubKey {
			blk.PublicKey = signer.PublicKeyWire()
		}
	} else {
		blk.PublicKey = signer.PublicKeyV1()
	}

	// Query required PoW / available fused plasma from the node.
	var powResp struct {
		AvailablePlasma     uint64 `json:"availablePlasma"`
		BasePlasma          uint64 `json:"basePlasma"`
		RequiredDifficulty  uint64 `json:"requiredDifficulty"`
		RequiredFusedPlasma uint64 `json:"requiredFusedPlasma"`
	}
	var dummySig []byte
	if ver >= 2 {
		if wantSigLen, ok := crypto.ExpectedWireSigSize(signer.AlgID()); ok {
			dummySig = make([]byte, wantSigLen)
			dummySig[0] = signer.AlgID()
		}
		blk.Signature = dummySig
	}
	err = client.call(ctx, "embedded.plasma.getRequiredPoWForAccountBlock", []any{map[string]any{
		"version":      blk.Version,
		"address":      blk.Address.String(),
		"blockType":    blk.BlockType,
		"toAddress":    blk.ToAddress.String(),
		"data":         rpc.B64Bytes(blk.Data),
		"publicKey":    rpc.NullableB64Bytes(blk.PublicKey),
		"signature":    rpc.NullableB64Bytes(dummySig),
		"proofWitness": rpc.NullableB64Bytes(blk.ProofWitness),
	}}, &powResp)
	if err != nil {
		return types.ZeroHash, err
	}

	sporkMask := uint64(0x1f)
	if sec.StateRootSporkActive {
		sporkMask |= uint64(pow.SporkBitStateRoot)
	}
	if sec.PQAccountsSporkActive {
		sporkMask |= uint64(pow.SporkBitPQAccounts)
	}
	if sec.LegacyCryptoSunsetSporkActive {
		sporkMask |= uint64(pow.SporkBitLegacyCryptoSunset)
	}
	basePlasma, err := pow.GetBasePlasmaForAccountBlock(blk, sporkMask)
	if err != nil {
		basePlasma = powResp.BasePlasma
	}
	pF, pW := pow.ActivePrices(frontMom.Version, frontMom.NextFusionPrice, frontMom.NextWorkPrice)
	if pF < pow.MinResourcePrice {
		pF = pow.MinResourcePrice
	}
	if pW < pow.MinResourcePrice {
		pW = pow.MinResourcePrice
	}
	reqFused := (basePlasma*pF + pow.MinResourcePrice - 1) / pow.MinResourcePrice
	if powResp.RequiredFusedPlasma > reqFused {
		reqFused = powResp.RequiredFusedPlasma
	}

	if powResp.AvailablePlasma >= reqFused {
		blk.BasePlasma = basePlasma
		blk.FusedPlasma = reqFused
		blk.TotalPlasma = reqFused
	} else {
		if ver >= 2 {
			blk.Difficulty = 1
			blk.EquiXSolution = make([]byte, pow.EquiXSolutionSize)
			if bp2, err2 := pow.GetBasePlasmaForAccountBlock(blk, sporkMask); err2 == nil && bp2 > basePlasma {
				basePlasma = bp2
			}
		}
		blk.BasePlasma = basePlasma
		blk.FusedPlasma = powResp.AvailablePlasma
		baseCovered := (blk.FusedPlasma * pow.MinResourcePrice) / pF
		var remBase uint64
		if basePlasma > baseCovered {
			remBase = basePlasma - baseCovered
		}
		scaledNeed := (remBase*pW + pow.MinResourcePrice - 1) / pow.MinResourcePrice
		diff := scaledNeed * pow.PoWDifficultyPerPlasma
		if powResp.RequiredDifficulty > diff {
			diff = powResp.RequiredDifficulty
		}
		blk.Difficulty = diff
		if ver >= 2 {
			nonce, sol, mErr := pow.MineEquiXPoW(ctx, blk.ChainIdentifier, blk.Address, blk.PreviousHash, blk.Difficulty)
			if mErr != nil {
				return types.ZeroHash, mErr
			}
			blk.Nonce = nonce
			blk.EquiXSolution = sol
		} else {
			nonce, mErr := pow.MinePoWNonce(ctx, blk.Address, blk.PreviousHash, blk.Difficulty)
			if mErr != nil {
				return types.ZeroHash, mErr
			}
			blk.Nonce = nonce
		}
		blk.TotalPlasma = blk.FusedPlasma + pow.PoWPlasma(blk.Difficulty, true)
	}

	blk.Hash = blk.ComputeHash()
	if ver >= 2 {
		if postSunsetHybridStrip {
			pqKP, ok := signer.(*wallet.PQKeyPair)
			if !ok || pqKP.AlgID() != crypto.AlgHybridEdMLDSA44 {
				return types.ZeroHash, errors.New("post-sunset hybrid strip requires a 0x81 hybrid signer")
			}
			sigW, sErr := pqKP.Key.SignHybridMLDSAHalfBound(crypto.DomainAccountBlockV2, blk.Hash[:])
			if sErr != nil {
				return types.ZeroHash, sErr
			}
			if !omitV2PubKey {
				blk.PublicKey = pqKP.PublicKeyWire()
			} else {
				blk.PublicKey = nil
			}
			blk.Signature = sigW
		} else {
			pubW, sigW, sErr := wallet.SignAccountBlockHashV2(signer, blk.Hash)
			if sErr != nil {
				return types.ZeroHash, sErr
			}
			if !omitV2PubKey {
				blk.PublicKey = pubW
			} else {
				blk.PublicKey = nil
			}
			blk.Signature = sigW
		}
	} else {
		sigV1, sErr := signer.SignV1(blk.Hash[:])
		if sErr != nil {
			return types.ZeroHash, sErr
		}
		blk.PublicKey = signer.PublicKeyV1()
		blk.Signature = sigV1
	}

	wireJSON := rpc.ToRPCAccountBlock(blk, nil, common.AlphanetParams(), false)
	if err := client.call(ctx, "ledger.publishRawTransaction", []any{wireJSON}, nil); err != nil {
		return types.ZeroHash, err
	}
	return blk.Hash, nil
}

func resolvePrevActivePubKeyHash(info authInfoResp, currentSigner wallet.BlockSigner) (types.Hash, error) {
	if info.HasRecord {
		return types.ParseHash(info.ActivePubKeyHash)
	}
	// When no AuthRecord exists yet on AuthRegistry, prevActivePubKeyHash is ZeroHash.
	_ = currentSigner
	return types.ZeroHash, nil
}

func run(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	crypto.AssertMLDSAReady()

	if len(args) < 2 {
		printUsage(stderr)
		return 1
	}
	group := args[0]
	sub := args[1]
	rest := args[2:]

	switch group {
	case "wallet":
		return runWalletCmd(sub, rest, stdout, stderr)
	case "auth":
		return runAuthCmd(ctx, sub, rest, stdout, stderr)
	case "pillar":
		return runPillarCmd(ctx, sub, rest, stdout, stderr)
	default:
		printUsage(stderr)
		return 1
	}
}

func printUsage(w io.Writer) {
	_, _ = fmt.Fprintln(w, `Usage: znn-cli <group> <command> [flags]

Groups & Commands:
  wallet create             Create a KeyFile (v1 classical or v2 PQ / standalone 256-bit PQ seed)
  wallet address            Derive and print an account address from a KeyFile
  auth info                 Query AuthRegistry record and legacy Ed25519 exposure status
  auth rotate               Submit AuthRegistry.RotateKey in-place PQ rotation
  auth precommit            Submit AuthRegistry.PrecommitKey for an unrevealed 0x02 PQ address
  auth rescue-pokos         Generate a WHIR-SHA3-v1 R_PoKoS STARK proof and submit RescueWithPoKoS
  auth upgrade-hybrid       Submit AuthRegistry.UpgradeHybridToPureMLDSA44 (0x81 -> 0x01)
  pillar set-max-version    Submit Pillar.SetMaxProtocolVersion(uint16) readiness attestation
  pillar set-consensus-keys Submit Pillar.SetConsensusKeys(...) PQ consensus & ML-KEM-768 keys
  pillar transfer-stake     Submit Pillar.TransferStakeAddress(name, newStakeAddress)`)
}

func runWalletCmd(sub string, args []string, stdout, stderr io.Writer) int {
	switch sub {
	case "create":
		fs := flag.NewFlagSet("wallet create", flag.ContinueOnError)
		fs.SetOutput(stderr)
		keyfile := fs.String("keyfile", "", "output keyfile path")
		password := fs.String("password", "", "keyfile encryption password")
		algStr := fs.String("alg", "mldsa44", "default algorithm (ed25519, mldsa44, fndsa512, slhdsa128s, hybrid)")
		pqSeed := fs.Bool("pq-seed", false, "use standalone 256-bit CSPRNG PQ seed (no classical BIP-39 mnemonic)")
		if err := fs.Parse(args); err != nil {
			return 1
		}
		if *keyfile == "" {
			_, _ = fmt.Fprintln(stderr, "error: --keyfile is required")
			return 1
		}
		alg, err := parseAlgFlag(*algStr)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		var (
			ks *wallet.KeyStore
			kf *wallet.KeyFile
		)
		if *pqSeed {
			ks, err = wallet.NewRandomPQSeedKeyStore(alg)
			if err != nil {
				_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
				return 1
			}
			defer ks.Zeroize()
			kf, err = ks.Encrypt(*password)
		} else {
			ks, err = wallet.NewRandomKeyStore()
			if err != nil {
				_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
				return 1
			}
			defer ks.Zeroize()
			if alg == crypto.AlgEd25519 {
				kf, err = ks.Encrypt(*password)
			} else {
				kf, err = ks.EncryptV2(*password, alg)
			}
		}
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		if err := kf.Write(*keyfile); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		out, _ := json.Marshal(map[string]any{
			"keyfile":      filepath.Clean(*keyfile),
			"baseAddress":  kf.BaseAddress.String(),
			"version":      kf.Version,
			"defaultAlgId": alg,
			"seedMode":     ks.SeedMode,
		})
		_, _ = fmt.Fprintln(stdout, string(out))
		return 0

	case "address":
		fs := flag.NewFlagSet("wallet address", flag.ContinueOnError)
		fs.SetOutput(stderr)
		keyfile := fs.String("keyfile", "", "keyfile path")
		password := fs.String("password", "", "keyfile password")
		algStr := fs.String("alg", "", "algorithm override (ed25519, mldsa44, fndsa512, slhdsa128s, hybrid)")
		idx := fs.Uint("index", 0, "derivation account index")
		if err := fs.Parse(args); err != nil {
			return 1
		}
		ks, err := openKeyStoreFile(*keyfile, *password)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer ks.Zeroize()
		signer, err := resolveSignerFromKeyStore(ks, *algStr, uint32(*idx), "")
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		_, _ = fmt.Fprintln(stdout, signer.SignerAddress().String())
		return 0

	default:
		printUsage(stderr)
		return 1
	}
}

func runAuthCmd(ctx context.Context, sub string, args []string, stdout, stderr io.Writer) int {
	switch sub {
	case "info":
		fs := flag.NewFlagSet("auth info", flag.ContinueOnError)
		fs.SetOutput(stderr)
		url := fs.String("url", defaultRPCURL, "node HTTP JSON-RPC URL")
		addrStr := fs.String("address", "", "target Zenon address")
		if err := fs.Parse(args); err != nil {
			return 1
		}
		addr, err := types.ParseAddress(*addrStr)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: invalid --address: %v\n", err)
			return 1
		}
		client := newRPCClient(*url)
		var info authInfoResp
		if err := client.call(ctx, "embedded.auth.getAuthInfo", []any{addr.String()}, &info); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		var exp exposureResp
		if err := client.call(ctx, "embedded.auth.getExposureStatus", []any{addr.String()}, &exp); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		out, _ := json.Marshal(map[string]any{"authInfo": info, "exposure": exp})
		_, _ = fmt.Fprintln(stdout, string(out))
		return 0

	case "rotate":
		fs := flag.NewFlagSet("auth rotate", flag.ContinueOnError)
		fs.SetOutput(stderr)
		url := fs.String("url", defaultRPCURL, "node HTTP JSON-RPC URL")
		keyfile := fs.String("keyfile", "", "current signer keyfile")
		password := fs.String("password", "", "current signer password")
		algStr := fs.String("alg", "", "current signer algorithm")
		idx := fs.Uint("index", 0, "current signer index")
		senderAddrStr := fs.String("address", "", "explicit rotated sender address override")
		newKeyfile := fs.String("new-keyfile", "", "destination PQ keyfile (defaults to --keyfile)")
		newPassword := fs.String("new-password", "", "destination PQ password (defaults to --password)")
		newAlgStr := fs.String("new-alg", "mldsa44", "destination PQ algorithm (mldsa44, fndsa512, slhdsa128s, hybrid)")
		newIdx := fs.Uint("new-index", 0, "destination PQ index")
		if err := fs.Parse(args); err != nil {
			return 1
		}
		ks, err := openKeyStoreFile(*keyfile, *password)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer ks.Zeroize()
		curSigner, err := resolveSignerFromKeyStore(ks, *algStr, uint32(*idx), *senderAddrStr)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}

		destKS := ks
		if *newKeyfile != "" && filepath.Clean(*newKeyfile) != filepath.Clean(*keyfile) {
			pw := *newPassword
			if pw == "" {
				pw = *password
			}
			destKS, err = openKeyStoreFile(*newKeyfile, pw)
			if err != nil {
				_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
				return 1
			}
			defer destKS.Zeroize()
		}
		newAlg, err := parseAlgFlag(*newAlgStr)
		if err != nil || newAlg == crypto.AlgEd25519 {
			_, _ = fmt.Fprintln(stderr, "error: --new-alg must be a PQ or hybrid algorithm")
			return 1
		}
		destSignerAny, err := destKS.DeriveSignerForAlg(newAlg, uint32(*newIdx))
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		destPQ := destSignerAny.(*wallet.PQKeyPair)
		defer destPQ.Zeroize()

		client := newRPCClient(*url)
		var info authInfoResp
		if err := client.call(ctx, "embedded.auth.getAuthInfo", []any{curSigner.SignerAddress().String()}, &info); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		genHash, err := types.ParseHash(info.GenesisHash)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		nextH, senderPrevHash, err := fetchSenderNextState(ctx, client, curSigner.SignerAddress())
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		prevHash, err := resolvePrevActivePubKeyHash(info, curSigner)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		newPubRaw, popSigWire, _, err := pokos.SignAuthPop(destPQ, pokos.AuthPopInput{
			ChainIdentifier:       info.ChainIdentifier,
			GenesisMomentumHash:   genHash,
			OpByte:                pokos.OpRotateKey,
			TargetAddress:         curSigner.SignerAddress(),
			SenderAddress:         curSigner.SignerAddress(),
			SenderHeight:          nextH,
			ExpectedRotationNonce: info.RotationNonce,
			PrevActivePubKeyHash:  prevHash,
		})
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		calldata, err := auth_registry.ABI().PackMethod("RotateKey", newAlg, info.RotationNonce, newPubRaw, popSigWire)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		txHash, err := buildSignAndPublishUserSendPinned(ctx, client, curSigner, types.AuthRegistryContract, calldata, nil, true, false, &pinnedSenderState{
			height:   nextH,
			prevHash: senderPrevHash,
		})
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		_, _ = fmt.Fprintln(stdout, txHash.String())
		return 0

	case "precommit":
		fs := flag.NewFlagSet("auth precommit", flag.ContinueOnError)
		fs.SetOutput(stderr)
		url := fs.String("url", defaultRPCURL, "node HTTP JSON-RPC URL")
		keyfile := fs.String("keyfile", "", "sender keyfile")
		password := fs.String("password", "", "sender password")
		algStr := fs.String("alg", "", "sender algorithm")
		idx := fs.Uint("index", 0, "sender index")
		targetStr := fs.String("target", "", "optional unrevealed 0x02 PQ target address (defaults to derived destination PQ address)")
		newKeyfile := fs.String("new-keyfile", "", "destination PQ keyfile (defaults to --keyfile)")
		newPassword := fs.String("new-password", "", "destination PQ password")
		newAlgStr := fs.String("new-alg", "mldsa44", "destination PQ algorithm")
		newIdx := fs.Uint("new-index", 0, "destination PQ index")
		if err := fs.Parse(args); err != nil {
			return 1
		}
		ks, err := openKeyStoreFile(*keyfile, *password)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer ks.Zeroize()
		senderSigner, err := resolveSignerFromKeyStore(ks, *algStr, uint32(*idx), "")
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		destKS := ks
		if *newKeyfile != "" && filepath.Clean(*newKeyfile) != filepath.Clean(*keyfile) {
			pw := *newPassword
			if pw == "" {
				pw = *password
			}
			destKS, err = openKeyStoreFile(*newKeyfile, pw)
			if err != nil {
				_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
				return 1
			}
			defer destKS.Zeroize()
		}
		newAlg, err := parseAlgFlag(*newAlgStr)
		if err != nil || newAlg == crypto.AlgEd25519 {
			_, _ = fmt.Fprintln(stderr, "error: --new-alg must be a PQ or hybrid algorithm")
			return 1
		}
		destSignerAny, err := destKS.DeriveSignerForAlg(newAlg, uint32(*newIdx))
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		destPQ := destSignerAny.(*wallet.PQKeyPair)
		defer destPQ.Zeroize()

		targetAddr := destPQ.Address
		if strings.TrimSpace(*targetStr) != "" {
			targetAddr, err = types.ParseAddress(*targetStr)
			if err != nil {
				_, _ = fmt.Fprintf(stderr, "error: invalid --target: %v\n", err)
				return 1
			}
			if !types.IsPQUserAddress(targetAddr) || targetAddr != destPQ.Address {
				_, _ = fmt.Fprintf(stderr, "error: --target %s must match derived 0x02 PQ destination address %s\n", targetAddr, destPQ.Address)
				return 1
			}
		}

		client := newRPCClient(*url)
		var info authInfoResp
		if err := client.call(ctx, "embedded.auth.getAuthInfo", []any{targetAddr.String()}, &info); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		genHash, err := types.ParseHash(info.GenesisHash)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: invalid genesisHash: %v\n", err)
			return 1
		}
		nextH, senderPrevHash, err := fetchSenderNextState(ctx, client, senderSigner.SignerAddress())
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		newPubRaw, popSigWire, _, err := pokos.SignAuthPop(destPQ, pokos.AuthPopInput{
			ChainIdentifier:       info.ChainIdentifier,
			GenesisMomentumHash:   genHash,
			OpByte:                pokos.OpPrecommitKey,
			TargetAddress:         targetAddr,
			SenderAddress:         senderSigner.SignerAddress(),
			SenderHeight:          nextH,
			ExpectedRotationNonce: info.RotationNonce,
			PrevActivePubKeyHash:  types.ZeroHash,
		})
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		calldata, err := auth_registry.ABI().PackMethod("PrecommitKey", targetAddr, newAlg, newPubRaw, popSigWire)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		txHash, err := buildSignAndPublishUserSendPinned(ctx, client, senderSigner, types.AuthRegistryContract, calldata, nil, true, false, &pinnedSenderState{
			height:   nextH,
			prevHash: senderPrevHash,
		})
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		_, _ = fmt.Fprintln(stdout, txHash.String())
		return 0

	case "rescue-pokos":
		fs := flag.NewFlagSet("auth rescue-pokos", flag.ContinueOnError)
		fs.SetOutput(stderr)
		url := fs.String("url", defaultRPCURL, "node HTTP JSON-RPC URL")
		senderKeyfile := fs.String("sender-keyfile", "", "PQ relayer/sender keyfile")
		senderPassword := fs.String("sender-password", "", "PQ relayer/sender password")
		senderAlgStr := fs.String("sender-alg", "", "PQ relayer/sender algorithm")
		senderIdx := fs.Uint("sender-index", 0, "PQ relayer/sender index")
		legacyKeyfile := fs.String("legacy-keyfile", "", "legacy BIP-39 keyfile holding the 0x00 Ed25519 seed")
		legacyPassword := fs.String("legacy-password", "", "legacy BIP-39 keyfile password")
		legacyIdx := fs.Uint("legacy-index", 0, "legacy 0x00 derivation index")
		newKeyfile := fs.String("new-keyfile", "", "destination PQ keyfile (defaults to --sender-keyfile)")
		newPassword := fs.String("new-password", "", "destination PQ password")
		newAlgStr := fs.String("new-alg", "mldsa44", "destination PQ algorithm (mldsa44, fndsa512, slhdsa128s)")
		newIdx := fs.Uint("new-index", 0, "destination PQ index")
		if err := fs.Parse(args); err != nil {
			return 1
		}

		senderKS, err := openKeyStoreFile(*senderKeyfile, *senderPassword)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer senderKS.Zeroize()
		senderSigner, err := resolveSignerFromKeyStore(senderKS, *senderAlgStr, uint32(*senderIdx), "")
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}

		legKS, err := openKeyStoreFile(*legacyKeyfile, *legacyPassword)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer legKS.Zeroize()
		legKP, err := legKS.DeriveForIndexPath(uint32(*legacyIdx))
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer legKP.Zeroize()
		edSeed, err := pokos.ExtractEd25519Seed(legKP)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer clear(edSeed[:])

		destKS := senderKS
		if *newKeyfile != "" && filepath.Clean(*newKeyfile) != filepath.Clean(*senderKeyfile) {
			pw := *newPassword
			if pw == "" {
				pw = *senderPassword
			}
			destKS, err = openKeyStoreFile(*newKeyfile, pw)
			if err != nil {
				_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
				return 1
			}
			defer destKS.Zeroize()
		}
		newAlg, err := parseAlgFlag(*newAlgStr)
		if err != nil || newAlg == crypto.AlgEd25519 {
			_, _ = fmt.Fprintln(stderr, "error: --new-alg must be a pure PQ algorithm")
			return 1
		}
		destSignerAny, err := destKS.DeriveSignerForAlg(newAlg, uint32(*newIdx))
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		destPQ := destSignerAny.(*wallet.PQKeyPair)
		defer destPQ.Zeroize()

		client := newRPCClient(*url)
		var sec securityInfoResp
		if err := client.call(ctx, "embedded.auth.getSecurityInfo", []any{}, &sec); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		var exp exposureResp
		if err := client.call(ctx, "embedded.auth.getExposureStatus", []any{legKP.Address.String()}, &exp); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		var hasExp uint8
		var expectedPK [32]byte
		switch exp.Status {
		case "unexposed":
			hasExp = 0
		case "exposed":
			hasExp = 1
			if len(exp.ExpectedPublicKey) != 32 {
				_, _ = fmt.Fprintln(stderr, "error: node returned exposed status without 32-byte expectedPublicKey")
				return 1
			}
			copy(expectedPK[:], exp.ExpectedPublicKey)
		default:
			_, _ = fmt.Fprintf(stderr, "error: target %s exposure status is %q\n", legKP.Address, exp.Status)
			return 1
		}
		genHash, err := types.ParseHash(exp.GenesisHash)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: invalid genesisHash: %v\n", err)
			return 1
		}
		nextH, senderPrevHash, err := fetchSenderNextState(ctx, client, senderSigner.SignerAddress())
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}

		bundle, err := pokos.BuildPoKoSRescue(edSeed, destPQ, pokos.RescueRequest{
			ChainIdentifier:     exp.ChainIdentifier,
			GenesisMomentumHash: genHash,
			TargetAddress:       legKP.Address,
			SenderAddress:       senderSigner.SignerAddress(),
			SenderHeight:        nextH,
			HasExposedPK:        hasExp,
			ExpectedPubKeyA:     expectedPK,
			SunsetActive:        sec.LegacyCryptoSunsetSporkActive,
		})
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		calldata, err := auth_registry.ABI().PackMethod("RescueWithPoKoS", bundle.TargetAddress, bundle.AlgID, bundle.NewPublicKeyRaw, bundle.NewKeyPopSignature)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		txHash, err := buildSignAndPublishUserSendPinned(ctx, client, senderSigner, types.AuthRegistryContract, calldata, bundle.ProofWitness, true, false, &pinnedSenderState{
			height:   nextH,
			prevHash: senderPrevHash,
		})
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		_, _ = fmt.Fprintln(stdout, txHash.String())
		return 0

	case "upgrade-hybrid":
		fs := flag.NewFlagSet("auth upgrade-hybrid", flag.ContinueOnError)
		fs.SetOutput(stderr)
		url := fs.String("url", defaultRPCURL, "node HTTP JSON-RPC URL")
		keyfile := fs.String("keyfile", "", "BIP-39 keyfile holding the 0x81 hybrid key")
		password := fs.String("password", "", "keyfile password")
		idx := fs.Uint("index", 0, "hybrid derivation index")
		addrOverride := fs.String("address", "", "explicit rotated address override")
		if err := fs.Parse(args); err != nil {
			return 1
		}
		ks, err := openKeyStoreFile(*keyfile, *password)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer ks.Zeroize()
		signer, err := resolveSignerFromKeyStore(ks, "hybrid", uint32(*idx), *addrOverride)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		hybridKP := signer.(*wallet.PQKeyPair)
		defer hybridKP.Zeroize()

		client := newRPCClient(*url)
		var sec securityInfoResp
		if err := client.call(ctx, "embedded.auth.getSecurityInfo", []any{}, &sec); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		var info authInfoResp
		if err := client.call(ctx, "embedded.auth.getAuthInfo", []any{hybridKP.Address.String()}, &info); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		genHash, err := types.ParseHash(info.GenesisHash)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: invalid genesisHash: %v\n", err)
			return 1
		}
		nextH, senderPrevHash, err := fetchSenderNextState(ctx, client, hybridKP.Address)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		var prevHash types.Hash
		if info.HasRecord {
			prevHash, err = types.ParseHash(info.ActivePubKeyHash)
			if err != nil {
				_, _ = fmt.Fprintf(stderr, "error: invalid activePubKeyHash: %v\n", err)
				return 1
			}
		}
		popSig, _, err := pokos.SignUpgradeHybridPop(hybridKP, pokos.AuthPopInput{
			ChainIdentifier:       info.ChainIdentifier,
			GenesisMomentumHash:   genHash,
			OpByte:                pokos.OpUpgradeHybrid,
			TargetAddress:         hybridKP.Address,
			SenderAddress:         hybridKP.Address,
			SenderHeight:          nextH,
			ExpectedRotationNonce: info.RotationNonce,
			PrevActivePubKeyHash:  prevHash,
		})
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		calldata, err := auth_registry.ABI().PackMethod("UpgradeHybridToPureMLDSA44", info.RotationNonce, popSig)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		txHash, err := buildSignAndPublishUserSendPinned(ctx, client, hybridKP, types.AuthRegistryContract, calldata, nil, true, sec.LegacyCryptoSunsetSporkActive, &pinnedSenderState{
			height:   nextH,
			prevHash: senderPrevHash,
		})
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		_, _ = fmt.Fprintln(stdout, txHash.String())
		return 0

	default:
		printUsage(stderr)
		return 1
	}
}

func runPillarCmd(ctx context.Context, sub string, args []string, stdout, stderr io.Writer) int {
	switch sub {
	case "set-max-version":
		fs := flag.NewFlagSet("pillar set-max-version", flag.ContinueOnError)
		fs.SetOutput(stderr)
		url := fs.String("url", defaultRPCURL, "node HTTP JSON-RPC URL")
		keyfile := fs.String("keyfile", "", "Pillar stake/producer keyfile")
		password := fs.String("password", "", "keyfile password")
		algStr := fs.String("alg", "", "signer algorithm")
		idx := fs.Uint("index", 0, "signer index")
		addrOverride := fs.String("address", "", "explicit rotated address override")
		ver := fs.Uint("version", 2, "maximum supported protocol version (uint16)")
		if err := fs.Parse(args); err != nil {
			return 1
		}
		if *ver == 0 || *ver > 0xffff {
			_, _ = fmt.Fprintln(stderr, "error: --version must be in 1..65535")
			return 1
		}
		ks, err := openKeyStoreFile(*keyfile, *password)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer ks.Zeroize()
		signer, err := resolveSignerFromKeyStore(ks, *algStr, uint32(*idx), *addrOverride)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		calldata, err := pillar.ABI().PackMethod("SetMaxProtocolVersion", uint16(*ver))
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		txHash, err := buildSignAndPublishUserSend(ctx, newRPCClient(*url), signer, types.PillarContract, calldata, nil, false, false)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		_, _ = fmt.Fprintln(stdout, txHash.String())
		return 0

	case "transfer-stake":
		fs := flag.NewFlagSet("pillar transfer-stake", flag.ContinueOnError)
		fs.SetOutput(stderr)
		url := fs.String("url", defaultRPCURL, "node HTTP JSON-RPC URL")
		keyfile := fs.String("keyfile", "", "current Pillar stake keyfile")
		password := fs.String("password", "", "keyfile password")
		algStr := fs.String("alg", "", "signer algorithm")
		idx := fs.Uint("index", 0, "signer index")
		addrOverride := fs.String("address", "", "explicit rotated address override")
		name := fs.String("name", "", "Pillar name")
		newStakeStr := fs.String("new-stake-address", "", "destination 0x00 or 0x02 stake address")
		if err := fs.Parse(args); err != nil {
			return 1
		}
		newStakeAddr, err := types.ParseAddress(*newStakeStr)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: invalid --new-stake-address: %v\n", err)
			return 1
		}
		ks, err := openKeyStoreFile(*keyfile, *password)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer ks.Zeroize()
		signer, err := resolveSignerFromKeyStore(ks, *algStr, uint32(*idx), *addrOverride)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		calldata, err := pillar.ABI().PackMethod("TransferStakeAddress", *name, newStakeAddr)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		txHash, err := buildSignAndPublishUserSend(ctx, newRPCClient(*url), signer, types.PillarContract, calldata, nil, false, false)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		_, _ = fmt.Fprintln(stdout, txHash.String())
		return 0

	case "set-consensus-keys":
		fs := flag.NewFlagSet("pillar set-consensus-keys", flag.ContinueOnError)
		fs.SetOutput(stderr)
		url := fs.String("url", defaultRPCURL, "node HTTP JSON-RPC URL")
		keyfile := fs.String("keyfile", "", "Pillar stake/producer keyfile")
		password := fs.String("password", "", "keyfile password")
		algStr := fs.String("alg", "", "sender signer algorithm")
		idx := fs.Uint("index", 0, "sender signer index")
		addrOverride := fs.String("address", "", "explicit rotated sender address override")
		consKeyfile := fs.String("consensus-keyfile", "", "PQ consensus keyfile (defaults to --keyfile)")
		consPassword := fs.String("consensus-password", "", "PQ consensus password")
		consAlgStr := fs.String("consensus-alg", "mldsa44", "PQ consensus signature algorithm (mldsa44, fndsa512, slhdsa128s)")
		consIdx := fs.Uint("consensus-index", 0, "PQ consensus index")
		transportKeyPath := fs.String("transport-pq-key", "", "required path to persistent network-pq-private-key")
		mlkemOutPath := fs.String("mlkem-seed-out", "", "path to persist newly generated 64B ML-KEM-768 seed hex (0600; required unless --mlkem-pub-hex is set)")
		mlkemPubHex := fs.String("mlkem-pub-hex", "", "existing 1184-byte ML-KEM-768 encapsulation key hex")
		if err := fs.Parse(args); err != nil {
			return 1
		}
		if strings.TrimSpace(*transportKeyPath) == "" {
			_, _ = fmt.Fprintln(stderr, "error: --transport-pq-key is required so the registered P2P ML-DSA-44 key is persisted on disk")
			return 1
		}
		if strings.TrimSpace(*mlkemPubHex) == "" && strings.TrimSpace(*mlkemOutPath) == "" {
			_, _ = fmt.Fprintln(stderr, "error: either --mlkem-pub-hex or --mlkem-seed-out is required so the ML-KEM-768 decapsulation key is persisted")
			return 1
		}
		ks, err := openKeyStoreFile(*keyfile, *password)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer ks.Zeroize()
		senderSigner, err := resolveSignerFromKeyStore(ks, *algStr, uint32(*idx), *addrOverride)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}

		consKS := ks
		if *consKeyfile != "" && filepath.Clean(*consKeyfile) != filepath.Clean(*keyfile) {
			pw := *consPassword
			if pw == "" {
				pw = *password
			}
			consKS, err = openKeyStoreFile(*consKeyfile, pw)
			if err != nil {
				_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
				return 1
			}
			defer consKS.Zeroize()
		}
		consAlg, err := parseAlgFlag(*consAlgStr)
		if err != nil || !crypto.IsPurePQAlg(consAlg) {
			_, _ = fmt.Fprintln(stderr, "error: --consensus-alg must be mldsa44, fndsa512, or slhdsa128s")
			return 1
		}
		consPQ, err := consKS.DerivePQForIndex(consAlg, uint32(*consIdx))
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		defer consPQ.Zeroize()

		tk, tErr := p2p.LoadOrGeneratePQPrivateKey(filepath.Clean(*transportKeyPath))
		if tErr != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", tErr)
			return 1
		}
		transportPub := tk.PublicKeyBytes()
		tk.Zeroize()

		var (
			mlkemPub     []byte
			mlkemTmpPath string
			mlkemDest    string
		)
		defer func() {
			if mlkemTmpPath != "" {
				_ = os.Remove(mlkemTmpPath)
			}
		}()
		if *mlkemPubHex != "" {
			rawHex := strings.TrimPrefix(strings.TrimPrefix(strings.TrimSpace(*mlkemPubHex), "0x"), "0X")
			mlkemPub, err = hex.DecodeString(rawHex)
			if err != nil {
				_, _ = fmt.Fprintf(stderr, "error: invalid --mlkem-pub-hex: %v\n", err)
				return 1
			}
		} else {
			dk, kErr := mlkem.GenerateKey768()
			if kErr != nil {
				_, _ = fmt.Fprintf(stderr, "error: %v\n", kErr)
				return 1
			}
			mlkemPub = dk.EncapsulationKey().Bytes()
			if *mlkemOutPath != "" {
				mlkemDest = filepath.Clean(*mlkemOutPath)
				if _, stErr := os.Stat(mlkemDest); stErr == nil {
					_, _ = fmt.Fprintf(stderr, "error: refusing to overwrite existing --mlkem-seed-out %q\n", mlkemDest)
					return 1
				} else if !errors.Is(stErr, os.ErrNotExist) {
					_, _ = fmt.Fprintf(stderr, "error: stat --mlkem-seed-out %q: %v\n", mlkemDest, stErr)
					return 1
				}
				if err := os.MkdirAll(filepath.Dir(mlkemDest), 0o700); err != nil {
					_, _ = fmt.Fprintf(stderr, "error: create --mlkem-seed-out parent dir: %v\n", err)
					return 1
				}
				tmpF, tErr := os.CreateTemp(filepath.Dir(mlkemDest), ".mlkem-seed-*.tmp")
				if tErr != nil {
					_, _ = fmt.Fprintf(stderr, "error: stage --mlkem-seed-out: %v\n", tErr)
					return 1
				}
				mlkemTmpPath = tmpF.Name()
				_ = tmpF.Chmod(0o600)
				seedHex := hex.EncodeToString(dk.Bytes())
				_, wErr := tmpF.Write([]byte(seedHex))
				sErr := tmpF.Sync()
				cErr := tmpF.Close()
				if wErr != nil || sErr != nil || cErr != nil {
					_, _ = fmt.Fprintf(stderr, "error: write --mlkem-seed-out: %v\n", errors.Join(wErr, sErr, cErr))
					return 1
				}
			}
		}

		client := newRPCClient(*url)
		var sec securityInfoResp
		if err := client.call(ctx, "embedded.auth.getSecurityInfo", []any{}, &sec); err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		consPubRaw := consPQ.PublicKeyWire()[1:]
		popDigest := pillar.BuildConsensusKeysPopDigest(
			sec.ChainIdentifier,
			senderSigner.SignerAddress(),
			consAlg,
			consPubRaw,
			nil,
			nil,
			mlkemPub,
			transportPub,
		)
		popSig, err := consPQ.SignBound(pillar.DomainPillarConsensusKeysV1, popDigest[:])
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		calldata, err := pillar.ABI().PackMethod(
			"SetConsensusKeys",
			consAlg,
			consPubRaw,
			[]byte(nil),
			[]byte(nil),
			mlkemPub,
			transportPub,
			popSig,
		)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		txHash, err := buildSignAndPublishUserSend(ctx, client, senderSigner, types.PillarContract, calldata, nil, false, false)
		if err != nil {
			_, _ = fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		if mlkemTmpPath != "" && mlkemDest != "" {
			if lErr := os.Link(mlkemTmpPath, mlkemDest); lErr != nil {
				_, _ = fmt.Fprintf(stderr, "error: tx %s published, failed linking --mlkem-seed-out %q (staged at %q): %v\n", txHash, mlkemDest, mlkemTmpPath, lErr)
				mlkemTmpPath = "" // preserve staged seed file on disk
				return 1
			}
		}
		_, _ = fmt.Fprintln(stdout, txHash.String())
		return 0

	default:
		printUsage(stderr)
		return 1
	}
}

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	defer stop()
	os.Exit(run(ctx, os.Args[1:], os.Stdout, os.Stderr))
}
