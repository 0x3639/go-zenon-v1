package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto/rand"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/rpc"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

const OneCoin uint64 = 100_000_000

func Coins(n uint64) common.Uint256 {
	v, _ := common.FromUint64(n).Mul(common.FromUint64(OneCoin))
	return v
}

type RPCErrorObj struct {
	Code    int64  `json:"code"`
	Message string `json:"message"`
}

func (e *RPCErrorObj) Error() string {
	return fmt.Sprintf("RPC error %d: %s", e.Code, e.Message)
}

type RPCMomentum struct {
	Version         uint64            `json:"version"`
	ChainIdentifier uint64            `json:"chainIdentifier"`
	Hash            string            `json:"hash"`
	PreviousHash    string            `json:"previousHash"`
	Height          uint64            `json:"height"`
	Timestamp       int64             `json:"timestamp"`
	ChangesHash     string            `json:"changesHash"`
	StateRoot       string            `json:"stateRoot,omitempty"`
	NextFusionPrice uint64            `json:"nextFusionPrice,omitempty"`
	NextWorkPrice   uint64            `json:"nextWorkPrice,omitempty"`
	PublicKey       *string           `json:"publicKey,omitempty"`
	Signature       *string           `json:"signature,omitempty"`
	Producer        string            `json:"producer"`
	Content         []json.RawMessage `json:"content"`
}

type RPCNetworkInfo struct {
	NumPeers int               `json:"numPeers"`
	Peers    []json.RawMessage `json:"peers"`
}

type RPCAuthSecurityInfo struct {
	ContractAddress               string `json:"contractAddress"`
	StateRootSporkActive          bool   `json:"stateRootSporkActive"`
	PQAccountsSporkActive         bool   `json:"pqAccountsSporkActive"`
	LegacyCryptoSunsetSporkActive bool   `json:"legacyCryptoSunsetSporkActive"`
	FrontierHeight                uint64 `json:"frontierHeight"`
	GenesisHash                   string `json:"genesisHash"`
	ChainIdentifier               uint64 `json:"chainIdentifier"`
}

type RPCAuthInfo struct {
	Address                string               `json:"address"`
	HasRecord              bool                 `json:"hasRecord"`
	ActiveAlgId            uint8                `json:"activeAlgId"`
	ActivePublicKey        rpc.NullableB64Bytes `json:"activePublicKey"`
	ActivePubKeyHash       string               `json:"activePubKeyHash"`
	PendingAlgId           uint8                `json:"pendingAlgId"`
	PendingEffectiveHeight uint64               `json:"pendingEffectiveHeight"`
	RotationNonce          uint64               `json:"rotationNonce"`
	PublicKeyCached        bool                 `json:"publicKeyCached"`
	FrontierHeight         uint64               `json:"frontierHeight"`
	GenesisHash            string               `json:"genesisHash"`
	ChainIdentifier        uint64               `json:"chainIdentifier"`
}

type RPCExposureStatus struct {
	Address             string               `json:"address"`
	Status              string               `json:"status"`
	HasExposedPublicKey bool                 `json:"hasExposedPublicKey"`
	ExpectedPublicKey   rpc.NullableB64Bytes `json:"expectedPublicKey"`
	FrontierHeight      uint64               `json:"frontierHeight"`
	GenesisHash         string               `json:"genesisHash"`
	ChainIdentifier     uint64               `json:"chainIdentifier"`
}

type RPCStateProof struct {
	Height       uint64               `json:"height"`
	MomentumHash string               `json:"momentumHash"`
	StateRoot    string               `json:"stateRoot"`
	Key          string               `json:"key"`
	Value        rpc.NullableB64Bytes `json:"value"`
	Proof        rpc.B64Bytes         `json:"proof"`
	Exists       bool                 `json:"exists"`
}

type RPCPillarProtocolVersion struct {
	Name             string `json:"name"`
	MaxVersion       uint16 `json:"maxVersion"`
	UpdatedEpoch     uint64 `json:"updatedEpoch"`
	PrevVersion      uint16 `json:"prevVersion"`
	PrevUpdatedEpoch uint64 `json:"prevUpdatedEpoch"`
}

type RPCPillarConsensusKeys struct {
	Name                   string               `json:"name"`
	ConsensusAlgId         uint8                `json:"consensusAlgId"`
	ConsensusPubKey        rpc.B64Bytes         `json:"consensusPubKey"`
	Mlkem768PubKey         rpc.NullableB64Bytes `json:"mlkem768PubKey"`
	TransportMldsa44PubKey rpc.NullableB64Bytes `json:"transportMldsa44PubKey"`
}

type RPCAccountBlockInfo struct {
	Version            uint64               `json:"version"`
	Hash               string               `json:"hash"`
	Height             uint64               `json:"height"`
	Address            string               `json:"address"`
	ToAddress          string               `json:"toAddress"`
	BlockType          uint64               `json:"blockType"`
	PublicKey          rpc.NullableB64Bytes `json:"publicKey"`
	Signature          rpc.NullableB64Bytes `json:"signature"`
	EquiXSolution      rpc.NullableB64Bytes `json:"equiXSolution"`
	ProofWitness       rpc.NullableB64Bytes `json:"proofWitness"`
	ConfirmationDetail *struct {
		MomentumHeight uint64 `json:"momentumHeight"`
		MomentumHash   string `json:"momentumHash"`
	} `json:"confirmationDetail"`
}

type RPCClient struct {
	Name     string
	HTTPURL  string
	WSAddr   string
	client   *http.Client
	reqID    atomic.Uint64
	submitMu sync.Mutex
}

func NewRPCClient(name string, httpPort, wsPort uint16) *RPCClient {
	return &RPCClient{
		Name:    name,
		HTTPURL: fmt.Sprintf("http://127.0.0.1:%d", httpPort),
		WSAddr:  fmt.Sprintf("127.0.0.1:%d", wsPort),
		client:  &http.Client{Timeout: 30 * time.Second},
	}
}

func (r *RPCClient) CallRaw(method string, params any) (json.RawMessage, error) {
	if params == nil {
		params = []any{}
	}
	id := r.reqID.Add(1)
	body, err := json.Marshal(map[string]any{
		"jsonrpc": "2.0",
		"id":      id,
		"method":  method,
		"params":  params,
	})
	if err != nil {
		return nil, err
	}
	resp, err := r.client.Post(r.HTTPURL, "application/json", bytes.NewReader(body))
	if err != nil {
		return nil, fmt.Errorf("%s %s HTTP post: %w", r.Name, method, err)
	}
	defer resp.Body.Close()
	raw, err := io.ReadAll(resp.Body)
	if err != nil {
		return nil, fmt.Errorf("%s %s read body: %w", r.Name, method, err)
	}
	var env struct {
		Result json.RawMessage `json:"result"`
		Error  *RPCErrorObj    `json:"error"`
	}
	if err := json.Unmarshal(raw, &env); err != nil {
		return nil, fmt.Errorf("%s %s decode envelope (status=%d body=%q): %w", r.Name, method, resp.StatusCode, string(raw), err)
	}
	if env.Error != nil {
		return nil, env.Error
	}
	return env.Result, nil
}

func (r *RPCClient) PostRawBytes(payload []byte) (int, []byte, error) {
	resp, err := r.client.Post(r.HTTPURL, "application/json", bytes.NewReader(payload))
	if err != nil {
		return 0, nil, err
	}
	defer resp.Body.Close()
	b, err := io.ReadAll(resp.Body)
	return resp.StatusCode, b, err
}

func (r *RPCClient) Call(method string, params any, dst any) error {
	raw, err := r.CallRaw(method, params)
	if err != nil {
		return err
	}
	if dst == nil || len(raw) == 0 || string(raw) == "null" {
		return nil
	}
	return json.Unmarshal(raw, dst)
}

func (r *RPCClient) FrontierMomentum() (RPCMomentum, error) {
	var m RPCMomentum
	err := r.Call("ledger.getFrontierMomentum", []any{}, &m)
	return m, err
}

func (r *RPCClient) MomentumByHeight(h uint64) (RPCMomentum, error) {
	var resp struct {
		List []RPCMomentum `json:"list"`
	}
	if err := r.Call("ledger.getMomentumsByHeight", []any{h, 1}, &resp); err != nil {
		return RPCMomentum{}, err
	}
	if len(resp.List) == 0 {
		return RPCMomentum{}, fmt.Errorf("momentum height %d not found", h)
	}
	return resp.List[0], nil
}

func (r *RPCClient) NetworkInfo() (RPCNetworkInfo, error) {
	var ni RPCNetworkInfo
	err := r.Call("stats.networkInfo", []any{}, &ni)
	return ni, err
}

func (r *RPCClient) SecurityInfo() (RPCAuthSecurityInfo, error) {
	var si RPCAuthSecurityInfo
	err := r.Call("embedded.auth.getSecurityInfo", []any{}, &si)
	return si, err
}

func (r *RPCClient) AuthInfo(addr types.Address) (RPCAuthInfo, error) {
	var ai RPCAuthInfo
	err := r.Call("embedded.auth.getAuthInfo", []any{addr.String()}, &ai)
	return ai, err
}

func (r *RPCClient) ExposureStatus(addr types.Address) (RPCExposureStatus, error) {
	var es RPCExposureStatus
	err := r.Call("embedded.auth.getExposureStatus", []any{addr.String()}, &es)
	return es, err
}

func (r *RPCClient) StateProof(logicalKey []byte, optHeight *uint64) (RPCStateProof, error) {
	params := []any{"0x" + hex.EncodeToString(logicalKey)}
	if optHeight != nil {
		params = append(params, *optHeight)
	}
	var sp RPCStateProof
	err := r.Call("ledger.getStateProof", params, &sp)
	return sp, err
}

func (r *RPCClient) PillarProtocolVersion(name string) (*RPCPillarProtocolVersion, error) {
	raw, err := r.CallRaw("embedded.pillar.getProtocolVersion", []any{name})
	if err != nil {
		return nil, err
	}
	if string(raw) == "null" {
		return nil, nil
	}
	var pv RPCPillarProtocolVersion
	if err := json.Unmarshal(raw, &pv); err != nil {
		return nil, err
	}
	return &pv, nil
}

func (r *RPCClient) PillarConsensusKeys(name string) (*RPCPillarConsensusKeys, error) {
	raw, err := r.CallRaw("embedded.pillar.getConsensusKeys", []any{name})
	if err != nil {
		return nil, err
	}
	if string(raw) == "null" {
		return nil, nil
	}
	var ck RPCPillarConsensusKeys
	if err := json.Unmarshal(raw, &ck); err != nil {
		return nil, err
	}
	return &ck, nil
}

func (r *RPCClient) AccountBlockByHash(h types.Hash) (*RPCAccountBlockInfo, error) {
	raw, err := r.CallRaw("ledger.getAccountBlockByHash", []any{h.String()})
	if err != nil {
		return nil, err
	}
	if string(raw) == "null" {
		return nil, nil
	}
	var blk RPCAccountBlockInfo
	if err := json.Unmarshal(raw, &blk); err != nil {
		return nil, err
	}
	return &blk, nil
}

func (r *RPCClient) UnreceivedBlocks(addr types.Address) ([]RPCAccountBlockInfo, error) {
	var resp struct {
		List []RPCAccountBlockInfo `json:"list"`
	}
	if err := r.Call("ledger.getUnreceivedBlocksByAddress", []any{addr.String(), 0, 50}, &resp); err != nil {
		return nil, err
	}
	return resp.List, nil
}

func (r *RPCClient) FrontierAccountBlock(addr types.Address) (nextHeight uint64, prevHash types.Hash, err error) {
	raw, err := r.CallRaw("ledger.getFrontierAccountBlock", []any{addr.String()})
	if err != nil {
		return 0, types.ZeroHash, err
	}
	if len(raw) == 0 || string(raw) == "null" {
		return 1, types.ZeroHash, nil
	}
	var blk struct {
		Hash   string `json:"hash"`
		Height uint64 `json:"height"`
	}
	if err := json.Unmarshal(raw, &blk); err != nil {
		return 0, types.ZeroHash, err
	}
	ph, err := types.ParseHash(blk.Hash)
	if err != nil {
		return 0, types.ZeroHash, err
	}
	return blk.Height + 1, ph, nil
}

// TxBuildOpts controls v1/v2 AccountBlock construction, signing, PoW, and cached-key omission.
type TxBuildOpts struct {
	BlockType             uint64
	ToAddress             types.Address
	FromBlockHash         types.Hash
	TokenStandard         types.ZenonTokenStandard
	Amount                common.Uint256
	Data                  []byte
	ProofWitness          []byte
	ForceV2               bool
	ForceIncludePubKey    bool
	PostSunsetHybridStrip bool
}

// BuildSignedBlock builds a fully-populated, plasma-sized (fused or PoW / Two-Stage Equi-X),
// signed nom.AccountBlock ready for ledger.publishRawTransaction or adversarial mutation.
func (r *RPCClient) BuildSignedBlock(ctx context.Context, signer wallet.BlockSigner, opts TxBuildOpts) (*nom.AccountBlock, error) {
	sec, err := r.SecurityInfo()
	if err != nil {
		return nil, fmt.Errorf("getSecurityInfo: %w", err)
	}
	fm, err := r.FrontierMomentum()
	if err != nil {
		return nil, fmt.Errorf("getFrontierMomentum: %w", err)
	}
	momHash, err := types.ParseHash(fm.Hash)
	if err != nil {
		return nil, err
	}
	nextH, prevHash, err := r.FrontierAccountBlock(signer.SignerAddress())
	if err != nil {
		return nil, fmt.Errorf("getFrontierAccountBlock: %w", err)
	}

	ver := uint64(1)
	if opts.ForceV2 || sec.PQAccountsSporkActive || signer.AlgID() != crypto.AlgEd25519 || len(opts.ProofWitness) > 0 {
		ver = 2
	}

	var authInfo RPCAuthInfo
	if ver >= 2 {
		authInfo, err = r.AuthInfo(signer.SignerAddress())
		if err != nil {
			return nil, fmt.Errorf("getAuthInfo: %w", err)
		}
	}

	blkType := opts.BlockType
	if blkType == 0 {
		blkType = nom.BlockTypeUserSend
	}
	ts := opts.TokenStandard
	if blkType == nom.BlockTypeUserSend && ts == types.ZeroTokenStandard {
		ts = types.ZnnTokenStandard
	}

	blk := &nom.AccountBlock{
		Version:              ver,
		ChainIdentifier:      fm.ChainIdentifier,
		BlockType:            blkType,
		PreviousHash:         prevHash,
		Height:               nextH,
		MomentumAcknowledged: types.HashHeight{Hash: momHash, Height: fm.Height},
		Address:              signer.SignerAddress(),
		ToAddress:            opts.ToAddress,
		FromBlockHash:        opts.FromBlockHash,
		Amount:               opts.Amount,
		TokenStandard:        ts,
		Data:                 opts.Data,
		ProofWitness:         opts.ProofWitness,
	}

	omitV2Pub := ver >= 2 && authInfo.PublicKeyCached && !opts.ForceIncludePubKey
	if ver >= 2 {
		if !omitV2Pub {
			blk.PublicKey = signer.PublicKeyWire()
		}
		if wantSigLen, ok := crypto.ExpectedWireSigSize(signer.AlgID()); ok {
			dummySig := make([]byte, wantSigLen)
			dummySig[0] = signer.AlgID()
			blk.Signature = dummySig
		}
	} else {
		blk.PublicKey = signer.PublicKeyV1()
	}

	var powResp struct {
		AvailablePlasma     uint64 `json:"availablePlasma"`
		BasePlasma          uint64 `json:"basePlasma"`
		RequiredDifficulty  uint64 `json:"requiredDifficulty"`
		RequiredFusedPlasma uint64 `json:"requiredFusedPlasma"`
	}
	if err := r.Call("embedded.plasma.getRequiredPoWForAccountBlock", []any{map[string]any{
		"version":      blk.Version,
		"address":      blk.Address.String(),
		"blockType":    blk.BlockType,
		"toAddress":    blk.ToAddress.String(),
		"data":         rpc.B64Bytes(blk.Data),
		"publicKey":    rpc.NullableB64Bytes(blk.PublicKey),
		"signature":    rpc.NullableB64Bytes(blk.Signature),
		"proofWitness": rpc.NullableB64Bytes(blk.ProofWitness),
	}}, &powResp); err != nil {
		return nil, fmt.Errorf("getRequiredPoWForAccountBlock: %w", err)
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
	basePlasma, bErr := pow.GetBasePlasmaForAccountBlock(blk, sporkMask)
	if bErr != nil || basePlasma == 0 {
		basePlasma = powResp.BasePlasma
	}

	pF, pW := pow.ActivePrices(fm.Version, fm.NextFusionPrice, fm.NextWorkPrice)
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
		// On AccountBlock v2, adding the 16-byte EquiXSolution increases WitnessPlasma by 16*17 = 272!
		// Set Difficulty=1 before calling GetBasePlasmaForAccountBlock so ValidateAccountBlockWitnessCaps
		// permits the 16-byte EquiXSolution slice.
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
		// Scale required PoW plasma by Dynamic Plasma work price (ceil(remBase * pW / 1000)).
		scaledNeed := (remBase*pW + pow.MinResourcePrice - 1) / pow.MinResourcePrice
		diff := scaledNeed * pow.PoWDifficultyPerPlasma
		if powResp.RequiredDifficulty > diff {
			diff = powResp.RequiredDifficulty
		}
		blk.Difficulty = diff
		if ver >= 2 {
			nonce, sol, mErr := pow.MineEquiXPoW(ctx, blk.ChainIdentifier, blk.Address, blk.PreviousHash, blk.Difficulty)
			if mErr != nil {
				return nil, fmt.Errorf("MineEquiXPoW(diff=%d): %w", blk.Difficulty, mErr)
			}
			blk.Nonce = nonce
			blk.EquiXSolution = sol
		} else {
			nonce, mErr := pow.MinePoWNonce(ctx, blk.Address, blk.PreviousHash, blk.Difficulty)
			if mErr != nil {
				return nil, fmt.Errorf("MinePoWNonce(diff=%d): %w", blk.Difficulty, mErr)
			}
			blk.Nonce = nonce
		}
		blk.TotalPlasma = blk.FusedPlasma + pow.PoWPlasma(blk.Difficulty, true)
	}

	blk.Hash = blk.ComputeHash()
	if ver >= 2 {
		if opts.PostSunsetHybridStrip {
			pqKP, ok := signer.(*wallet.PQKeyPair)
			if !ok {
				return nil, errors.New("PostSunsetHybridStrip requires *wallet.PQKeyPair")
			}
			sigW, sErr := pqKP.Key.SignHybridMLDSAHalfBound(crypto.DomainAccountBlockV2, blk.Hash[:])
			if sErr != nil {
				return nil, sErr
			}
			blk.Signature = sigW
		} else {
			_, sigW, sErr := wallet.SignAccountBlockHashV2(signer, blk.Hash)
			if sErr != nil {
				return nil, sErr
			}
			blk.Signature = sigW
		}
	} else {
		sigV1, sErr := signer.SignV1(blk.Hash[:])
		if sErr != nil {
			return nil, sErr
		}
		blk.Signature = sigV1
	}
	return blk, nil
}

func AccountBlockToRPCMap(blk *nom.AccountBlock) map[string]any {
	m := map[string]any{
		"version":         blk.Version,
		"chainIdentifier": blk.ChainIdentifier,
		"blockType":       blk.BlockType,
		"hash":            blk.Hash.String(),
		"previousHash":    blk.PreviousHash.String(),
		"height":          blk.Height,
		"momentumAcknowledged": map[string]any{
			"hash":   blk.MomentumAcknowledged.Hash.String(),
			"height": blk.MomentumAcknowledged.Height,
		},
		"address":          blk.Address.String(),
		"toAddress":        blk.ToAddress.String(),
		"amount":           blk.Amount.String(),
		"tokenStandard":    blk.TokenStandard.String(),
		"fromBlockHash":    blk.FromBlockHash.String(),
		"descendantBlocks": []any{},
		"data":             rpc.B64Bytes(blk.Data),
		"fusedPlasma":      blk.FusedPlasma,
		"difficulty":       blk.Difficulty,
		"nonce":            blk.Nonce.String(),
		"basePlasma":       blk.BasePlasma,
		"usedPlasma":       blk.TotalPlasma,
		"changesHash":      blk.ChangesHash.String(),
		"publicKey":        rpc.NullableB64Bytes(blk.PublicKey),
		"signature":        rpc.NullableB64Bytes(blk.Signature),
	}
	if len(blk.ProofWitness) > 0 {
		m["proofWitness"] = rpc.NullableB64Bytes(blk.ProofWitness)
	}
	if len(blk.EquiXSolution) > 0 {
		m["equiXSolution"] = rpc.NullableB64Bytes(blk.EquiXSolution)
	}
	return m
}

func (r *RPCClient) PublishBlock(blk *nom.AccountBlock) error {
	r.submitMu.Lock()
	defer r.submitMu.Unlock()
	_, err := r.CallRaw("ledger.publishRawTransaction", []any{AccountBlockToRPCMap(blk)})
	return err
}

func (r *RPCClient) SendAndConfirm(ctx context.Context, signer wallet.BlockSigner, opts TxBuildOpts, timeout time.Duration) (*nom.AccountBlock, error) {
	blk, err := r.BuildSignedBlock(ctx, signer, opts)
	if err != nil {
		return nil, err
	}
	if err := r.PublishBlock(blk); err != nil {
		return nil, fmt.Errorf("publishRawTransaction(%s h=%d): %w", signer.SignerAddress(), blk.Height, err)
	}
	if err := r.WaitConfirmed(blk.Hash, timeout); err != nil {
		return blk, err
	}
	return blk, nil
}

func (r *RPCClient) WaitConfirmed(h types.Hash, timeout time.Duration) error {
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		info, err := r.AccountBlockByHash(h)
		if err == nil && info != nil && info.ConfirmationDetail != nil && info.ConfirmationDetail.MomentumHeight > 0 {
			return nil
		}
		time.Sleep(250 * time.Millisecond)
	}
	return fmt.Errorf("timed out waiting %s for block %s confirmation on %s", timeout, h, r.Name)
}

func (r *RPCClient) ReceiveAllAndConfirm(ctx context.Context, signer wallet.BlockSigner, timeout time.Duration) (int, error) {
	unrecv, err := r.UnreceivedBlocks(signer.SignerAddress())
	if err != nil {
		return 0, err
	}
	count := 0
	for _, ub := range unrecv {
		fh, err := types.ParseHash(ub.Hash)
		if err != nil {
			return count, err
		}
		if _, err := r.SendAndConfirm(ctx, signer, TxBuildOpts{
			BlockType:     nom.BlockTypeUserReceive,
			FromBlockHash: fh,
		}, timeout); err != nil {
			return count, err
		}
		count++
	}
	return count, nil
}

// RawWSCall opens a minimal RFC 6455 WebSocket connection, executes one JSON-RPC call,
// and returns the raw JSON response frame (used in Phase 8 WS parity & fuzzing).
func (r *RPCClient) RawWSCall(method string, params any) (json.RawMessage, error) {
	if params == nil {
		params = []any{}
	}
	conn, err := net.DialTimeout("tcp", r.WSAddr, 5*time.Second)
	if err != nil {
		return nil, err
	}
	defer conn.Close()
	_ = conn.SetDeadline(time.Now().Add(10 * time.Second))

	var keyBytes [16]byte
	_, _ = rand.Read(keyBytes[:])
	wsKey := base64.StdEncoding.EncodeToString(keyBytes[:])
	req := fmt.Sprintf("GET / HTTP/1.1\r\nHost: %s\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: %s\r\nSec-WebSocket-Version: 13\r\n\r\n",
		r.WSAddr, wsKey)
	if _, err := conn.Write([]byte(req)); err != nil {
		return nil, err
	}
	br := bufio.NewReader(conn)
	statusLine, err := br.ReadString('\n')
	if err != nil || !strings.Contains(statusLine, "101") {
		return nil, fmt.Errorf("ws upgrade failed: %q err=%v", strings.TrimSpace(statusLine), err)
	}
	for {
		line, err := br.ReadString('\n')
		if err != nil {
			return nil, err
		}
		if line == "\r\n" {
			break
		}
	}

	payload, _ := json.Marshal(map[string]any{
		"jsonrpc": "2.0",
		"id":      r.reqID.Add(1),
		"method":  method,
		"params":  params,
	})
	if err := writeWSClientTextFrame(conn, payload); err != nil {
		return nil, err
	}
	respBytes, err := readWSServerFrame(br)
	if err != nil {
		return nil, err
	}
	var env struct {
		Result json.RawMessage `json:"result"`
		Error  *RPCErrorObj    `json:"error"`
	}
	if err := json.Unmarshal(respBytes, &env); err != nil {
		return nil, err
	}
	if env.Error != nil {
		return nil, env.Error
	}
	return env.Result, nil
}

func writeWSClientTextFrame(w io.Writer, payload []byte) error {
	var mask [4]byte
	_, _ = rand.Read(mask[:])
	hdr := make([]byte, 0, 14)
	hdr = append(hdr, 0x81) // FIN + text
	n := len(payload)
	switch {
	case n < 126:
		hdr = append(hdr, byte(0x80|n))
	case n < 65536:
		hdr = append(hdr, 0x80|126, byte(n>>8), byte(n))
	default:
		var b8 [8]byte
		binary.BigEndian.PutUint64(b8[:], uint64(n))
		hdr = append(hdr, 0x80|127)
		hdr = append(hdr, b8[:]...)
	}
	hdr = append(hdr, mask[:]...)
	masked := make([]byte, n)
	for i := range payload {
		masked[i] = payload[i] ^ mask[i&3]
	}
	if _, err := w.Write(hdr); err != nil {
		return err
	}
	_, err := w.Write(masked)
	return err
}

func readWSServerFrame(r *bufio.Reader) ([]byte, error) {
	var b2 [2]byte
	if _, err := io.ReadFull(r, b2[:]); err != nil {
		return nil, err
	}
	length := uint64(b2[1] & 0x7f)
	if length == 126 {
		var ext [2]byte
		if _, err := io.ReadFull(r, ext[:]); err != nil {
			return nil, err
		}
		length = uint64(binary.BigEndian.Uint16(ext[:]))
	} else if length == 127 {
		var ext [8]byte
		if _, err := io.ReadFull(r, ext[:]); err != nil {
			return nil, err
		}
		length = binary.BigEndian.Uint64(ext[:])
	}
	if length > 16<<20 {
		return nil, fmt.Errorf("ws frame too large: %d", length)
	}
	data := make([]byte, length)
	if _, err := io.ReadFull(r, data); err != nil {
		return nil, err
	}
	return data, nil
}
