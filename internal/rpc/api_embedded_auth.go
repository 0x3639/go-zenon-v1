package rpc

import (
	"context"
	"encoding/json"
	"errors"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

type rpcAuthInfo struct {
	Address                string           `json:"address"`
	HasRecord              bool             `json:"hasRecord"`
	ActiveAlgId            uint8            `json:"activeAlgId"`
	ActivePublicKey        NullableB64Bytes `json:"activePublicKey"`
	ActivePubKeyHash       string           `json:"activePubKeyHash"`
	PendingAlgId           uint8            `json:"pendingAlgId"`
	PendingPublicKey       NullableB64Bytes `json:"pendingPublicKey"`
	PendingEffectiveHeight uint64           `json:"pendingEffectiveHeight"`
	RotationNonce          uint64           `json:"rotationNonce"`
	CachedPublicKey        NullableB64Bytes `json:"cachedPublicKey"`
	PublicKeyCached        bool             `json:"publicKeyCached"`
	FrontierHeight         uint64           `json:"frontierHeight"`
	GenesisHash            string           `json:"genesisHash"`
	ChainIdentifier        uint64           `json:"chainIdentifier"`
}

type rpcExposureStatus struct {
	Address             string           `json:"address"`
	Status              string           `json:"status"`
	HasExposedPublicKey bool             `json:"hasExposedPublicKey"`
	ExpectedPublicKey   NullableB64Bytes `json:"expectedPublicKey"`
	FrontierHeight      uint64           `json:"frontierHeight"`
	GenesisHash         string           `json:"genesisHash"`
	ChainIdentifier     uint64           `json:"chainIdentifier"`
}

type rpcAuthSecurityInfo struct {
	ContractAddress               string `json:"contractAddress"`
	StateRootSporkActive          bool   `json:"stateRootSporkActive"`
	PQAccountsSporkActive         bool   `json:"pqAccountsSporkActive"`
	LegacyCryptoSunsetSporkActive bool   `json:"legacyCryptoSunsetSporkActive"`
	FrontierHeight                uint64 `json:"frontierHeight"`
	GenesisHash                   string `json:"genesisHash"`
	ChainIdentifier               uint64 `json:"chainIdentifier"`
}

func resolveChainContextMeta(b *Backend, ms *chain.MomentumStore) (frontierHeight uint64, genesisHash types.Hash, chainID uint64, err error) {
	chainID = b.params().ChainIdentifier()
	if frontier, fErr := ms.FrontierHeader(); fErr == nil && frontier != nil {
		frontierHeight = frontier.Height
		if frontier.ChainIdentifier != 0 {
			chainID = frontier.ChainIdentifier
		}
	}
	if m1, m1Err := ms.HeaderByHeight(1); m1Err == nil && m1 != nil {
		genesisHash = m1.Hash
	}
	return frontierHeight, genesisHash, chainID, nil
}

func registerEmbeddedAuthAPI(d *Dispatcher, b *Backend) {
	d.RegisterModule("embedded.auth")

	// 1. embedded.auth.getAuthInfo([address])
	d.RegisterMethod("embedded.auth.getAuthInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		frontierH, genHash, chainID, err := resolveChainContextMeta(b, ms)
		if err != nil {
			return nil, err
		}

		out := &rpcAuthInfo{
			Address:          addr.String(),
			ActivePubKeyHash: types.ZeroHash.String(),
			FrontierHeight:   frontierH,
			GenesisHash:      genHash.String(),
			ChainIdentifier:  chainID,
		}

		if cachedPK, ok, cErr := ms.GetAccountStore(addr).GetCachedPublicKey(); cErr != nil {
			return nil, cErr
		} else if ok && len(cachedPK) > 0 {
			out.CachedPublicKey = NullableB64Bytes(cachedPK)
			out.PublicKeyCached = true
		}
		if !out.PublicKeyCached && b != nil && b.AccountPool != nil {
			if frontAS, relAS := b.AccountPool.GetFrontierAccountStore(addr); frontAS != nil {
				_, ok, cErr := frontAS.GetCachedPublicKey()
				relAS()
				if cErr == nil && ok {
					out.PublicKeyCached = true
				}
			}
		}

		recKey := chain.AuthRecordStorageKey(addr)
		rawRec, exists, err := ms.GetAccountStore(types.AuthRegistryContract).GetStorage(recKey[:])
		if err != nil {
			return nil, err
		}
		if exists && len(rawRec) > 0 {
			rec, err := chain.DecodeAuthRecord(rawRec)
			if err != nil {
				return nil, err
			}
			// Evaluate active state as seen by the next inclusion height (frontierH + 1),
			// matching embedded.plasma.getRequiredPoWForAccountBlock so CLI PoP commands
			// submitted right after a rotation's ContractReceive bind the promoted active key.
			nextIncH := frontierH + 1
			if frontierH == 0 {
				nextIncH = 1
			}
			eff := rec.EffectiveAt(nextIncH)
			out.HasRecord = true
			out.PublicKeyCached = true
			out.ActiveAlgId = eff.ActiveAlgId
			out.ActivePublicKey = NullableB64Bytes(eff.ActivePublicKey)
			out.ActivePubKeyHash = eff.ActivePubKeyHash.String()
			out.PendingAlgId = eff.PendingAlgId
			out.PendingPublicKey = NullableB64Bytes(eff.PendingPublicKey)
			out.PendingEffectiveHeight = eff.PendingEffectiveHeight
			out.RotationNonce = eff.RotationNonce
		}

		return out, nil
	})

	// 2. embedded.auth.getExposureStatus([address])
	d.RegisterMethod("embedded.auth.getExposureStatus", func(_ context.Context, raw json.RawMessage) (any, error) {
		params, err := decodeParams(raw, 1, 1)
		if err != nil {
			return nil, err
		}
		addr, err := decodeAddressArg(params, 0)
		if err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		frontierH, genHash, chainID, err := resolveChainContextMeta(b, ms)
		if err != nil {
			return nil, err
		}

		out := &rpcExposureStatus{
			Address:         addr.String(),
			FrontierHeight:  frontierH,
			GenesisHash:     genHash.String(),
			ChainIdentifier: chainID,
		}
		if types.IsPQUserAddress(addr) {
			out.Status = "pq_native"
			return out, nil
		}
		if addr[0] != types.UserAddrByte {
			out.Status = "non_user"
			return out, nil
		}

		vctx, err := b.contractVmContext(ms, types.AuthRegistryContract)
		if err != nil {
			return nil, err
		}
		hasExp, pk, err := auth_registry.ResolveLegacyEd25519Exposure(ms, vctx, addr)
		if err != nil {
			if errors.Is(err, vmerr.ErrAuthUnknownExposure) {
				out.Status = "unknown"
				return out, nil
			}
			return nil, err
		}
		if hasExp == 1 {
			out.Status = "exposed"
			out.HasExposedPublicKey = true
			cp := make([]byte, len(pk))
			copy(cp, pk[:])
			out.ExpectedPublicKey = NullableB64Bytes(cp)
		} else {
			out.Status = "unexposed"
		}
		return out, nil
	})

	// 3. embedded.auth.getSecurityInfo([])
	d.RegisterMethod("embedded.auth.getSecurityInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		ms, rel, err := requireMomentumStore(b)
		if err != nil {
			return nil, err
		}
		defer rel()

		frontierH, genHash, chainID, err := resolveChainContextMeta(b, ms)
		if err != nil {
			return nil, err
		}

		return &rpcAuthSecurityInfo{
			ContractAddress:               types.AuthRegistryContract.String(),
			StateRootSporkActive:          ms.IsSporkActive(types.StateRootSpork),
			PQAccountsSporkActive:         ms.IsSporkActive(types.PQAccountsSpork),
			LegacyCryptoSunsetSporkActive: ms.IsSporkActive(types.LegacyCryptoSunsetSpork),
			FrontierHeight:                frontierH,
			GenesisHash:                   genHash.String(),
			ChainIdentifier:               chainID,
		}, nil
	})
}
