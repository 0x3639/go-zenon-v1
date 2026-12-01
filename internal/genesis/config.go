package genesis

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"slices"

	"github.com/0x3639/go-zenon-v1/internal/codec/jsonx"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const maxGenesisJSONDepth = 64

// Genesis JSON parsing sentinel errors.
var (
	ErrInvalidGenesisJSON = errors.New("genesis: invalid genesis JSON")
	ErrInvalidAmount      = errors.New("genesis: invalid uint256 amount")
)

// GenesisConfig represents the complete canonical Zenon genesis configuration
// (spec/04 §3.3, spec/06, spec/07).
type GenesisConfig struct {
	ChainIdentifier     uint64                `json:"ChainIdentifier"`
	ExtraData           string                `json:"ExtraData"`
	GenesisTimestampSec int64                 `json:"GenesisTimestampSec"`
	SporkAddress        *types.Address        `json:"SporkAddress,omitempty"`
	PillarConfig        *PillarGenesisConfig  `json:"PillarConfig,omitempty"`
	TokenConfig         *TokenGenesisConfig   `json:"TokenConfig,omitempty"`
	PlasmaConfig        *PlasmaGenesisConfig  `json:"PlasmaConfig,omitempty"`
	SwapConfig          *SwapGenesisConfig    `json:"SwapConfig,omitempty"`
	SporkConfig         *SporkGenesisConfig   `json:"SporkConfig,omitempty"`
	GenesisBlocks       []*GenesisBlockConfig `json:"GenesisBlocks"`
}

// PillarGenesisConfig holds genesis Pillar, Delegation, and LegacyPillar records.
type PillarGenesisConfig struct {
	Pillars       []*PillarGenesisInfo       `json:"Pillars"`
	Delegations   []*DelegationGenesisInfo   `json:"Delegations"`
	LegacyPillars []*LegacyPillarGenesisInfo `json:"LegacyPillars"`
}

// PillarGenesisInfo matches PillarContract's pillarInfo ABI variable (spec/06 §3.1).
type PillarGenesisInfo struct {
	Name                         string         `json:"Name"`
	BlockProducingAddress        types.Address  `json:"BlockProducingAddress"`
	RewardWithdrawAddress        types.Address  `json:"RewardWithdrawAddress"`
	StakeAddress                 types.Address  `json:"StakeAddress"`
	Amount                       common.Uint256 `json:"Amount"`
	RegistrationTime             int64          `json:"RegistrationTime"`
	RevokeTime                   int64          `json:"RevokeTime"`
	GiveBlockRewardPercentage    uint8          `json:"GiveBlockRewardPercentage"`
	GiveDelegateRewardPercentage uint8          `json:"GiveDelegateRewardPercentage"`
	PillarType                   uint8          `json:"PillarType"`
}

// DelegationGenesisInfo matches PillarContract's delegationInfo ABI variable (spec/06 §3.1).
type DelegationGenesisInfo struct {
	Name   string        `json:"Name"`
	Backer types.Address `json:"Backer"`
}

// LegacyPillarGenesisInfo matches PillarContract's LegacyPillarEntry ABI variable (spec/06 §3.1).
type LegacyPillarGenesisInfo struct {
	KeyIdHash   types.Hash `json:"KeyIdHash"`
	PillarCount uint8      `json:"PillarCount"`
}

// TokenGenesisConfig holds genesis TokenContract records.
type TokenGenesisConfig struct {
	Tokens []*TokenGenesisInfo `json:"Tokens"`
}

// TokenGenesisInfo matches TokenContract's tokenInfo ABI variable (spec/06 §4).
type TokenGenesisInfo struct {
	Owner         types.Address            `json:"Owner"`
	TokenName     string                   `json:"TokenName"`
	TokenSymbol   string                   `json:"TokenSymbol"`
	TokenDomain   string                   `json:"TokenDomain"`
	TotalSupply   common.Uint256           `json:"TotalSupply"`
	MaxSupply     common.Uint256           `json:"MaxSupply"`
	Decimals      uint8                    `json:"Decimals"`
	IsMintable    bool                     `json:"IsMintable"`
	IsBurnable    bool                     `json:"IsBurnable"`
	IsUtility     bool                     `json:"IsUtility"`
	TokenStandard types.ZenonTokenStandard `json:"TokenStandard"`
}

// PlasmaGenesisConfig holds genesis PlasmaContract fusion entries.
type PlasmaGenesisConfig struct {
	Fusions []*FusionGenesisInfo `json:"Fusions"`
}

// FusionGenesisInfo matches PlasmaContract's fusionInfo ABI variable (spec/06 §2.1).
type FusionGenesisInfo struct {
	Owner            types.Address  `json:"Owner"`
	Id               types.Hash     `json:"Id"`
	Amount           common.Uint256 `json:"Amount"`
	ExpirationHeight uint64         `json:"ExpirationHeight"`
	Beneficiary      types.Address  `json:"Beneficiary"`
}

// SwapGenesisConfig holds genesis SwapContract entries keyed by 32-byte KeyIdHash.
type SwapGenesisConfig struct {
	Entries []*SwapGenesisEntry `json:"Entries"`
}

// SwapGenesisEntry matches SwapContract's swapEntry ABI variable (spec/07 §2).
type SwapGenesisEntry struct {
	KeyIdHash types.Hash     `json:"KeyIdHash"`
	Znn       common.Uint256 `json:"Znn"`
	Qsr       common.Uint256 `json:"Qsr"`
}

// SporkGenesisConfig holds optional genesis SporkContract entries.
// When SporkConfig is nil, no SporkContract genesis block is created (spec/04 §3.3).
type SporkGenesisConfig struct {
	Sporks []*SporkGenesisInfo `json:"Sporks"`
}

// SporkGenesisInfo matches SporkContract's sporkInfo ABI variable (spec/06 §7).
type SporkGenesisInfo struct {
	Id                types.Hash `json:"Id"`
	Name              string     `json:"Name"`
	Description       string     `json:"Description"`
	Activated         bool       `json:"Activated"`
	EnforcementHeight uint64     `json:"EnforcementHeight"`
}

// GenesisBlockConfig defines an account's initial genesis token balances.
type GenesisBlockConfig struct {
	Address     types.Address                               `json:"Address"`
	BalanceList map[types.ZenonTokenStandard]common.Uint256 `json:"BalanceList"`
}

// jsonAmount parses a Uint256 from either a JSON decimal string or an unsigned JSON integer
// token, enforcing jsonx.CheckAmountDigits (<= 77 digits) before integer parsing.
type jsonAmount struct {
	val common.Uint256
}

func (a *jsonAmount) UnmarshalJSON(raw []byte) error {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		a.val = common.ZeroUint256()
		return nil
	}

	var s string
	if trimmed[0] == '"' {
		if err := json.Unmarshal(trimmed, &s); err != nil {
			return fmt.Errorf("%w: %v", ErrInvalidAmount, err)
		}
	} else {
		// Bare JSON integer token (must consist of ASCII digits only; rejects signs, decimals, exponents).
		s = string(trimmed)
	}

	if err := jsonx.CheckAmountDigits(s); err != nil {
		return fmt.Errorf("%w: %v", ErrInvalidAmount, err)
	}
	u, err := jsonx.ParseAmountUint256(s)
	if err != nil {
		return fmt.Errorf("%w: %v", ErrInvalidAmount, err)
	}
	a.val = u
	return nil
}

// UnmarshalJSON parses PillarGenesisInfo enforcing <= 77-digit decimal amount bounds.
func (p *PillarGenesisInfo) UnmarshalJSON(data []byte) error {
	var raw struct {
		Name                         string        `json:"Name"`
		BlockProducingAddress        types.Address `json:"BlockProducingAddress"`
		RewardWithdrawAddress        types.Address `json:"RewardWithdrawAddress"`
		StakeAddress                 types.Address `json:"StakeAddress"`
		Amount                       jsonAmount    `json:"Amount"`
		RegistrationTime             int64         `json:"RegistrationTime"`
		RevokeTime                   int64         `json:"RevokeTime"`
		GiveBlockRewardPercentage    uint8         `json:"GiveBlockRewardPercentage"`
		GiveDelegateRewardPercentage uint8         `json:"GiveDelegateRewardPercentage"`
		PillarType                   uint8         `json:"PillarType"`
	}
	if err := json.Unmarshal(data, &raw); err != nil {
		return err
	}
	*p = PillarGenesisInfo{
		Name:                         raw.Name,
		BlockProducingAddress:        raw.BlockProducingAddress,
		RewardWithdrawAddress:        raw.RewardWithdrawAddress,
		StakeAddress:                 raw.StakeAddress,
		Amount:                       raw.Amount.val,
		RegistrationTime:             raw.RegistrationTime,
		RevokeTime:                   raw.RevokeTime,
		GiveBlockRewardPercentage:    raw.GiveBlockRewardPercentage,
		GiveDelegateRewardPercentage: raw.GiveDelegateRewardPercentage,
		PillarType:                   raw.PillarType,
	}
	return nil
}

// UnmarshalJSON parses TokenGenesisInfo enforcing <= 77-digit decimal amount bounds.
func (t *TokenGenesisInfo) UnmarshalJSON(data []byte) error {
	var raw struct {
		Owner         types.Address            `json:"Owner"`
		TokenName     string                   `json:"TokenName"`
		TokenSymbol   string                   `json:"TokenSymbol"`
		TokenDomain   string                   `json:"TokenDomain"`
		TotalSupply   jsonAmount               `json:"TotalSupply"`
		MaxSupply     jsonAmount               `json:"MaxSupply"`
		Decimals      uint8                    `json:"Decimals"`
		IsMintable    bool                     `json:"IsMintable"`
		IsBurnable    bool                     `json:"IsBurnable"`
		IsUtility     bool                     `json:"IsUtility"`
		TokenStandard types.ZenonTokenStandard `json:"TokenStandard"`
	}
	if err := json.Unmarshal(data, &raw); err != nil {
		return err
	}
	*t = TokenGenesisInfo{
		Owner:         raw.Owner,
		TokenName:     raw.TokenName,
		TokenSymbol:   raw.TokenSymbol,
		TokenDomain:   raw.TokenDomain,
		TotalSupply:   raw.TotalSupply.val,
		MaxSupply:     raw.MaxSupply.val,
		Decimals:      raw.Decimals,
		IsMintable:    raw.IsMintable,
		IsBurnable:    raw.IsBurnable,
		IsUtility:     raw.IsUtility,
		TokenStandard: raw.TokenStandard,
	}
	return nil
}

// UnmarshalJSON parses FusionGenesisInfo enforcing <= 77-digit decimal amount bounds.
func (f *FusionGenesisInfo) UnmarshalJSON(data []byte) error {
	var raw struct {
		Owner            types.Address `json:"Owner"`
		Id               types.Hash    `json:"Id"`
		Amount           jsonAmount    `json:"Amount"`
		ExpirationHeight uint64        `json:"ExpirationHeight"`
		Beneficiary      types.Address `json:"Beneficiary"`
	}
	if err := json.Unmarshal(data, &raw); err != nil {
		return err
	}
	*f = FusionGenesisInfo{
		Owner:            raw.Owner,
		Id:               raw.Id,
		Amount:           raw.Amount.val,
		ExpirationHeight: raw.ExpirationHeight,
		Beneficiary:      raw.Beneficiary,
	}
	return nil
}

// UnmarshalJSON parses SwapGenesisEntry enforcing <= 77-digit decimal amount bounds.
func (s *SwapGenesisEntry) UnmarshalJSON(data []byte) error {
	var raw struct {
		KeyIdHash types.Hash `json:"KeyIdHash"`
		Znn       jsonAmount `json:"Znn"`
		Qsr       jsonAmount `json:"Qsr"`
	}
	if err := json.Unmarshal(data, &raw); err != nil {
		return err
	}
	*s = SwapGenesisEntry{
		KeyIdHash: raw.KeyIdHash,
		Znn:       raw.Znn.val,
		Qsr:       raw.Qsr.val,
	}
	return nil
}

// UnmarshalJSON parses SwapGenesisConfig supporting both Entries array format
// ([{"KeyIdHash","Znn","Qsr"}]) and hex-keyed Entries object format ({"<hex64>":{"Znn","Qsr"}}).
func (s *SwapGenesisConfig) UnmarshalJSON(data []byte) error {
	var raw struct {
		Entries json.RawMessage `json:"Entries"`
	}
	if err := json.Unmarshal(data, &raw); err != nil {
		return err
	}
	trimmed := bytes.TrimSpace(raw.Entries)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		s.Entries = nil
		return nil
	}
	switch trimmed[0] {
	case '[':
		var list []*SwapGenesisEntry
		if err := json.Unmarshal(trimmed, &list); err != nil {
			return err
		}
		s.Entries = list
		return nil
	case '{':
		var entries []*SwapGenesisEntry
		err := jsonx.IterObject(trimmed, maxGenesisJSONDepth, func(k string, rawVal []byte) error {
			h, err := types.ParseHash(k)
			if err != nil {
				return fmt.Errorf("%w: invalid swap keyIdHash %q: %v", ErrInvalidGenesisJSON, k, err)
			}
			var v struct {
				Znn jsonAmount `json:"Znn"`
				Qsr jsonAmount `json:"Qsr"`
			}
			if err := json.Unmarshal(rawVal, &v); err != nil {
				return err
			}
			entries = append(entries, &SwapGenesisEntry{
				KeyIdHash: h,
				Znn:       v.Znn.val,
				Qsr:       v.Qsr.val,
			})
			return nil
		})
		if err != nil {
			return err
		}
		slices.SortFunc(entries, func(a, b *SwapGenesisEntry) int {
			return a.KeyIdHash.Cmp(b.KeyIdHash)
		})
		s.Entries = entries
		return nil
	default:
		return fmt.Errorf("%w: SwapConfig.Entries must be array or object", ErrInvalidGenesisJSON)
	}
}

// UnmarshalJSON parses GenesisBlockConfig validating Bech32 ZTS keys and <= 77-digit amounts.
func (g *GenesisBlockConfig) UnmarshalJSON(data []byte) error {
	var raw struct {
		Address     types.Address   `json:"Address"`
		BalanceList json.RawMessage `json:"BalanceList"`
	}
	if err := json.Unmarshal(data, &raw); err != nil {
		return err
	}
	balances := make(map[types.ZenonTokenStandard]common.Uint256)
	trimmed := bytes.TrimSpace(raw.BalanceList)
	if len(trimmed) > 0 && !bytes.Equal(trimmed, []byte("null")) {
		if trimmed[0] != '{' {
			return fmt.Errorf("%w: BalanceList must be a JSON object", ErrInvalidGenesisJSON)
		}
		err := jsonx.IterObject(trimmed, maxGenesisJSONDepth, func(ztsStr string, rawAmt []byte) error {
			zts, err := types.ParseZTS(ztsStr)
			if err != nil {
				return fmt.Errorf("%w: invalid balanceList token standard %q: %v", ErrInvalidGenesisJSON, ztsStr, err)
			}
			var amt jsonAmount
			if err := amt.UnmarshalJSON(rawAmt); err != nil {
				return err
			}
			balances[zts] = amt.val
			return nil
		})
		if err != nil {
			return err
		}
	}
	g.Address = raw.Address
	g.BalanceList = balances
	return nil
}

// UnmarshalJSON parses GenesisConfig accepting GenesisBlocks as either a direct JSON array
// or a wrapped {"Blocks": [...]} object.
func (c *GenesisConfig) UnmarshalJSON(data []byte) error {
	var raw struct {
		ChainIdentifier     uint64               `json:"ChainIdentifier"`
		ExtraData           string               `json:"ExtraData"`
		GenesisTimestampSec int64                `json:"GenesisTimestampSec"`
		SporkAddress        *types.Address       `json:"SporkAddress,omitempty"`
		PillarConfig        *PillarGenesisConfig `json:"PillarConfig,omitempty"`
		TokenConfig         *TokenGenesisConfig  `json:"TokenConfig,omitempty"`
		PlasmaConfig        *PlasmaGenesisConfig `json:"PlasmaConfig,omitempty"`
		SwapConfig          *SwapGenesisConfig   `json:"SwapConfig,omitempty"`
		SporkConfig         *SporkGenesisConfig  `json:"SporkConfig,omitempty"`
		GenesisBlocks       json.RawMessage      `json:"GenesisBlocks"`
	}
	if err := json.Unmarshal(data, &raw); err != nil {
		return err
	}

	var blocks []*GenesisBlockConfig
	trimmed := bytes.TrimSpace(raw.GenesisBlocks)
	if len(trimmed) > 0 && !bytes.Equal(trimmed, []byte("null")) {
		switch trimmed[0] {
		case '[':
			if err := json.Unmarshal(trimmed, &blocks); err != nil {
				return err
			}
		case '{':
			var wrapper struct {
				Blocks []*GenesisBlockConfig `json:"Blocks"`
			}
			if err := json.Unmarshal(trimmed, &wrapper); err != nil {
				return err
			}
			blocks = wrapper.Blocks
		default:
			return fmt.Errorf("%w: GenesisBlocks must be array or object", ErrInvalidGenesisJSON)
		}
	}

	*c = GenesisConfig{
		ChainIdentifier:     raw.ChainIdentifier,
		ExtraData:           raw.ExtraData,
		GenesisTimestampSec: raw.GenesisTimestampSec,
		SporkAddress:        raw.SporkAddress,
		PillarConfig:        raw.PillarConfig,
		TokenConfig:         raw.TokenConfig,
		PlasmaConfig:        raw.PlasmaConfig,
		SwapConfig:          raw.SwapConfig,
		SporkConfig:         raw.SporkConfig,
		GenesisBlocks:       blocks,
	}
	return nil
}

// ParseGenesisJSON validates nesting depth and parses canonical genesis JSON into GenesisConfig.
func ParseGenesisJSON(data []byte) (*GenesisConfig, error) {
	if err := jsonx.CheckDepth(data, maxGenesisJSONDepth); err != nil {
		return nil, fmt.Errorf("%w: %v", ErrInvalidGenesisJSON, err)
	}
	trimmed := bytes.TrimSpace(data)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		return nil, fmt.Errorf("%w: expected top-level JSON object", ErrInvalidGenesisJSON)
	}
	dec := json.NewDecoder(bytes.NewReader(trimmed))
	var cfg GenesisConfig
	if err := dec.Decode(&cfg); err != nil {
		return nil, fmt.Errorf("%w: %v", ErrInvalidGenesisJSON, err)
	}
	var trailing any
	if err := dec.Decode(&trailing); err != io.EOF {
		return nil, fmt.Errorf("%w: unexpected trailing data", ErrInvalidGenesisJSON)
	}
	return &cfg, nil
}

// LoadGenesisFile reads path from disk and parses it with ParseGenesisJSON.
func LoadGenesisFile(path string) (*GenesisConfig, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return ParseGenesisJSON(data)
}

// EffectiveSporkAddress returns cfg.SporkAddress when explicitly configured,
// otherwise types.DefaultSporkAddress (Alphanet genesis spork authority).
func EffectiveSporkAddress(cfg *GenesisConfig) types.Address {
	if cfg != nil && cfg.SporkAddress != nil {
		return *cfg.SporkAddress
	}
	return types.DefaultSporkAddress
}
