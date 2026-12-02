package rpc

import (
	"bytes"
	"encoding/base64"
	"encoding/json"
	"fmt"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/codec/jsonx"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/token"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// -----------------------------------------------------------------------------
// Zenon JSON-RPC 2.0 Value Encoders (spec/08 §3.1)
//   - Every Uint256 -> base-10 decimal JSON string (unmarshal rejects >77 digits)
//   - Every int*/uint* -> JSON number
//   - nonce -> 16-hex lowercase string
//   - data/publicKey/signature/hashLock/pointLock -> Base64
//   - publicKey/signature -> JSON null when empty on blocks/momentums
// -----------------------------------------------------------------------------

// AmountJSON encodes common.Uint256 as a base-10 JSON string and unmarshals
// with pre-parse jsonx.CheckAmountDigits (<= 77 digits).
type AmountJSON common.Uint256

func (a AmountJSON) MarshalJSON() ([]byte, error) {
	u := common.Uint256(a)
	return json.Marshal(u.String())
}

func (a *AmountJSON) UnmarshalJSON(data []byte) error {
	if isJSONNull(data) {
		*a = AmountJSON(common.ZeroUint256())
		return nil
	}
	var s string
	if err := json.Unmarshal(data, &s); err != nil {
		return fmt.Errorf("amount must be a base-10 string: %s", sanitizeJSONErr(err))
	}
	if err := jsonx.CheckAmountDigits(s); err != nil {
		return err
	}
	u, err := jsonx.ParseAmountUint256(s)
	if err != nil {
		return err
	}
	*a = AmountJSON(u)
	return nil
}

// NullableB64Bytes marshals empty/nil byte slices as JSON null and non-empty
// byte slices as standard Base64 (used for publicKey & signature on blocks).
type NullableB64Bytes []byte

func (b NullableB64Bytes) MarshalJSON() ([]byte, error) {
	if len(b) == 0 {
		return []byte("null"), nil
	}
	return json.Marshal(base64.StdEncoding.EncodeToString(b))
}

func (b *NullableB64Bytes) UnmarshalJSON(data []byte) error {
	trimmed := bytes.TrimSpace(data)
	if len(trimmed) == 0 || string(trimmed) == "null" || string(trimmed) == `""` {
		*b = nil
		return nil
	}
	var s string
	if err := json.Unmarshal(trimmed, &s); err != nil {
		return fmt.Errorf("invalid base64 value: %s", sanitizeJSONErr(err))
	}
	dec, err := base64.StdEncoding.DecodeString(s)
	if err != nil {
		return err
	}
	*b = dec
	return nil
}

// B64Bytes marshals byte slices as standard Base64 string ("" when empty,
// matching data / hashLock / pointLock on Zenon RPC responses).
type B64Bytes []byte

func (b B64Bytes) MarshalJSON() ([]byte, error) {
	return json.Marshal(base64.StdEncoding.EncodeToString(b))
}

func (b *B64Bytes) UnmarshalJSON(data []byte) error {
	trimmed := bytes.TrimSpace(data)
	if len(trimmed) == 0 || string(trimmed) == "null" || string(trimmed) == `""` {
		*b = nil
		return nil
	}
	var s string
	if err := json.Unmarshal(trimmed, &s); err != nil {
		return fmt.Errorf("invalid base64 value: %s", sanitizeJSONErr(err))
	}
	dec, err := base64.StdEncoding.DecodeString(s)
	if err != nil {
		return err
	}
	*b = dec
	return nil
}

// OptionalB64Bytes marshals a nil slice as JSON null and any non-nil slice
// (including empty []byte{}) as a standard Base64 string ("" when empty).
// Used for RPCAccountBlock.Data so normal blocks emit "" while genesis-receive
// placeholder pairedAccountBlocks emit null (P7-31).
type OptionalB64Bytes []byte

func (b OptionalB64Bytes) MarshalJSON() ([]byte, error) {
	if b == nil {
		return []byte("null"), nil
	}
	return json.Marshal(base64.StdEncoding.EncodeToString(b))
}

func (b *OptionalB64Bytes) UnmarshalJSON(data []byte) error {
	trimmed := bytes.TrimSpace(data)
	if len(trimmed) == 0 || string(trimmed) == "null" {
		*b = nil
		return nil
	}
	if string(trimmed) == `""` {
		*b = []byte{}
		return nil
	}
	var s string
	if err := json.Unmarshal(trimmed, &s); err != nil {
		return fmt.Errorf("invalid base64 value: %s", sanitizeJSONErr(err))
	}
	dec, err := base64.StdEncoding.DecodeString(s)
	if err != nil {
		return err
	}
	*b = dec
	return nil
}

// -----------------------------------------------------------------------------
// Ledger JSON Schemas (spec/08 §3.1–§3.2)
// -----------------------------------------------------------------------------

// RPCHashHeight is the JSON wire representation of types.HashHeight.
type RPCHashHeight struct {
	Hash   string `json:"hash"`
	Height uint64 `json:"height"`
}

func toRPCHashHeight(hh types.HashHeight) RPCHashHeight {
	return RPCHashHeight{
		Hash:   hh.Hash.String(),
		Height: hh.Height,
	}
}

// RPCAccountHeader is the JSON wire representation of types.AccountHeader.
type RPCAccountHeader struct {
	Address string `json:"address"`
	Hash    string `json:"hash"`
	Height  uint64 `json:"height"`
}

// RPCMomentum is the JSON wire representation of nom.Momentum with exact
// spec/08 §3.1 casing overrides ("timestamp" from TimestampUnix, null empty
// publicKey/signature).
type RPCMomentum struct {
	Version         uint64             `json:"version"`
	ChainIdentifier uint64             `json:"chainIdentifier"`
	Hash            string             `json:"hash"`
	PreviousHash    string             `json:"previousHash"`
	Height          uint64             `json:"height"`
	Timestamp       int64              `json:"timestamp"`
	Data            B64Bytes           `json:"data"`
	Content         []RPCAccountHeader `json:"content"`
	ChangesHash     string             `json:"changesHash"`
	PublicKey       NullableB64Bytes   `json:"publicKey"`
	Signature       NullableB64Bytes   `json:"signature"`
	NextFusionPrice uint64             `json:"nextFusionPrice"`
	NextWorkPrice   uint64             `json:"nextWorkPrice"`
	Producer        string             `json:"producer"`
}

// ToRPCMomentum converts a domain *nom.Momentum into its exact JSON-RPC schema.
func ToRPCMomentum(m *nom.Momentum) *RPCMomentum {
	if m == nil {
		return nil
	}
	content := make([]RPCAccountHeader, len(m.Content))
	for i, hdr := range m.Content {
		content[i] = RPCAccountHeader{
			Address: hdr.Address.String(),
			Hash:    hdr.Hash.String(),
			Height:  hdr.Height,
		}
	}
	return &RPCMomentum{
		Version:         m.Version,
		ChainIdentifier: m.ChainIdentifier,
		Hash:            m.Hash.String(),
		PreviousHash:    m.PreviousHash.String(),
		Height:          m.Height,
		Timestamp:       int64(m.TimestampUnix),
		Data:            B64Bytes(m.Data),
		Content:         content,
		ChangesHash:     m.ChangesHash.String(),
		PublicKey:       NullableB64Bytes(m.PublicKey),
		Signature:       NullableB64Bytes(m.Signature),
		NextFusionPrice: m.NextFusionPrice,
		NextWorkPrice:   m.NextWorkPrice,
		Producer:        types.PubKeyToAddress(m.PublicKey).String(),
	}
}

// RPCToken is the JSON wire representation of TokenContract TokenInfo.
type RPCToken struct {
	Name          string     `json:"name"`
	Symbol        string     `json:"symbol"`
	Domain        string     `json:"domain"`
	TotalSupply   AmountJSON `json:"totalSupply"`
	Decimals      uint8      `json:"decimals"`
	Owner         string     `json:"owner"`
	TokenStandard string     `json:"tokenStandard"`
	MaxSupply     AmountJSON `json:"maxSupply"`
	IsBurnable    bool       `json:"isBurnable"`
	IsMintable    bool       `json:"isMintable"`
	IsUtility     bool       `json:"isUtility"`
}

func toRPCToken(ti *token.TokenInfo) *RPCToken {
	if ti == nil {
		return nil
	}
	return &RPCToken{
		Name:          ti.TokenName,
		Symbol:        ti.TokenSymbol,
		Domain:        ti.TokenDomain,
		TotalSupply:   AmountJSON(ti.TotalSupply),
		Decimals:      ti.Decimals,
		Owner:         ti.Owner.String(),
		TokenStandard: ti.TokenStandard.String(),
		MaxSupply:     AmountJSON(ti.MaxSupply),
		IsBurnable:    ti.IsBurnable,
		IsMintable:    ti.IsMintable,
		IsUtility:     ti.IsUtility,
	}
}

// RPCConfirmationDetail attaches confirmation height/hash/timestamp to a committed AccountBlock.
type RPCConfirmationDetail struct {
	NumConfirmations  uint64 `json:"numConfirmations"`
	MomentumHeight    uint64 `json:"momentumHeight"`
	MomentumHash      string `json:"momentumHash"`
	MomentumTimestamp int64  `json:"momentumTimestamp"`
}

// RPCDescendantBlock is the JSON wire representation of a nested descendant
// AccountBlock inside RPCAccountBlock.DescendantBlocks. Per canonical Zenon
// schema (P7-19), descendants omit top-level RPC wrapper fields (token,
// confirmationDetail, pairedAccountBlock).
type RPCDescendantBlock struct {
	Version              uint64                `json:"version"`
	ChainIdentifier      uint64                `json:"chainIdentifier"`
	BlockType            uint64                `json:"blockType"`
	Hash                 string                `json:"hash"`
	PreviousHash         string                `json:"previousHash"`
	Height               uint64                `json:"height"`
	MomentumAcknowledged RPCHashHeight         `json:"momentumAcknowledged"`
	Address              string                `json:"address"`
	ToAddress            string                `json:"toAddress"`
	Amount               AmountJSON            `json:"amount"`
	TokenStandard        string                `json:"tokenStandard"`
	FromBlockHash        string                `json:"fromBlockHash"`
	DescendantBlocks     []*RPCDescendantBlock `json:"descendantBlocks"`
	Data                 B64Bytes              `json:"data"`
	FusedPlasma          uint64                `json:"fusedPlasma"`
	Difficulty           uint64                `json:"difficulty"`
	Nonce                string                `json:"nonce"`
	BasePlasma           uint64                `json:"basePlasma"`
	UsedPlasma           uint64                `json:"usedPlasma"`
	ChangesHash          string                `json:"changesHash"`
	PublicKey            NullableB64Bytes      `json:"publicKey"`
	Signature            NullableB64Bytes      `json:"signature"`
}

// RPCAccountBlock is the JSON wire representation of nom.AccountBlock with
// exact spec/08 §3.1 overrides ("usedPlasma" from TotalPlasma, 16-hex nonce,
// null empty publicKey/signature, and wrapper fields token, confirmationDetail,
// pairedAccountBlock).
type RPCAccountBlock struct {
	Version              uint64                 `json:"version"`
	ChainIdentifier      uint64                 `json:"chainIdentifier"`
	BlockType            uint64                 `json:"blockType"`
	Hash                 string                 `json:"hash"`
	PreviousHash         string                 `json:"previousHash"`
	Height               uint64                 `json:"height"`
	MomentumAcknowledged RPCHashHeight          `json:"momentumAcknowledged"`
	Address              string                 `json:"address"`
	ToAddress            string                 `json:"toAddress"`
	Amount               AmountJSON             `json:"amount"`
	TokenStandard        string                 `json:"tokenStandard"`
	FromBlockHash        string                 `json:"fromBlockHash"`
	DescendantBlocks     []*RPCDescendantBlock  `json:"descendantBlocks"`
	Data                 OptionalB64Bytes       `json:"data"`
	FusedPlasma          uint64                 `json:"fusedPlasma"`
	Difficulty           uint64                 `json:"difficulty"`
	Nonce                string                 `json:"nonce"`
	BasePlasma           uint64                 `json:"basePlasma"`
	UsedPlasma           uint64                 `json:"usedPlasma"`
	ChangesHash          string                 `json:"changesHash"`
	PublicKey            NullableB64Bytes       `json:"publicKey"`
	Signature            NullableB64Bytes       `json:"signature"`
	Token                *RPCToken              `json:"token"`
	ConfirmationDetail   *RPCConfirmationDetail `json:"confirmationDetail"`
	PairedAccountBlock   *RPCAccountBlock       `json:"pairedAccountBlock"`
}

func buildRPCDescendantBlock(src *nom.AccountBlock) *RPCDescendantBlock {
	return &RPCDescendantBlock{
		Version:              src.Version,
		ChainIdentifier:      src.ChainIdentifier,
		BlockType:            src.BlockType,
		Hash:                 src.Hash.String(),
		PreviousHash:         src.PreviousHash.String(),
		Height:               src.Height,
		MomentumAcknowledged: toRPCHashHeight(src.MomentumAcknowledged),
		Address:              src.Address.String(),
		ToAddress:            src.ToAddress.String(),
		Amount:               AmountJSON(src.Amount),
		TokenStandard:        src.TokenStandard.String(),
		FromBlockHash:        src.FromBlockHash.String(),
		DescendantBlocks:     []*RPCDescendantBlock{},
		Data:                 B64Bytes(src.Data),
		FusedPlasma:          src.FusedPlasma,
		Difficulty:           src.Difficulty,
		Nonce:                src.Nonce.String(),
		BasePlasma:           src.BasePlasma,
		UsedPlasma:           src.TotalPlasma,
		ChangesHash:          src.ChangesHash.String(),
		PublicKey:            NullableB64Bytes(src.PublicKey),
		Signature:            NullableB64Bytes(src.Signature),
	}
}

func populateRPCDescendants(srcRoot *nom.AccountBlock) []*RPCDescendantBlock {
	if len(srcRoot.DescendantBlocks) == 0 {
		return []*RPCDescendantBlock{}
	}
	type workItem struct {
		src *nom.AccountBlock
		dst *RPCDescendantBlock
	}
	topList := make([]*RPCDescendantBlock, len(srcRoot.DescendantBlocks))
	var stack []workItem
	for i, d := range srcRoot.DescendantBlocks {
		if d == nil {
			continue
		}
		child := buildRPCDescendantBlock(d)
		topList[i] = child
		if len(d.DescendantBlocks) > 0 {
			stack = append(stack, workItem{src: d, dst: child})
		}
	}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		cur.dst.DescendantBlocks = make([]*RPCDescendantBlock, len(cur.src.DescendantBlocks))
		for i, d := range cur.src.DescendantBlocks {
			if d == nil {
				continue
			}
			child := buildRPCDescendantBlock(d)
			cur.dst.DescendantBlocks[i] = child
			if len(d.DescendantBlocks) > 0 {
				stack = append(stack, workItem{src: d, dst: child})
			}
		}
	}
	return topList
}

// accountBlockFormatCache memoizes per-call frontier height, token metadata,
// and momentum confirmation details across multi-block RPC formatting calls
// (e.g. getDetailedMomentumsByHeight, getAccountBlocksByHeight/Page) to avoid
// redundant Pebble reads (P7-25).
type accountBlockFormatCache struct {
	ms          *chain.MomentumStore
	params      *common.ProtocolParams
	frontierH   uint64
	tokCtx      *rpcVmContext
	tokens      map[types.ZenonTokenStandard]*RPCToken
	momConfs    map[uint64]*RPCConfirmationDetail
	genesisConf *RPCConfirmationDetail
	genesisDone bool
}

func newAccountBlockFormatCache(ms *chain.MomentumStore, params *common.ProtocolParams) *accountBlockFormatCache {
	c := &accountBlockFormatCache{
		ms:       ms,
		params:   params,
		tokens:   make(map[types.ZenonTokenStandard]*RPCToken, 4),
		momConfs: make(map[uint64]*RPCConfirmationDetail, 8),
	}
	if ms != nil {
		if hh, err := ms.Identifier(); err == nil {
			c.frontierH = hh.Height
		}
		if vctx, err := newRPCVmContext(ms, types.TokenContract, params, nil); err == nil {
			c.tokCtx = vctx
		}
	}
	return c
}

func (c *accountBlockFormatCache) tokenFor(zts types.ZenonTokenStandard) *RPCToken {
	if c == nil || c.tokCtx == nil || zts == types.ZeroTokenStandard {
		return nil
	}
	if tok, ok := c.tokens[zts]; ok {
		return tok
	}
	var rpcTok *RPCToken
	if ti, tErr := token.GetTokenInfo(c.tokCtx, zts); tErr == nil && ti != nil {
		rpcTok = toRPCToken(ti)
	}
	c.tokens[zts] = rpcTok
	return rpcTok
}

func (c *accountBlockFormatCache) confirmationForMomentum(m *nom.Momentum) *RPCConfirmationDetail {
	if c == nil || m == nil || m.Height == 0 {
		return nil
	}
	if cd, ok := c.momConfs[m.Height]; ok {
		return cd
	}
	numConf := uint64(1)
	if c.frontierH >= m.Height {
		numConf = c.frontierH - m.Height + 1
	}
	cd := &RPCConfirmationDetail{
		NumConfirmations:  numConf,
		MomentumHeight:    m.Height,
		MomentumHash:      m.Hash.String(),
		MomentumTimestamp: int64(m.TimestampUnix),
	}
	c.momConfs[m.Height] = cd
	if m.Height == 1 {
		c.genesisConf = cd
		c.genesisDone = true
	}
	return cd
}

func (c *accountBlockFormatCache) confirmationForHeight(confH uint64) *RPCConfirmationDetail {
	if c == nil || c.ms == nil || confH == 0 {
		return nil
	}
	if cd, ok := c.momConfs[confH]; ok {
		return cd
	}
	m, err := c.ms.ByHeight(confH)
	if err != nil || m == nil {
		c.momConfs[confH] = nil
		return nil
	}
	return c.confirmationForMomentum(m)
}

func (c *accountBlockFormatCache) genesisConfirmationDetail() *RPCConfirmationDetail {
	if c == nil || c.ms == nil {
		return nil
	}
	if !c.genesisDone {
		c.genesisConf = c.confirmationForHeight(1)
		c.genesisDone = true
	}
	return c.genesisConf
}

func buildBaseRPCAccountBlock(blk *nom.AccountBlock) *RPCAccountBlock {
	data := blk.Data
	if data == nil {
		data = []byte{}
	}
	return &RPCAccountBlock{
		Version:              blk.Version,
		ChainIdentifier:      blk.ChainIdentifier,
		BlockType:            blk.BlockType,
		Hash:                 blk.Hash.String(),
		PreviousHash:         blk.PreviousHash.String(),
		Height:               blk.Height,
		MomentumAcknowledged: toRPCHashHeight(blk.MomentumAcknowledged),
		Address:              blk.Address.String(),
		ToAddress:            blk.ToAddress.String(),
		Amount:               AmountJSON(blk.Amount),
		TokenStandard:        blk.TokenStandard.String(),
		FromBlockHash:        blk.FromBlockHash.String(),
		DescendantBlocks:     populateRPCDescendants(blk),
		Data:                 OptionalB64Bytes(data),
		FusedPlasma:          blk.FusedPlasma,
		Difficulty:           blk.Difficulty,
		Nonce:                blk.Nonce.String(),
		BasePlasma:           blk.BasePlasma,
		UsedPlasma:           blk.TotalPlasma,
		ChangesHash:          blk.ChangesHash.String(),
		PublicKey:            NullableB64Bytes(blk.PublicKey),
		Signature:            NullableB64Bytes(blk.Signature),
	}
}

func (c *accountBlockFormatCache) genesisPairedPlaceholder() *RPCAccountBlock {
	// P7-31: canonical genesis-receive placeholder pairedAccountBlock carries
	// blockType: 4 (BlockTypeContractSend), data: null, and momentum-1 confirmationDetail.
	placeholder := buildBaseRPCAccountBlock(&nom.AccountBlock{
		BlockType: nom.BlockTypeContractSend,
	})
	placeholder.Data = nil
	if cd := c.genesisConfirmationDetail(); cd != nil {
		cp := *cd
		placeholder.ConfirmationDetail = &cp
	}
	return placeholder
}

func (c *accountBlockFormatCache) formatBlock(blk *nom.AccountBlock, precomputedConf *RPCConfirmationDetail, includePaired bool) *RPCAccountBlock {
	if blk == nil {
		return nil
	}
	out := buildBaseRPCAccountBlock(blk)
	if c == nil || c.ms == nil {
		return out
	}
	if blk.TokenStandard != types.ZeroTokenStandard {
		out.Token = c.tokenFor(blk.TokenStandard)
	}
	if precomputedConf != nil {
		cp := *precomputedConf
		out.ConfirmationDetail = &cp
	} else if confH, ok, err := c.ms.GetBlockConfirmationHeight(blk.Hash); err == nil && ok && confH > 0 {
		if cd := c.confirmationForHeight(confH); cd != nil {
			cp := *cd
			out.ConfirmationDetail = &cp
		}
	}
	if includePaired {
		if blk.BlockType == nom.BlockTypeGenesisReceive {
			out.PairedAccountBlock = c.genesisPairedPlaceholder()
		} else {
			var paired *nom.AccountBlock
			if blk.FromBlockHash != types.ZeroHash {
				if pb, err := c.ms.GetAccountBlockByHash(blk.FromBlockHash); err == nil && pb != nil {
					paired = pb
				}
			} else if blk.BlockType == nom.BlockTypeUserSend || blk.BlockType == nom.BlockTypeContractSend {
				if recvHdr, err := c.ms.GetAccountMailbox(blk.Address).GetReceivingBlock(blk.Hash); err == nil && recvHdr != nil {
					if pb, err := c.ms.GetAccountStore(recvHdr.Address).ByHeight(recvHdr.Height); err == nil && pb != nil {
						paired = pb
					}
				}
			}
			if paired != nil {
				out.PairedAccountBlock = c.formatBlock(paired, nil, false)
			}
		}
	}
	return out
}

// ToRPCAccountBlock converts a domain *nom.AccountBlock into its enriched RPC
// wrapper using an optional read-only MomentumStore (for token metadata,
// confirmationDetail, and pairedAccountBlock). Iterative over descendants!
func ToRPCAccountBlock(blk *nom.AccountBlock, ms *chain.MomentumStore, params *common.ProtocolParams, includePaired bool) *RPCAccountBlock {
	if blk == nil {
		return nil
	}
	if ms == nil {
		return buildBaseRPCAccountBlock(blk)
	}
	cache := newAccountBlockFormatCache(ms, params)
	return cache.formatBlock(blk, nil, includePaired)
}

func parseIncomingAmount(raw json.RawMessage) (common.Uint256, bool, error) {
	if isJSONNull(raw) {
		return common.ZeroUint256(), false, nil
	}
	trimmed := bytes.TrimSpace(raw)
	// P7-36: ONLY JSON strings (or null) are permitted for AccountBlock amount;
	// bare JSON numbers (e.g. "amount": 5 or -1) must return -32602.
	if len(trimmed) == 0 || trimmed[0] != '"' {
		return common.ZeroUint256(), false, &RPCError{Code: ErrCodeInvalidParams, Message: "invalid argument 0: invalid amount: amount must be a base-10 string"}
	}
	var s string
	if err := json.Unmarshal(trimmed, &s); err != nil {
		return common.ZeroUint256(), false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid amount: %s", sanitizeJSONErr(err))}
	}
	if err := jsonx.CheckAmountDigits(s); err != nil {
		return common.ZeroUint256(), false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid amount: %v", err)}
	}
	if len(s) > 0 && s[0] == '-' {
		for i := 1; i < len(s); i++ {
			if s[i] != '0' {
				return common.ZeroUint256(), true, nil
			}
		}
		return common.ZeroUint256(), false, nil
	}
	u, err := jsonx.ParseAmountUint256(s)
	if err != nil {
		return common.ZeroUint256(), false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid amount: %v", err)}
	}
	return u, false, nil
}

// ParseIncomingAccountBlockJSON parses an incoming AccountBlock JSON parameter
// (e.g. ledger.publishRawTransaction) iteratively with O(1) Go stack depth,
// enforcing MaxDescendantDepth (10,000) and MaxAmountDigits (77) (spec/08 §3.2,
// spec/02 §7).
func ParseIncomingAccountBlockJSON(raw json.RawMessage) (*nom.AccountBlock, error) {
	blk, negAmt, err := parseIncomingAccountBlockJSON(raw)
	if err != nil {
		return nil, err
	}
	if negAmt {
		return nil, &RPCError{Code: ErrCodeDefault, Message: vmerr.ErrABAmountNegative.Error()}
	}
	return blk, nil
}

// parseIncomingAccountBlockJSON parses an incoming AccountBlock JSON payload
// while deferring non-zero negative amount strings via negativeAmount so
// publishRawTransaction can apply canonical pre-verifier and verifier refusal
// precedence before reporting ErrABAmountNegative (P7-36).
func parseIncomingAccountBlockJSON(raw json.RawMessage) (*nom.AccountBlock, bool, error) {
	if isJSONNull(raw) {
		// P7-13: publishRawTransaction([null]) decodes nil *AccountBlock and
		// returns -32000 from the handler rather than -32602.
		return nil, false, &RPCError{Code: ErrCodeDefault, Message: "account block must not be null"}
	}
	if err := jsonx.CheckDepth(raw, jsonx.MaxDescendantDepth); err != nil {
		return nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: account block JSON invalid or exceeds max depth: %v", err)}
	}

	type wireBlock struct {
		Version              uint64            `json:"version"`
		ChainIdentifier      uint64            `json:"chainIdentifier"`
		BlockType            uint64            `json:"blockType"`
		Hash                 string            `json:"hash"`
		PreviousHash         string            `json:"previousHash"`
		Height               uint64            `json:"height"`
		MomentumAcknowledged *RPCHashHeight    `json:"momentumAcknowledged"`
		Address              string            `json:"address"`
		ToAddress            string            `json:"toAddress"`
		Amount               json.RawMessage   `json:"amount"`
		TokenStandard        string            `json:"tokenStandard"`
		FromBlockHash        string            `json:"fromBlockHash"`
		DescendantBlocks     []json.RawMessage `json:"descendantBlocks"`
		Data                 B64Bytes          `json:"data"`
		FusedPlasma          uint64            `json:"fusedPlasma"`
		Difficulty           uint64            `json:"difficulty"`
		Nonce                string            `json:"nonce"`
		BasePlasma           uint64            `json:"basePlasma"`
		UsedPlasma           uint64            `json:"usedPlasma"`
		TotalPlasma          uint64            `json:"totalPlasma"`
		ChangesHash          string            `json:"changesHash"`
		PublicKey            NullableB64Bytes  `json:"publicKey"`
		Signature            NullableB64Bytes  `json:"signature"`
	}

	parseOne := func(rawItem json.RawMessage) (*nom.AccountBlock, []json.RawMessage, bool, error) {
		var w wireBlock
		if err := json.Unmarshal(rawItem, &w); err != nil {
			return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: %s", sanitizeJSONErr(err))}
		}
		blk := &nom.AccountBlock{
			Version:         w.Version,
			ChainIdentifier: w.ChainIdentifier,
			BlockType:       w.BlockType,
			Height:          w.Height,
			Data:            []byte(w.Data),
			FusedPlasma:     w.FusedPlasma,
			Difficulty:      w.Difficulty,
			BasePlasma:      w.BasePlasma,
			TotalPlasma:     w.UsedPlasma,
			PublicKey:       []byte(w.PublicKey),
			Signature:       []byte(w.Signature),
		}
		if blk.TotalPlasma == 0 && w.TotalPlasma != 0 {
			blk.TotalPlasma = w.TotalPlasma
		}
		var err error
		if w.Hash != "" {
			if blk.Hash, err = types.HexToHash(w.Hash); err != nil {
				return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid hash: %v", err)}
			}
		}
		if w.PreviousHash != "" {
			if blk.PreviousHash, err = types.HexToHash(w.PreviousHash); err != nil {
				return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid previousHash: %v", err)}
			}
		}
		if w.MomentumAcknowledged != nil {
			if w.MomentumAcknowledged.Hash != "" {
				h, err := types.HexToHash(w.MomentumAcknowledged.Hash)
				if err != nil {
					return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid momentumAcknowledged.hash: %v", err)}
				}
				blk.MomentumAcknowledged.Hash = h
			}
			blk.MomentumAcknowledged.Height = w.MomentumAcknowledged.Height
		}
		if w.Address != "" {
			if blk.Address, err = types.ParseAddress(w.Address); err != nil {
				return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid address: %v", err)}
			}
		}
		if w.ToAddress != "" {
			if blk.ToAddress, err = types.ParseAddress(w.ToAddress); err != nil {
				return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid toAddress: %v", err)}
			}
		}
		var negAmt bool
		if !isJSONNull(w.Amount) {
			amt, neg, err := parseIncomingAmount(w.Amount)
			if err != nil {
				return nil, nil, false, err
			}
			blk.Amount = amt
			negAmt = neg
		}
		if w.TokenStandard != "" {
			if blk.TokenStandard, err = types.ParseZTS(w.TokenStandard); err != nil {
				return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid tokenStandard: %v", err)}
			}
		}
		if w.FromBlockHash != "" {
			if blk.FromBlockHash, err = types.HexToHash(w.FromBlockHash); err != nil {
				return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid fromBlockHash: %v", err)}
			}
		}
		if w.Nonce != "" {
			// P7-36: tolerate non-hex nonce strings by zeroing so verifier runs cleanly.
			if parsedNonce, nErr := nom.ParseNonce(w.Nonce); nErr == nil {
				blk.Nonce = parsedNonce
			}
		}
		if w.ChangesHash != "" {
			if blk.ChangesHash, err = types.HexToHash(w.ChangesHash); err != nil {
				return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: invalid changesHash: %v", err)}
			}
		}
		return blk, w.DescendantBlocks, negAmt, nil
	}

	root, rootDescs, rootNeg, err := parseOne(raw)
	if err != nil {
		return nil, false, err
	}

	type frame struct {
		parent *nom.AccountBlock
		descs  []json.RawMessage
		depth  int
	}
	stack := make([]frame, 0, 8)
	if len(rootDescs) > 0 {
		stack = append(stack, frame{parent: root, descs: rootDescs, depth: 1})
	}
	for len(stack) > 0 {
		top := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if top.depth > jsonx.MaxDescendantDepth {
			return nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: "invalid argument 0: descendantBlocks exceeds max depth 10000"}
		}
		top.parent.DescendantBlocks = make([]*nom.AccountBlock, 0, len(top.descs))
		for _, rawDesc := range top.descs {
			if isJSONNull(rawDesc) {
				top.parent.DescendantBlocks = append(top.parent.DescendantBlocks, nil)
				continue
			}
			child, grandDescs, _, err := parseOne(rawDesc)
			if err != nil {
				return nil, false, err
			}
			top.parent.DescendantBlocks = append(top.parent.DescendantBlocks, child)
			if len(grandDescs) > 0 {
				stack = append(stack, frame{parent: child, descs: grandDescs, depth: top.depth + 1})
			}
		}
	}
	return root, rootNeg, nil
}

// RPCDetailedMomentum enforces the exact spec/08 §3.1 key structure:
// {"blocks": [...], "momentum": {...}}.
type RPCDetailedMomentum struct {
	Blocks   []*RPCAccountBlock `json:"blocks"`
	Momentum *RPCMomentum       `json:"momentum"`
}

// RPCDetailedMomentumList enforces spec/08 §3.1: `more` has `omitempty` (omitted when false).
type RPCDetailedMomentumList struct {
	List  []*RPCDetailedMomentum `json:"list"`
	Count int                    `json:"count"`
	More  bool                   `json:"more,omitempty"`
}

// RPCMomentumList is the paginated Momentum list response.
type RPCMomentumList struct {
	List  []*RPCMomentum `json:"list"`
	Count int            `json:"count"`
}

// RPCAccountBlockList enforces spec/08 §3.1: `more` is ALWAYS present (no omitempty!).
type RPCAccountBlockList struct {
	List  []*RPCAccountBlock `json:"list"`
	Count int                `json:"count"`
	More  bool               `json:"more"`
}

// RPCBalanceInfoEntry maps a ZTS token to its Token metadata + balance string.
type RPCBalanceInfoEntry struct {
	Token   *RPCToken  `json:"token"`
	Balance AmountJSON `json:"balance"`
}

// RPCAccountInfo matches ledger.getAccountInfoByAddress (spec/08 §3.2).
type RPCAccountInfo struct {
	Address       string                          `json:"address"`
	AccountHeight uint64                          `json:"accountHeight"`
	BalanceInfo   map[string]*RPCBalanceInfoEntry `json:"balanceInfoMap"`
}

// -----------------------------------------------------------------------------
// Mandatory PascalCase Embedded Contract Schemas (spec/08 §3.1–§3.2)
// -----------------------------------------------------------------------------

// RPCPlasmaVariables matches embedded.plasma.getVariables (PascalCase keys!).
type RPCPlasmaVariables struct {
	MaxBasePlasmaInMomentum uint64 `json:"MaxBasePlasmaInMomentum"`
	FusedPlasmaTarget       uint64 `json:"FusedPlasmaTarget"`
	PowPlasmaTarget         uint64 `json:"PowPlasmaTarget"`
	MaxPriceChangePercent   uint64 `json:"MaxPriceChangePercent"`
	PriceChangeDenominator  uint64 `json:"PriceChangeDenominator"`
}

// RPCTimeChallengeInfo matches embedded.bridge/liquidity.getTimeChallengesInfo (PascalCase keys!).
type RPCTimeChallengeInfo struct {
	MethodName           string `json:"MethodName"`
	ParamsHash           string `json:"ParamsHash"`
	ChallengeStartHeight uint64 `json:"ChallengeStartHeight"`
}
