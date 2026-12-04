// Package rpc implements Zenon's pure-stdlib HTTP and RFC 6455 WebSocket
// JSON-RPC 2.0 server and all 15 namespaces / 78+ methods specified in
// spec/08 §3.1–§3.2, spec/02 §6–§7, spec/09 §3.8, and OWNERSHIP.tsv.
package rpc

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"sync"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/codec/jsonx"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
)

// Server defaults, timeouts, and security/DoS caps (spec/08 §3.1, spec/02 §7, OWNERSHIP.tsv).
const (
	DefaultHTTPHost = "127.0.0.1"
	DefaultHTTPPort = 35997
	DefaultWSHost   = "127.0.0.1"
	DefaultWSPort   = 35998

	HTTPReadTimeout  = 30 * time.Second
	HTTPWriteTimeout = 30 * time.Second
	HTTPIdleTimeout  = 120 * time.Second
	ShutdownTimeout  = 5 * time.Second

	MaxHTTPBodySize                  = 5 * 1024 * 1024  // 5 MiB -> HTTP 413
	DefaultMaxConcurrentHTTPRequests = 256              // -> HTTP 503 + -32005
	DefaultMaxHTTPConnections        = 1024             // TCP conn cap
	DefaultMaxWSConnections          = 1024             // TCP conn cap
	MaxBatchCalls                    = 1000             // 1..1,000 -> -32600
	MaxBatchResponseBytes            = 25_000_000       // 25 MB -> tail -32003
	MaxDetailedMomentumResponseBytes = 10_000_000       // 10 MB cap + more:true
	MaxWSFrameSize                   = 15 * 1024 * 1024 // 15 MiB
	WSPingInterval                   = 60 * time.Second
	WSFrameReadTimeout               = 30 * time.Second
	MaxWSCallsPerConn                = 64
	DefaultMaxSubsPerConn            = 64
	DefaultMaxSubsGlobal             = 4096

	// Pagination & parameter caps (spec/08 §3.2).
	MaxPageSize           = 1024
	MaxUnreceivedPageSize = 50
	MaxUnreceivedOffset   = 10_000
	MaxPillarNameLen      = 40
	MaxPillarVoteHashes   = 1024
)

// JSON-RPC 2.0 and Zenon server error codes.
const (
	ErrCodeParseError       = common.ErrCodeParseError       // -32700
	ErrCodeInvalidRequest   = common.ErrCodeInvalidRequest   // -32600
	ErrCodeMethodNotFound   = common.ErrCodeMethodNotFound   // -32601
	ErrCodeInvalidParams    = common.ErrCodeInvalidParams    // -32602
	ErrCodeInternalError    = -32603                         // -32603
	ErrCodeDefault          = common.ErrCodeDefault          // -32000
	ErrCodeResponseTooLarge = common.ErrCodeResponseTooLarge // -32003
	ErrCodeLimitExceeded    = common.ErrCodeLimitExceeded    // -32005
)

// RPCError is the JSON-RPC 2.0 wire error object.
type RPCError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

// Error implements error.
func (e *RPCError) Error() string {
	if e == nil {
		return ""
	}
	return fmt.Sprintf("rpc error (%d): %s", e.Code, e.Message)
}

// RPCRequest is a parsed JSON-RPC 2.0 request envelope.
type RPCRequest struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method"`
	Params  json.RawMessage `json:"params,omitempty"`
}

// RPCResponse is a JSON-RPC 2.0 response envelope.
type RPCResponse struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Result  any             `json:"result,omitempty"`
	Error   *RPCError       `json:"error,omitempty"`
}

// MarshalJSON ensures Result is emitted as JSON null when Error == nil && Result == nil
// (e.g. ledger.publishRawTransaction -> {"jsonrpc":"2.0","id":1,"result":null}).
func (r RPCResponse) MarshalJSON() ([]byte, error) {
	id := r.ID
	if len(id) == 0 {
		id = json.RawMessage("null")
	}
	if r.Error != nil {
		type errEnv struct {
			JSONRPC string          `json:"jsonrpc"`
			ID      json.RawMessage `json:"id"`
			Error   *RPCError       `json:"error"`
		}
		return json.Marshal(errEnv{
			JSONRPC: "2.0",
			ID:      id,
			Error:   r.Error,
		})
	}
	type okEnv struct {
		JSONRPC string          `json:"jsonrpc"`
		ID      json.RawMessage `json:"id"`
		Result  any             `json:"result"`
	}
	return json.Marshal(okEnv{
		JSONRPC: "2.0",
		ID:      id,
		Result:  r.Result,
	})
}

// toRPCError converts any Go error into a JSON-RPC 2.0 *RPCError preserving
// common.CodedError / *RPCError codes and defaulting others to -32000.
func toRPCError(err error) *RPCError {
	if err == nil {
		return nil
	}
	var re *RPCError
	if errors.As(err, &re) {
		code := re.Code
		if code == 0 {
			code = ErrCodeDefault
		}
		return &RPCError{Code: code, Message: re.Message}
	}
	var ce common.CodedError
	if errors.As(err, &ce) {
		return &RPCError{Code: ce.Code(), Message: ce.Error()}
	}
	return &RPCError{Code: ErrCodeDefault, Message: err.Error()}
}

// PeerNetworkInfo describes one connected P2P peer for stats.networkInfo.
type PeerNetworkInfo struct {
	PublicKey string `json:"publicKey"`
	IP        string `json:"ip"`
	Name      string `json:"name"`
}

// NetworkInfoResponse matches stats.networkInfo (spec/08 §3.2).
type NetworkInfoResponse struct {
	NumPeers int               `json:"numPeers"`
	Peers    []PeerNetworkInfo `json:"peers"`
	Self     PeerNetworkInfo   `json:"self"`
}

// NetworkProvider supplies live P2P peer info to stats.networkInfo.
type NetworkProvider interface {
	NetworkInfo() NetworkInfoResponse
}

// SyncProvider supplies live sync status to stats.syncInfo.
type SyncProvider interface {
	SyncInfo() protocol.SyncInfo
}

// ProcessInfo identifies the running node binary for stats.processInfo.
type ProcessInfo struct {
	Version string `json:"version"`
	Commit  string `json:"commit"`
}

// Backend aggregates the read-only chain, mempool, consensus, supervisor,
// network, and tx-submission dependencies consumed by all 15 RPC namespaces.
type Backend struct {
	MomentumPool *chain.MomentumPool
	AccountPool  *chain.AccountPool
	ChainCache   *cache.ChainCache
	Consensus    engine.EpochStatsProvider
	Supervisor   *supervisor.Supervisor
	Params       *common.ProtocolParams
	Network      NetworkProvider
	Sync         SyncProvider
	SubmitTx     func(ctx context.Context, blk *nom.AccountBlock) error
	Process      ProcessInfo
	Clock        common.Clock
}

func (b *Backend) params() *common.ProtocolParams {
	if b != nil && b.Params != nil {
		return b.Params
	}
	if b != nil && b.Supervisor != nil && b.Supervisor.Params() != nil {
		return b.Supervisor.Params()
	}
	return common.AlphanetParams()
}

func (b *Backend) clock() common.Clock {
	if b != nil && b.Clock != nil {
		return b.Clock
	}
	return common.RealClock{}
}

// Config configures the HTTP and WebSocket JSON-RPC 2.0 servers (spec/08 §3.1, §4.1).
type Config struct {
	EnableHTTP               bool
	EnableWS                 bool
	HTTPHost                 string
	HTTPPort                 int
	WSHost                   string
	WSPort                   int
	Endpoints                []string // optional namespace allowlist; empty enables all 15
	HTTPVirtualHosts         []string
	HTTPCors                 []string
	WSOrigins                []string
	MaxSubscriptionsPerConn  int
	MaxSubscriptions         int
	MaxWSConnectionsPerIP    int
	MaxConcurrentHTTPRequest int
	MaxHTTPConnections       int
	MaxWSConnections         int
	MaxBatchCalls            int
	MaxBatchResponseBytes    int
	WSPingInterval           time.Duration
	WSFrameReadTimeout       time.Duration
}

// DefaultConfig returns a Config populated with spec/08 §3.1 / §4.1 defaults.
func DefaultConfig() Config {
	return Config{
		EnableHTTP:               true,
		EnableWS:                 true,
		HTTPHost:                 DefaultHTTPHost,
		HTTPPort:                 DefaultHTTPPort,
		WSHost:                   DefaultWSHost,
		WSPort:                   DefaultWSPort,
		HTTPVirtualHosts:         []string{"localhost"},
		MaxSubscriptionsPerConn:  DefaultMaxSubsPerConn,
		MaxSubscriptions:         DefaultMaxSubsGlobal,
		MaxWSConnectionsPerIP:    0,
		MaxConcurrentHTTPRequest: DefaultMaxConcurrentHTTPRequests,
		MaxHTTPConnections:       DefaultMaxHTTPConnections,
		MaxWSConnections:         DefaultMaxWSConnections,
		MaxBatchCalls:            MaxBatchCalls,
		MaxBatchResponseBytes:    MaxBatchResponseBytes,
		WSPingInterval:           WSPingInterval,
	}
}

func (c Config) withDefaults() Config {
	if c.HTTPHost == "" {
		c.HTTPHost = DefaultHTTPHost
	}
	if c.WSHost == "" {
		c.WSHost = DefaultWSHost
	}
	// Preserve explicit empty slice []string{} (rejects non-IP hosts); only
	// default to ["localhost"] when HTTPVirtualHosts is nil (unspecified).
	if c.HTTPVirtualHosts == nil {
		c.HTTPVirtualHosts = []string{"localhost"}
	}
	if c.MaxSubscriptionsPerConn <= 0 {
		c.MaxSubscriptionsPerConn = DefaultMaxSubsPerConn
	}
	if c.MaxSubscriptions <= 0 {
		c.MaxSubscriptions = DefaultMaxSubsGlobal
	}
	if c.MaxConcurrentHTTPRequest <= 0 {
		c.MaxConcurrentHTTPRequest = DefaultMaxConcurrentHTTPRequests
	}
	if c.MaxHTTPConnections <= 0 {
		c.MaxHTTPConnections = DefaultMaxHTTPConnections
	}
	if c.MaxWSConnections <= 0 {
		c.MaxWSConnections = DefaultMaxWSConnections
	}
	if c.MaxBatchCalls <= 0 {
		c.MaxBatchCalls = MaxBatchCalls
	}
	if c.MaxBatchResponseBytes <= 0 {
		c.MaxBatchResponseBytes = MaxBatchResponseBytes
	}
	if c.WSPingInterval <= 0 {
		c.WSPingInterval = WSPingInterval
	}
	return c
}

// -----------------------------------------------------------------------------
// Context helpers for transport identification (HTTP vs WS)
// -----------------------------------------------------------------------------

type ctxKey uint8

const (
	ctxKeyWSConn ctxKey = iota + 1
)

func withWSConn(ctx context.Context, conn *wsConn) context.Context {
	return context.WithValue(ctx, ctxKeyWSConn, conn)
}

func wsConnFromContext(ctx context.Context) (*wsConn, bool) {
	if ctx == nil {
		return nil, false
	}
	c, ok := ctx.Value(ctxKeyWSConn).(*wsConn)
	return c, ok && c != nil
}

// -----------------------------------------------------------------------------
// Read-only abi_common.VmContext over MVCC MomentumStore (Zero-Mutation Reads!)
// -----------------------------------------------------------------------------

var errReadOnlyContext = errors.New("rpc: read-only vm context")

// rpcVmContext adapts a pinned read-only MVCC MomentumStore + contract
// AccountStore into abi_common.VmContext so all 12 embedded contract getters
// execute directly against live MVCC snapshots with zero mutations.
type rpcVmContext struct {
	ms           *chain.MomentumStore
	as           *chain.AccountStore
	frontierOnce sync.Once
	frontier     *nom.Momentum
	params       *common.ProtocolParams
	cons         engine.EpochStatsProvider
}

func newRPCVmContext(ms *chain.MomentumStore, contractAddr types.Address, params *common.ProtocolParams, cons engine.EpochStatsProvider) (*rpcVmContext, error) {
	if ms == nil {
		return nil, &RPCError{Code: ErrCodeDefault, Message: "momentum store unavailable"}
	}
	return &rpcVmContext{
		ms:     ms,
		as:     ms.GetAccountStore(contractAddr),
		params: params,
		cons:   cons,
	}, nil
}

func (c *rpcVmContext) GetAccountStore() *chain.AccountStore   { return c.as }
func (c *rpcVmContext) GetMomentumStore() *chain.MomentumStore { return c.ms }
func (c *rpcVmContext) FrontierMomentum() *nom.Momentum {
	c.frontierOnce.Do(func() {
		if m, err := c.ms.Frontier(); err == nil {
			c.frontier = m
		}
	})
	return c.frontier
}
func (c *rpcVmContext) GetBlock() *nom.AccountBlock                   { return nil }
func (c *rpcVmContext) Params() *common.ProtocolParams                { return c.params }
func (c *rpcVmContext) EpochStatsProvider() engine.EpochStatsProvider { return c.cons }
func (c *rpcVmContext) IsSporkActive(id types.Hash) bool              { return c.ms.IsSporkActive(id) }
func (c *rpcVmContext) SporkMask() uint8                              { return c.ms.SporkMask() }
func (c *rpcVmContext) SetStorage(_, _ []byte) error                  { return errReadOnlyContext }
func (c *rpcVmContext) DeleteStorage(_ []byte) error                  { return errReadOnlyContext }
func (c *rpcVmContext) AddBalance(_ types.ZenonTokenStandard, _ common.Uint256) error {
	return errReadOnlyContext
}
func (c *rpcVmContext) SubBalance(_ types.ZenonTokenStandard, _ common.Uint256) error {
	return errReadOnlyContext
}
func (c *rpcVmContext) EmitContractSend(_ types.Address, _ types.ZenonTokenStandard, _ common.Uint256, _ []byte) *nom.AccountBlock {
	return nil
}

func (c *rpcVmContext) GetStorage(key []byte) ([]byte, error) {
	val, ok, err := c.as.GetStorage(key)
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, nil
	}
	return val, nil
}

func (c *rpcVmContext) NewStorageIter(prefix []byte) (storage.KVIterator, error) {
	return c.as.NewStorageIter(prefix)
}

func (c *rpcVmContext) Balance(zts types.ZenonTokenStandard) (common.Uint256, error) {
	return c.as.GetBalance(zts)
}

// Compile-time check that *rpcVmContext implements abi_common.VmContext.
var _ abi_common.VmContext = (*rpcVmContext)(nil)

// -----------------------------------------------------------------------------
// Parameter decoding & pagination helpers
// -----------------------------------------------------------------------------

func isJSONNull(raw json.RawMessage) bool {
	trimmed := bytes.TrimSpace(raw)
	return len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null"))
}

// sanitizeJSONErr formats encoding/json unmarshal errors without leaking
// internal Go struct or package type names (P7-22).
func sanitizeJSONErr(err error) string {
	if err == nil {
		return ""
	}
	var ut *json.UnmarshalTypeError
	if errors.As(err, &ut) {
		if ut.Field != "" {
			return fmt.Sprintf("cannot unmarshal %s into field %s", ut.Value, ut.Field)
		}
		return fmt.Sprintf("cannot unmarshal %s into expected type", ut.Value)
	}
	var se *json.SyntaxError
	if errors.As(err, &se) {
		return "invalid JSON syntax"
	}
	return err.Error()
}

// decodeParams splits a positional JSON-RPC params array into its elements and
// enforces the handler's argument-count bounds (maxCount < 0 means unbounded).
//
// For every input it returns what json.Unmarshal(raw, &[]json.RawMessage)
// followed by the minCount and maxCount checks returned, with the same error
// codes, messages and precedence. Only the cost of a rejected array differs.
// Decoding the whole array first allocated one RawMessage per element, so a
// 15 MiB `[0,0,…]` WebSocket frame cost about 976 MiB just to be rejected
// (LUP-202, #65). Now the walk stops at the first element past
// max(minCount, maxCount), and elements are copied out of raw only after both
// count checks pass, so an array rejected as too long or too short copies none
// of its elements. The only full pass over an oversized array is json.Valid's
// syntax check, which json.Unmarshal also ran.
func decodeParams(raw json.RawMessage, minCount, maxCount int) ([]json.RawMessage, error) {
	if isJSONNull(raw) {
		if minCount > 0 {
			return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too few arguments, want at least %d", minCount)}
		}
		return nil, nil
	}
	// json.Valid runs the scanner json.Unmarshal runs before it decodes
	// anything: RFC 8259 syntax, exactly one top-level value and nesting depth
	// <= 10,000. It decodes and copies nothing: apart from a pooled scanner,
	// its only allocation is that scanner's nesting stack, which grows with
	// depth (bounded by the 10,000 limit), not with the length or element
	// count of raw. Null is handled
	// above, so a valid value decodes into []json.RawMessage exactly when it
	// is an array. These two checks reject what json.Unmarshal rejected:
	// malformed JSON, trailing tokens after the array, and objects, strings,
	// numbers and booleans.
	if !json.Valid(raw) || bytes.TrimLeft(raw, " \t\r\n")[0] != '[' {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: "invalid params: expected JSON array"}
	}
	// Past max(minCount, maxCount) elements, "too few" can no longer apply and
	// "too many" must, so nothing after that point can change the result.
	limit := -1
	if maxCount >= 0 {
		limit = max(minCount, maxCount)
	}
	params, over, err := splitJSONArray(raw, limit)
	if err != nil {
		// Unreachable: raw is a valid JSON array.
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: "invalid params: expected JSON array"}
	}
	if over {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too many arguments, want at most %d", maxCount)}
	}
	if len(params) < minCount {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too few arguments, want at least %d", minCount)}
	}
	if maxCount >= 0 && len(params) > maxCount {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too many arguments, want at most %d", maxCount)}
	}
	// The array is accepted. Copy each element out of raw, as json.Unmarshal
	// did, so params never alias the request buffer.
	for i, p := range params {
		params[i] = append(json.RawMessage(nil), p...)
	}
	return params, nil
}

// maxParamsPrealloc caps the capacity splitJSONArray reserves from its limit.
// No handler takes more than 5 arguments. Past this cap the slice grows by
// append as elements arrive, so an extreme count bound such as math.MaxInt
// can neither inflate the up-front allocation nor make it panic.
const maxParamsPrealloc = 8

// splitJSONArray returns the top-level elements of raw, which must already be
// known to be a valid JSON array, as subslices of raw: it copies no element
// bytes, and the caller must copy any element it keeps. With limit >= 0 it
// returns over=true as soon as an element after the first limit appears,
// without reading that element or anything after it.
//
// It walks raw in place with jsonx.Cursor rather than json.Decoder because the
// decoder copies its input into an internal buffer that grows by doubling, so
// a single large argument would cost several times its own size.
func splitJSONArray(raw []byte, limit int) (elems []json.RawMessage, over bool, err error) {
	c, err := jsonx.NewCursor(raw, jsonx.MaxDescendantDepth)
	if err != nil {
		return nil, false, err
	}
	if err := c.BeginArray(); err != nil {
		return nil, false, err
	}
	// Even with zero capacity, make returns a non-nil empty slice, which is
	// what json.Unmarshal returns for `[]`.
	elems = make([]json.RawMessage, 0, min(max(limit, 0), maxParamsPrealloc))
	for {
		more, err := c.MoreArray()
		if err != nil {
			return nil, false, err
		}
		if !more {
			break
		}
		if limit >= 0 && len(elems) == limit {
			return nil, true, nil
		}
		elem, err := c.ReadRawValue()
		if err != nil {
			return nil, false, err
		}
		// ReadRawValue's span runs to the next token, so it can carry the
		// whitespace before a ',' or ']'. No JSON value ends in whitespace, so
		// trimming it leaves exactly the bytes json.Unmarshal returned.
		elems = append(elems, bytes.TrimRight(elem, " \t\r\n"))
	}
	if err := c.Finish(); err != nil {
		return nil, false, err
	}
	return elems, false, nil
}

func decodeArg[T any](params []json.RawMessage, idx int) (T, error) {
	var v T
	if idx < 0 || idx >= len(params) || isJSONNull(params[idx]) {
		return v, nil
	}
	if err := json.Unmarshal(params[idx], &v); err != nil {
		return v, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument %d: %s", idx, sanitizeJSONErr(err))}
	}
	return v, nil
}

func decodeAddressArg(params []json.RawMessage, idx int) (types.Address, error) {
	if idx < 0 || idx >= len(params) || isJSONNull(params[idx]) {
		return types.ZeroAddress, nil
	}
	s, err := decodeArg[string](params, idx)
	if err != nil {
		return types.ZeroAddress, err
	}
	addr, err := types.ParseAddress(s)
	if err != nil {
		return types.ZeroAddress, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument %d: invalid address: %v", idx, err)}
	}
	return addr, nil
}

func decodeHashArg(params []json.RawMessage, idx int) (types.Hash, error) {
	if idx < 0 || idx >= len(params) || isJSONNull(params[idx]) {
		return types.ZeroHash, nil
	}
	s, err := decodeArg[string](params, idx)
	if err != nil {
		return types.ZeroHash, err
	}
	h, err := types.HexToHash(s)
	if err != nil {
		return types.ZeroHash, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument %d: invalid hash: %v", idx, err)}
	}
	return h, nil
}

func decodeZTSArg(params []json.RawMessage, idx int) (types.ZenonTokenStandard, error) {
	if idx < 0 || idx >= len(params) || isJSONNull(params[idx]) {
		return types.ZeroTokenStandard, nil
	}
	s, err := decodeArg[string](params, idx)
	if err != nil {
		return types.ZeroTokenStandard, err
	}
	zts, err := types.ParseZTS(s)
	if err != nil {
		return types.ZeroTokenStandard, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument %d: invalid token standard: %v", idx, err)}
	}
	return zts, nil
}

func decodePageParams(params []json.RawMessage, idxOffset int, maxPageSize uint32) (pageIndex, pageSize uint32, err error) {
	pIdx, err := decodeArg[uint32](params, idxOffset)
	if err != nil {
		return 0, 0, err
	}
	pSize, err := decodeArg[uint32](params, idxOffset+1)
	if err != nil {
		return 0, 0, err
	}
	if pSize > maxPageSize {
		return 0, 0, &RPCError{Code: ErrCodeDefault, Message: fmt.Sprintf("pageSize %d exceeds max %d", pSize, maxPageSize)}
	}
	return pIdx, pSize, nil
}

func paginateSlice[T any](all []T, pageIndex, pageSize uint32) (page []T, more bool) {
	if pageSize == 0 || len(all) == 0 {
		return []T{}, false
	}
	start64 := uint64(pageIndex) * uint64(pageSize)
	if start64 >= uint64(len(all)) || start64 > uint64(math.MaxInt) {
		return []T{}, false
	}
	start := int(start64)
	end64 := start64 + uint64(pageSize)
	if end64 > uint64(len(all)) {
		end64 = uint64(len(all))
	}
	end := int(end64)
	out := make([]T, end-start)
	copy(out, all[start:end])
	return out, end < len(all)
}
