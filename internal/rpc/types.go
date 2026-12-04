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
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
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

// maxEchoBytes caps how many bytes of an untrusted, client-supplied string
// (an unknown method name, an unknown subscription stream name, or a JSON
// literal quoted by encoding/json) are echoed back in an RPC error message
// (LUP-199). The longest real Zenon RPC method name is 72 bytes
// ("embedded.bridge.getAllWrapTokenRequestsByToAddressNetworkClassAndChainId")
// and the longest subscription stream name is 32 bytes, so every legitimate
// name is still echoed byte-for-byte.
const maxEchoBytes = 128

// echoTruncationSuffix marks an echoed string that truncateForEcho shortened.
// It is plain ASCII so encoding/json never escapes or expands it.
const echoTruncationSuffix = "..."

// truncateForEcho bounds an untrusted string before it is echoed in an error
// message (LUP-199).
//
// When len(s) <= maxBytes, s is returned unchanged, byte for byte. Otherwise
// the result is the longest prefix of s that fits in maxBytes bytes and ends
// on a rune boundary, followed by echoTruncationSuffix. The prefix never splits
// a multi-byte rune. Each invalid UTF-8 byte inside it is replaced by U+FFFD
// (counted at its 3-byte encoded width), which is what encoding/json does to
// such bytes anyway. A truncated result is therefore always valid UTF-8, at
// most max(maxBytes, 0)+len(echoTruncationSuffix) bytes long, and costs
// O(maxBytes) work however long s is. A negative maxBytes is treated as 0, so
// any non-empty s becomes just the suffix and "" stays "".
func truncateForEcho(s string, maxBytes int) string {
	if maxBytes < 0 {
		maxBytes = 0
	}
	if len(s) <= maxBytes {
		return s
	}
	var b strings.Builder
	b.Grow(maxBytes + len(echoTruncationSuffix))
	for i := 0; i < len(s); {
		r, size := utf8.DecodeRuneInString(s[i:])
		piece := s[i : i+size]
		if r == utf8.RuneError && size == 1 {
			piece = string(utf8.RuneError)
		}
		if b.Len()+len(piece) > maxBytes {
			break
		}
		b.WriteString(piece)
		i += size
	}
	b.WriteString(echoTruncationSuffix)
	return b.String()
}

// sanitizeJSONErr formats encoding/json unmarshal errors without leaking
// internal Go struct or package type names (P7-22). UnmarshalTypeError.Value
// may hold an arbitrarily long client-supplied number literal
// ("number <literal>"), so it is bounded by truncateForEcho (LUP-199).
func sanitizeJSONErr(err error) string {
	if err == nil {
		return ""
	}
	var ut *json.UnmarshalTypeError
	if errors.As(err, &ut) {
		value := truncateForEcho(ut.Value, maxEchoBytes)
		if ut.Field != "" {
			return fmt.Sprintf("cannot unmarshal %s into field %s", value, ut.Field)
		}
		return fmt.Sprintf("cannot unmarshal %s into expected type", value)
	}
	var se *json.SyntaxError
	if errors.As(err, &se) {
		return "invalid JSON syntax"
	}
	return err.Error()
}

func decodeParams(raw json.RawMessage, minCount, maxCount int) ([]json.RawMessage, error) {
	if isJSONNull(raw) {
		if minCount > 0 {
			return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too few arguments, want at least %d", minCount)}
		}
		return nil, nil
	}
	var params []json.RawMessage
	if err := json.Unmarshal(raw, &params); err != nil {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: "invalid params: expected JSON array"}
	}
	if len(params) < minCount {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too few arguments, want at least %d", minCount)}
	}
	if maxCount >= 0 && len(params) > maxCount {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too many arguments, want at most %d", maxCount)}
	}
	return params, nil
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
