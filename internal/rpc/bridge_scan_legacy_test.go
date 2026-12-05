package rpc

import (
	"encoding/binary"
	"slices"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
)

// Pre-LUP-194 reference implementations of the embedded.bridge list
// handlers, copied verbatim (minus parameter decoding and store acquisition)
// from internal/rpc/api_embedded_ext.go and the original
// bridge.ListWrapTokenRequests at 124b4ce. They materialize and decode the
// full history and then paginate; the LUP-194 parity tests compare the
// bounded scans against them byte for byte. Do not "fix" them.

// NewBridgeVmContextForTest returns the read-only VmContext the
// embedded.bridge handlers build for ms.
func NewBridgeVmContextForTest(ms *chain.MomentumStore, params *common.ProtocolParams) (abi_common.VmContext, error) {
	return newRPCVmContext(ms, types.BridgeContract, params, nil)
}

func legacyListWrapTokenRequests(ctx abi_common.VmContext) ([]*bridge.WrapTokenRequest, error) {
	it, err := ctx.NewStorageIter([]byte{bridge.PrefixWrapRequest})
	if err != nil {
		return nil, err
	}
	var out []*bridge.WrapTokenRequest
	for ok := it.First(); ok; ok = it.Next() {
		k := it.Key()
		if len(k) < 1+types.HashSize {
			continue
		}
		var id types.Hash
		copy(id[:], k[len(k)-types.HashSize:])
		req := &bridge.WrapTokenRequest{Id: id}
		if decErr := bridge.ABI().UnpackVariable(req, "wrapRequest", it.Value()); decErr != nil {
			_ = it.Close()
			return nil, decErr
		}
		out = append(out, req)
	}
	iterErr := it.Error()
	closeErr := it.Close()
	if iterErr != nil {
		return nil, iterErr
	}
	if closeErr != nil {
		return nil, closeErr
	}
	return out, nil
}

func legacyListAllUnwrapRequests(vctx abi_common.VmContext) ([]rpcUnwrapTokenRequest, error) {
	it, err := vctx.NewStorageIter([]byte{bridge.PrefixUnwrapRequest})
	if err != nil {
		return nil, err
	}
	defer it.Close()

	var all []rpcUnwrapTokenRequest
	for it.First(); it.Valid(); it.Next() {
		sub := it.Key()
		if len(sub) < 1+types.HashSize+4 || sub[0] != bridge.PrefixUnwrapRequest {
			continue
		}
		val := it.Value()
		if len(val) == 0 {
			continue
		}
		var txHash types.Hash
		copy(txHash[:], sub[1:1+types.HashSize])
		logIdx := binary.BigEndian.Uint32(sub[1+types.HashSize : 1+types.HashSize+4])
		req := &bridge.UnwrapTokenRequest{
			TransactionHash: txHash,
			LogIndex:        logIdx,
		}
		if err := bridge.ABI().UnpackVariable(req, "unwrapRequest", val); err == nil {
			all = append(all, toRPCUnwrapRequest(req))
		}
	}
	if err := it.Error(); err != nil {
		return nil, err
	}
	// Newest registration height first.
	slices.SortFunc(all, func(a, b rpcUnwrapTokenRequest) int {
		if a.RegistrationMomentumHeight > b.RegistrationMomentumHeight {
			return -1
		}
		if a.RegistrationMomentumHeight < b.RegistrationMomentumHeight {
			return 1
		}
		if a.TransactionHash != b.TransactionHash {
			if a.TransactionHash < b.TransactionHash {
				return -1
			}
			return 1
		}
		if a.LogIndex < b.LogIndex {
			return -1
		}
		if a.LogIndex > b.LogIndex {
			return 1
		}
		return 0
	})
	return all, nil
}

// LegacyGetAllWrapTokenRequests is the pre-LUP-194 embedded.bridge.getAllWrapTokenRequests.
func LegacyGetAllWrapTokenRequests(vctx abi_common.VmContext, pIdx, pSize uint32) (any, error) {
	reqs, err := legacyListWrapTokenRequests(vctx)
	if err != nil {
		return nil, err
	}
	all := make([]rpcWrapTokenRequest, 0, len(reqs))
	for _, r := range reqs {
		all = append(all, toRPCWrapRequest(r))
	}
	page, _ := paginateSlice(all, pIdx, pSize)
	return rpcWrapTokenRequestList{Count: len(all), List: page}, nil
}

// LegacyGetAllWrapTokenRequestsByToAddress is the pre-LUP-194
// embedded.bridge.getAllWrapTokenRequestsByToAddress.
func LegacyGetAllWrapTokenRequestsByToAddress(vctx abi_common.VmContext, toAddr string, pIdx, pSize uint32) (any, error) {
	reqs, err := legacyListWrapTokenRequests(vctx)
	if err != nil {
		return nil, err
	}
	var filtered []rpcWrapTokenRequest
	for _, r := range reqs {
		if r.ToAddress == toAddr {
			filtered = append(filtered, toRPCWrapRequest(r))
		}
	}
	page, _ := paginateSlice(filtered, pIdx, pSize)
	return rpcWrapTokenRequestList{Count: len(filtered), List: page}, nil
}

// LegacyGetAllWrapTokenRequestsByToAddressNetworkClassAndChainId is the
// pre-LUP-194 embedded.bridge.getAllWrapTokenRequestsByToAddressNetworkClassAndChainId.
func LegacyGetAllWrapTokenRequestsByToAddressNetworkClassAndChainId(vctx abi_common.VmContext, toAddr string, netClass, chainID, pIdx, pSize uint32) (any, error) {
	reqs, err := legacyListWrapTokenRequests(vctx)
	if err != nil {
		return nil, err
	}
	var filtered []rpcWrapTokenRequest
	for _, r := range reqs {
		if r.ToAddress == toAddr && r.NetworkClass == netClass && r.ChainId == chainID {
			filtered = append(filtered, toRPCWrapRequest(r))
		}
	}
	page, _ := paginateSlice(filtered, pIdx, pSize)
	return rpcWrapTokenRequestList{Count: len(filtered), List: page}, nil
}

// LegacyGetAllUnsignedWrapTokenRequests is the pre-LUP-194
// embedded.bridge.getAllUnsignedWrapTokenRequests.
func LegacyGetAllUnsignedWrapTokenRequests(vctx abi_common.VmContext, pIdx, pSize uint32) (any, error) {
	reqs, err := legacyListWrapTokenRequests(vctx)
	if err != nil {
		return nil, err
	}
	var unsigned []rpcWrapTokenRequest
	for _, r := range reqs {
		if r.Signature == "" {
			unsigned = append(unsigned, toRPCWrapRequest(r))
		}
	}
	// Mandatory spec/08 §3.2 order: OLDEST-FIRST (ascending CreationMomentumHeight)!
	slices.SortFunc(unsigned, func(a, b rpcWrapTokenRequest) int {
		if a.CreationMomentumHeight < b.CreationMomentumHeight {
			return -1
		}
		if a.CreationMomentumHeight > b.CreationMomentumHeight {
			return 1
		}
		if a.ID < b.ID {
			return -1
		}
		if a.ID > b.ID {
			return 1
		}
		return 0
	})
	page, _ := paginateSlice(unsigned, pIdx, pSize)
	return rpcWrapTokenRequestList{Count: len(unsigned), List: page}, nil
}

// LegacyGetAllUnwrapTokenRequests is the pre-LUP-194
// embedded.bridge.getAllUnwrapTokenRequests.
func LegacyGetAllUnwrapTokenRequests(vctx abi_common.VmContext, pIdx, pSize uint32) (any, error) {
	all, err := legacyListAllUnwrapRequests(vctx)
	if err != nil {
		return nil, err
	}
	page, _ := paginateSlice(all, pIdx, pSize)
	return rpcUnwrapTokenRequestList{Count: len(all), List: page}, nil
}

// LegacyGetAllUnwrapTokenRequestsByToAddress is the pre-LUP-194
// embedded.bridge.getAllUnwrapTokenRequestsByToAddress.
func LegacyGetAllUnwrapTokenRequestsByToAddress(vctx abi_common.VmContext, toAddrStr string, pIdx, pSize uint32) (any, error) {
	if toAddrStr == "" {
		return rpcUnwrapTokenRequestList{Count: 0, List: []rpcUnwrapTokenRequest{}}, nil
	}
	toAddr, parseErr := types.ParseAddress(toAddrStr)
	if parseErr != nil {
		return rpcUnwrapTokenRequestList{Count: 0, List: []rpcUnwrapTokenRequest{}}, nil
	}
	all, err := legacyListAllUnwrapRequests(vctx)
	if err != nil {
		return nil, err
	}
	target := toAddr.String()
	var filtered []rpcUnwrapTokenRequest
	for _, r := range all {
		if r.ToAddress == target {
			filtered = append(filtered, r)
		}
	}
	page, _ := paginateSlice(filtered, pIdx, pSize)
	return rpcUnwrapTokenRequestList{Count: len(filtered), List: page}, nil
}
