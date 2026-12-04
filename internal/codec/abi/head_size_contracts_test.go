package abi_test

import (
	"bytes"
	"reflect"
	"sort"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/accelerator"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/htlc"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/liquidity"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/ptlc"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/sentinel"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/stake"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/swap"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/token"
)

// legacyHeadSize is the pre-LUP-143 unchecked sum, recomputed from the
// exported Type fields.
func legacyHeadSize(args abi.Arguments) int {
	total := 0
	for _, a := range args {
		if a.Type.T == abi.ArrayTy {
			total += a.Type.Size * 32
		} else {
			total += 32
		}
	}
	return total
}

func zeroValues(args abi.Arguments) []any {
	vals := make([]any, len(args))
	for i, a := range args {
		vals[i] = reflect.Zero(a.Type.GoType()).Interface()
	}
	return vals
}

// TestABIHeadSizeEmbeddedContractsUnchanged checks that the LUP-143 (#11)
// head-size checks leave every real embedded-contract ABI exactly as before:
// all schemas still parse, headSize equals the old unchecked sum, and each
// method/variable still packs, unpacks and re-packs byte-identically with no
// trailing bytes.
func TestABIHeadSizeEmbeddedContractsUnchanged(t *testing.T) {
	t.Parallel()

	contracts := map[string]func() abi.ABI{
		"common":      abi_common.CommonABI,
		"accelerator": accelerator.ABI,
		"bridge":      bridge.ABI,
		"htlc":        htlc.ABI,
		"liquidity":   liquidity.ABI,
		"pillar":      pillar.ABI,
		"plasma":      plasma.ABI,
		"ptlc":        ptlc.ABI,
		"sentinel":    sentinel.ABI,
		"spork":       spork.ABI,
		"stake":       stake.ABI,
		"swap":        swap.ABI,
		"token":       token.ABI,
	}

	checkArgs := func(t *testing.T, where string, args abi.Arguments) {
		t.Helper()
		got, err := abi.HeadSize(args)
		if err != nil {
			t.Fatalf("%s: headSize: %v", where, err)
		}
		if want := legacyHeadSize(args); got != want {
			t.Fatalf("%s: headSize = %d, legacy sum %d", where, got, want)
		}
		if len(args) == 0 {
			return
		}
		packed, err := args.Pack(zeroValues(args)...)
		if err != nil {
			t.Fatalf("%s: Pack(zero values): %v", where, err)
		}
		if len(packed) < got {
			t.Fatalf("%s: packed %d bytes, shorter than %d-byte head", where, len(packed), got)
		}
		vals, err := args.UnpackValues(packed)
		if err != nil {
			t.Fatalf("%s: UnpackValues: %v", where, err)
		}
		repacked, err := args.Pack(vals...)
		if err != nil {
			t.Fatalf("%s: re-Pack: %v", where, err)
		}
		if !bytes.Equal(packed, repacked) {
			t.Fatalf("%s: re-pack differs:\n%x\n%x", where, packed, repacked)
		}
	}

	parsedAny := 0
	for name, load := range contracts {
		parsed := load()
		if len(parsed.Methods)+len(parsed.Variables) == 0 {
			t.Fatalf("%s: ABI is empty (static schema failed to parse?)", name)
		}
		parsedAny++

		methodNames := make([]string, 0, len(parsed.Methods))
		for n := range parsed.Methods {
			methodNames = append(methodNames, n)
		}
		sort.Strings(methodNames)
		for _, mn := range methodNames {
			m := parsed.Methods[mn]
			where := name + "." + mn
			checkArgs(t, where, m.Inputs)

			call, err := parsed.PackMethod(mn, zeroValues(m.Inputs)...)
			if err != nil {
				t.Fatalf("%s: PackMethod: %v", where, err)
			}
			trailing, err := abi.HasTrailingBytes(&m, call)
			if err != nil || trailing {
				t.Fatalf("%s: HasTrailingBytes = %v, %v", where, trailing, err)
			}
		}
		for vn, v := range parsed.Variables {
			checkArgs(t, name+"/var "+vn, v.Inputs)
		}
	}
	if parsedAny != len(contracts) {
		t.Fatalf("checked %d of %d contract ABIs", parsedAny, len(contracts))
	}
}
