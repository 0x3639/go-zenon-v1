package protocol

import (
	"context"
	"errors"
	"fmt"
	"io"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// lup226SliceErr is a value-type, non-comparable error (slice kind).
type lup226SliceErr []error

func (e lup226SliceErr) Error() string   { return fmt.Sprintf("lup226 slice error (%d)", len(e)) }
func (e lup226SliceErr) Unwrap() []error { return []error(e) }

// lup226IfaceFieldErr reports Comparable()==true via reflect, but hashing it
// panics when inner holds a non-comparable value.
type lup226IfaceFieldErr struct{ inner error }

func (e lup226IfaceFieldErr) Error() string { return "lup226 iface field error" }
func (e lup226IfaceFieldErr) Unwrap() error { return e.inner }

// TestIsValidationRejectionNonComparableErrorsLUP226 covers the production
// caller of vmerr.IsValidationError (Issue #75, LUP-226): classifying a
// non-comparable error must not panic, and must keep the same verdict.
func TestIsValidationRejectionNonComparableErrorsLUP226(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name string
		err  error
		want bool
	}{
		{"slice verdict", lup226SliceErr{io.EOF, vmerr.ErrABHashInvalid}, true},
		{"slice non-verdict", lup226SliceErr{io.EOF}, false},
		{"iface-field trap verdict", lup226IfaceFieldErr{inner: lup226SliceErr{vmerr.ErrMSignatureInvalid}}, true},
		{"iface-field trap non-verdict", lup226IfaceFieldErr{inner: lup226SliceErr{io.EOF}}, false},
		{"body-delivery wraps non-comparable non-verdict", vmerr.UncommittedBodyError(lup226SliceErr{io.EOF}), true},
		{"slice verdict + internal", lup226SliceErr{vmerr.ErrABHashInvalid, vmerr.ErrVerifierInternal}, false},
		{"slice verdict + context canceled", lup226SliceErr{vmerr.ErrABHashInvalid, context.Canceled}, false},
		{"slice batch non-contiguous", lup226SliceErr{ErrBatchNonContiguous}, true},
		{"joined non-comparable verdict", errors.Join(io.EOF, lup226SliceErr{vmerr.ErrMHashInvalid}), true},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			defer func() {
				if r := recover(); r != nil {
					t.Fatalf("isValidationRejection(%T) panicked: %v", tc.err, r)
				}
			}()
			if got := isValidationRejection(tc.err); got != tc.want {
				t.Fatalf("isValidationRejection(%T) = %v, want %v", tc.err, got, tc.want)
			}
		})
	}
}

func TestPQ05_BlacklistAndAttribution_StateRootAndV2WitnessTamper(t *testing.T) {
	t.Parallel()

	mV3 := &nom.Momentum{
		Version:         3,
		ChainIdentifier: 1,
		Height:          10,
		TimestampUnix:   1_700_000_100,
		StateRoot:       types.Hash{0: 0xaa},
	}
	mV3.Hash = mV3.ComputeHash()

	sessionPeer := p2p.NodeID{0: 0x11}
	delivererPeer := p2p.NodeID{0: 0x22}
	attr := BatchAttribution{
		Session:    sessionPeer,
		Deliverers: []p2p.NodeID{delivererPeer},
	}
	batch := []*nom.DetailedMomentum{{Momentum: mV3}}

	// L-4: Empty-content Momentum v3 ErrMStateRootMismatch is hash-committed -> blacklisted & blames Session!
	if !shouldBlacklistMomentumHash(mV3, vmerr.ErrMStateRootMismatch) {
		t.Fatal("expected empty-content v3 ErrMStateRootMismatch to blacklist momentum hash")
	}
	if got := attr.culprit(batch, 0, vmerr.ErrMStateRootMismatch); got != sessionPeer {
		t.Fatalf("empty-content ErrMStateRootMismatch culprit = %x, want sessionPeer %x", got[:4], sessionPeer[:4])
	}

	// Non-empty-content ErrMStateRootMismatch AND H-1 v2 witness-tampered ErrMFusionPriceMismatch
	// are wrapped in UncommittedBodyError -> NEVER blacklisted & blames Deliverer!
	for _, bodyErr := range []error{
		vmerr.UncommittedBodyError(vmerr.ErrMStateRootMismatch),
		vmerr.UncommittedBodyError(vmerr.ErrMFusionPriceMismatch),
		vmerr.UncommittedBodyError(vmerr.ErrMWorkPriceMismatch),
		vmerr.UncommittedBodyError(vmerr.ErrMBlockPriceTooSmall),
	} {
		if shouldBlacklistMomentumHash(mV3, bodyErr) {
			t.Fatalf("H-1 regression: body-delivery error %v blacklisted canonical momentum hash!", bodyErr)
		}
		if got := attr.culprit(batch, 0, bodyErr); got != delivererPeer {
			t.Fatalf("H-1 regression: body-delivery error %v blamed %x, want deliverer %x",
				bodyErr, got[:4], delivererPeer[:4])
		}
	}
}
