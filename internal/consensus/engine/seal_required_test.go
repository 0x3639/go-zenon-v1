package engine

import (
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/nom"
)

// LUP-188 / #51 helpers: every nil-able SealVerifier representation must be
// treated as absent so seal-requiring constructors fail closed.

type ptrSeal struct{}

func (*ptrSeal) VerifySeal(*chain.MomentumStore, *nom.Momentum) error { return nil }
func (*ptrSeal) MaxReorgDepth(uint64, uint64) uint64                  { return 0 }

type valueSeal struct{}

func (valueSeal) VerifySeal(*chain.MomentumStore, *nom.Momentum) error { return nil }
func (valueSeal) MaxReorgDepth(uint64, uint64) uint64                  { return 0 }

type funcSeal func() error

func (f funcSeal) VerifySeal(*chain.MomentumStore, *nom.Momentum) error { return f() }
func (funcSeal) MaxReorgDepth(uint64, uint64) uint64                    { return 0 }

type mapSeal map[string]struct{}

func (mapSeal) VerifySeal(*chain.MomentumStore, *nom.Momentum) error { return nil }
func (mapSeal) MaxReorgDepth(uint64, uint64) uint64                  { return 0 }

func TestIsNilSealVerifier(t *testing.T) {
	var typedNilPtr *ptrSeal
	var typedNilFunc funcSeal
	var typedNilMap mapSeal
	var typedNilSwitcher *ConsensusSwitcher
	cases := []struct {
		name string
		v    SealVerifier
		want bool
	}{
		{"untyped nil", nil, true},
		{"typed-nil pointer", typedNilPtr, true},
		{"typed-nil *ConsensusSwitcher", typedNilSwitcher, true},
		{"typed-nil func", typedNilFunc, true},
		{"typed-nil map", typedNilMap, true},
		{"pointer", &ptrSeal{}, false},
		{"value struct", valueSeal{}, false},
		{"func", funcSeal(func() error { return nil }), false},
		{"empty non-nil map", mapSeal{}, false},
	}
	for _, tc := range cases {
		if got := IsNilSealVerifier(tc.v); got != tc.want {
			t.Errorf("%s: IsNilSealVerifier = %v, want %v", tc.name, got, tc.want)
		}
	}
}

func TestResolveSealVerifier(t *testing.T) {
	var typedNil *ptrSeal
	usable := &ptrSeal{}

	if got, err := ResolveSealVerifier(nil, false); !errors.Is(err, ErrSealVerifierRequired) || got != nil {
		t.Fatalf("nil, no opt-out: got (%v, %v), want (nil, ErrSealVerifierRequired)", got, err)
	}
	if got, err := ResolveSealVerifier(typedNil, false); !errors.Is(err, ErrSealVerifierRequired) || got != nil {
		t.Fatalf("typed-nil, no opt-out: got (%v, %v), want (nil, ErrSealVerifierRequired)", got, err)
	}
	if got, err := ResolveSealVerifier(usable, true); !errors.Is(err, ErrSealVerifierConflict) || got != nil {
		t.Fatalf("verifier + opt-out: got (%v, %v), want (nil, ErrSealVerifierConflict)", got, err)
	}
	if got, err := ResolveSealVerifier(nil, true); err != nil || got != nil {
		t.Fatalf("nil, opt-out: got (%v, %v), want (nil, nil)", got, err)
	}
	// A typed-nil verifier with the opt-out must come back as an UNTYPED nil
	// so downstream `!= nil` guards skip it instead of calling its methods.
	if got, err := ResolveSealVerifier(typedNil, true); err != nil || got != nil {
		t.Fatalf("typed-nil, opt-out: got (%#v, %v), want untyped (nil, nil)", got, err)
	}
	if got, err := ResolveSealVerifier(usable, false); err != nil || got != SealVerifier(usable) {
		t.Fatalf("verifier, no opt-out: got (%v, %v), want (%v, nil)", got, err, usable)
	}
}
