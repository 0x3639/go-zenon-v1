package common

import (
	"errors"
	"fmt"
	"sync"
	"testing"
)

var _ CodedError = (*ErrorWCode)(nil)

func TestErrorWCodeCodesAndImmutability(t *testing.T) {
	t.Parallel()

	builtIns := []struct {
		err      *ErrorWCode
		wantCode int
	}{
		{ErrParseError, -32700},
		{ErrInvalidRequest, -32600},
		{ErrMethodNotFound, -32601},
		{ErrInvalidParams, -32602},
		{ErrResponseTooLarge, -32003},
		{ErrLimitExceeded, -32005},
		{ErrServerDefault, -32000},
	}
	for _, tc := range builtIns {
		if tc.err.Code() != tc.wantCode {
			t.Fatalf("%q Code() = %d, want %d", tc.err.Error(), tc.err.Code(), tc.wantCode)
		}
		if ErrorCode(tc.err) != tc.wantCode {
			t.Fatalf("ErrorCode(%q) = %d, want %d", tc.err.Error(), ErrorCode(tc.err), tc.wantCode)
		}
	}

	// Default code -32000 for NewDefaultError, zero code, and bare struct.
	if got := NewDefaultError("boom").Code(); got != ErrCodeDefault {
		t.Fatalf("NewDefaultError Code() = %d, want %d", got, ErrCodeDefault)
	}
	if got := NewErrorWCode(0, "zero").Code(); got != ErrCodeDefault {
		t.Fatalf("NewErrorWCode(0) Code() = %d, want %d", got, ErrCodeDefault)
	}
	if got := (&ErrorWCode{}).Code(); got != ErrCodeDefault {
		t.Fatalf("(&ErrorWCode{}).Code() = %d, want %d", got, ErrCodeDefault)
	}

	// AddDetail must return a fresh instance without mutating base.
	base := NewErrorWCode(ErrCodeInvalidParams, "invalid arguments")
	d1 := base.AddDetail("amount negative")
	d2 := d1.AddDetail("field=amount")
	dEmpty := base.AddDetail("")

	if d1 == base || d2 == d1 || dEmpty == base {
		t.Fatalf("AddDetail returned aliased pointer")
	}
	if base.Error() != "invalid arguments" || base.Message() != "invalid arguments" || base.Detail() != "" {
		t.Fatalf("base was mutated: err=%q msg=%q detail=%q", base.Error(), base.Message(), base.Detail())
	}
	emptyMsg := NewDefaultError("").AddDetail("only detail")
	if emptyMsg.Error() != "only detail" {
		t.Fatalf("emptyMsg.Error() = %q, want \"only detail\"", emptyMsg.Error())
	}
	if d1.Error() != "invalid arguments: amount negative" || d1.Code() != ErrCodeInvalidParams {
		t.Fatalf("d1 = (%q, %d)", d1.Error(), d1.Code())
	}
	if d2.Error() != "invalid arguments: amount negative: field=amount" || d2.Code() != ErrCodeInvalidParams {
		t.Fatalf("d2 = (%q, %d)", d2.Error(), d2.Code())
	}
	if dEmpty.Error() != "invalid arguments" {
		t.Fatalf("dEmpty.Error() = %q, want \"invalid arguments\"", dEmpty.Error())
	}

	// Unwrap / errors.Is / errors.As support.
	if !errors.Is(d1, base) {
		t.Fatalf("errors.Is(d1, base) = false")
	}
	if !errors.Is(d2, d1) || !errors.Is(d2, base) {
		t.Fatalf("errors.Is(d2, ...) failed")
	}
	if errors.Is(base, d1) {
		t.Fatalf("errors.Is(base, d1) should be false")
	}
	wrapped := fmt.Errorf("rpc call: %w", d2)
	if ErrorCode(wrapped) != ErrCodeInvalidParams {
		t.Fatalf("ErrorCode(wrapped) = %d, want %d", ErrorCode(wrapped), ErrCodeInvalidParams)
	}
	if ErrorCode(errors.New("plain")) != ErrCodeDefault {
		t.Fatalf("ErrorCode(plain) != ErrCodeDefault")
	}
	if ErrorCode(nil) != 0 {
		t.Fatalf("ErrorCode(nil) != 0")
	}

	// Nil receiver safety.
	var nilErr *ErrorWCode
	if nilErr.Code() != ErrCodeDefault || nilErr.Error() != "" || nilErr.Message() != "" || nilErr.Detail() != "" || nilErr.Unwrap() != nil {
		t.Fatalf("nil receiver methods returned unexpected values")
	}
	fromNil := nilErr.AddDetail("detached")
	if fromNil.Code() != ErrCodeDefault || fromNil.Error() != "detached" {
		t.Fatalf("nil.AddDetail = (%d, %q)", fromNil.Code(), fromNil.Error())
	}
}

func TestErrorWCodeConcurrentAddDetail(t *testing.T) {
	t.Parallel()

	base := NewErrorWCode(ErrCodeLimitExceeded, "rate limit")
	var wg sync.WaitGroup
	for i := 0; i < 64; i++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			detail := fmt.Sprintf("worker-%d", id)
			derived := base.AddDetail(detail)
			if derived.Code() != ErrCodeLimitExceeded {
				t.Errorf("code = %d", derived.Code())
			}
			want := "rate limit: " + detail
			if derived.Error() != want {
				t.Errorf("error = %q, want %q", derived.Error(), want)
			}
			if !errors.Is(derived, base) {
				t.Errorf("errors.Is(derived, base) = false")
			}
		}(i)
	}
	wg.Wait()

	if base.Error() != "rate limit" || base.Detail() != "" {
		t.Fatalf("base mutated under concurrency: %q", base.Error())
	}
}
