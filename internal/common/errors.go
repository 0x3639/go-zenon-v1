package common

import "errors"

// Built-in JSON-RPC 2.0 and Zenon server error codes.
const (
	ErrCodeParseError       = -32700
	ErrCodeInvalidRequest   = -32600
	ErrCodeMethodNotFound   = -32601
	ErrCodeInvalidParams    = -32602
	ErrCodeDefault          = -32000
	ErrCodeResponseTooLarge = -32003
	ErrCodeLimitExceeded    = -32005
)

// CodedError is an error carrying a numeric JSON-RPC 2.0 error code.
// Defining CodedError in Layer 0 breaks the legacy common <-> rpc dependency cycle.
type CodedError interface {
	error
	Code() int
}

// ErrorWCode is an immutable error carrying a JSON-RPC 2.0 error code and
// optional detail context. Calling AddDetail returns a fresh instance without
// mutating the receiver, making shared sentinels safe for concurrent use.
type ErrorWCode struct {
	code    int
	message string
	detail  string
	cause   error
}

// Standard built-in immutable JSON-RPC 2.0 error sentinels.
var (
	ErrParseError       = NewErrorWCode(ErrCodeParseError, "parse error")
	ErrInvalidRequest   = NewErrorWCode(ErrCodeInvalidRequest, "invalid request")
	ErrMethodNotFound   = NewErrorWCode(ErrCodeMethodNotFound, "method not found")
	ErrInvalidParams    = NewErrorWCode(ErrCodeInvalidParams, "invalid params")
	ErrServerDefault    = NewErrorWCode(ErrCodeDefault, "server error")
	ErrResponseTooLarge = NewErrorWCode(ErrCodeResponseTooLarge, "response too large")
	ErrLimitExceeded    = NewErrorWCode(ErrCodeLimitExceeded, "limit exceeded")
)

// NewErrorWCode constructs an immutable ErrorWCode. If code == 0, it defaults
// to ErrCodeDefault (-32000).
func NewErrorWCode(code int, message string) *ErrorWCode {
	if code == 0 {
		code = ErrCodeDefault
	}
	return &ErrorWCode{
		code:    code,
		message: message,
	}
}

// NewDefaultError constructs an immutable ErrorWCode with ErrCodeDefault (-32000).
func NewDefaultError(message string) *ErrorWCode {
	return &ErrorWCode{
		code:    ErrCodeDefault,
		message: message,
	}
}

// Code returns the JSON-RPC 2.0 error code, defaulting to ErrCodeDefault (-32000).
func (e *ErrorWCode) Code() int {
	if e == nil || e.code == 0 {
		return ErrCodeDefault
	}
	return e.code
}

// Message returns the base message without appended detail.
func (e *ErrorWCode) Message() string {
	if e == nil {
		return ""
	}
	return e.message
}

// Detail returns the detail suffix attached via AddDetail, if any.
func (e *ErrorWCode) Detail() string {
	if e == nil {
		return ""
	}
	return e.detail
}

// Error implements the error interface.
func (e *ErrorWCode) Error() string {
	if e == nil {
		return ""
	}
	if e.detail == "" {
		return e.message
	}
	if e.message == "" {
		return e.detail
	}
	return e.message + ": " + e.detail
}

// Unwrap returns the base ErrorWCode from which e was derived via AddDetail,
// allowing errors.Is(derived, base) to match.
func (e *ErrorWCode) Unwrap() error {
	if e == nil {
		return nil
	}
	return e.cause
}

// AddDetail returns a fresh *ErrorWCode with detail attached, preserving the
// error code and base cause chain without mutating e.
func (e *ErrorWCode) AddDetail(detail string) *ErrorWCode {
	if e == nil {
		return &ErrorWCode{
			code:    ErrCodeDefault,
			message: detail,
		}
	}
	code := e.code
	if code == 0 {
		code = ErrCodeDefault
	}
	if detail == "" {
		return &ErrorWCode{
			code:    code,
			message: e.message,
			detail:  e.detail,
			cause:   e,
		}
	}
	nextDetail := detail
	if e.detail != "" {
		nextDetail = e.detail + ": " + detail
	}
	return &ErrorWCode{
		code:    code,
		message: e.message,
		detail:  nextDetail,
		cause:   e,
	}
}

// ErrorCode extracts the JSON-RPC error code from err if it (or any wrapped
// error) implements CodedError. Returns 0 for nil and ErrCodeDefault (-32000)
// for non-nil uncoded errors.
func ErrorCode(err error) int {
	if err == nil {
		return 0
	}
	var ce CodedError
	if errors.As(err, &ce) {
		return ce.Code()
	}
	return ErrCodeDefault
}
