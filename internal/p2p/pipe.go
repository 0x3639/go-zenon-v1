package p2p

import (
	"sync"
	"time"
)

// MsgPipeRW is one endpoint of an in-memory synchronous MsgReadWriter pair.
// Useful for deterministic transport-independent protocol tests.
type MsgPipeRW struct {
	w       chan<- Msg
	r       <-chan Msg
	closing chan struct{}
	closed  *bool
	mu      *sync.Mutex
}

// MsgPipe creates a connected pair of in-memory MsgPipeRW endpoints.
// Writes copy the message payload and block until the peer reads or either side closes.
func MsgPipe() (*MsgPipeRW, *MsgPipeRW) {
	c1 := make(chan Msg)
	c2 := make(chan Msg)
	closing := make(chan struct{})
	closed := new(bool)
	mu := new(sync.Mutex)

	a := &MsgPipeRW{w: c1, r: c2, closing: closing, closed: closed, mu: mu}
	b := &MsgPipeRW{w: c2, r: c1, closing: closing, closed: closed, mu: mu}
	return a, b
}

// WriteMsg sends msg to the opposite endpoint.
func (p *MsgPipeRW) WriteMsg(msg Msg) error {
	if uint64(len(msg.Payload)) > uint64(MaxMsgSize) {
		return ErrMsgTooLarge
	}
	payloadCopy := make([]byte, len(msg.Payload))
	copy(payloadCopy, msg.Payload)
	out := Msg{
		Code:       msg.Code,
		Size:       uint32(len(payloadCopy)),
		Payload:    payloadCopy,
		ReceivedAt: time.Now().UTC(),
	}
	select {
	case p.w <- out:
		return nil
	case <-p.closing:
		return ErrPipeClosed
	}
}

// ReadMsg reads the next message sent by the opposite endpoint.
func (p *MsgPipeRW) ReadMsg() (Msg, error) {
	select {
	case msg := <-p.r:
		return msg, nil
	case <-p.closing:
		return Msg{}, ErrPipeClosed
	}
}

// Close closes both ends of the pipe and unblocks any pending ReadMsg/WriteMsg calls.
func (p *MsgPipeRW) Close() error {
	p.mu.Lock()
	if !*p.closed {
		*p.closed = true
		close(p.closing)
	}
	p.mu.Unlock()
	return nil
}
