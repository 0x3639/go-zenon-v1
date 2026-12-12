package tlspq

import (
	lp2pcrypto "github.com/libp2p/go-libp2p/core/crypto"
	"github.com/libp2p/go-libp2p/core/peer"
)

// BuildAuthFrameForTest exposes buildAuthFrame for whitebox mutant/tamper tests.
func (t *Transport) BuildAuthFrameForTest(role byte, exporter32 []byte) ([]byte, error) {
	return t.buildAuthFrame(role, exporter32)
}

// VerifyAuthFrameForTest exposes verifyAuthFrame for whitebox mutant/tamper tests.
func (t *Transport) VerifyAuthFrameForTest(expectedRole byte, exporter32, frame []byte) (lp2pcrypto.PubKey, peer.ID, error) {
	pub, _, pid, err := t.verifyAuthFrame(expectedRole, exporter32, frame)
	return pub, pid, err
}
