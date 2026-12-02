package genesis

import (
	"bytes"
	"compress/gzip"
	_ "embed"
	"fmt"
	"io"
)

//go:embed alphanet_genesis.json.gz
var alphanetGenesisJSONGz []byte

// LoadEmbeddedAlphanetGenesis decompresses and parses the canonical embedded
// Alphanet genesis configuration (spec/04 §3.3, P2-08).
func LoadEmbeddedAlphanetGenesis() (*GenesisConfig, error) {
	gr, err := gzip.NewReader(bytes.NewReader(alphanetGenesisJSONGz))
	if err != nil {
		return nil, fmt.Errorf("genesis: open embedded alphanet gzip: %w", err)
	}
	raw, readErr := io.ReadAll(gr)
	closeErr := gr.Close()
	if readErr != nil {
		return nil, fmt.Errorf("genesis: read embedded alphanet gzip: %w", readErr)
	}
	if closeErr != nil {
		return nil, fmt.Errorf("genesis: close embedded alphanet gzip: %w", closeErr)
	}
	return ParseGenesisJSON(raw)
}
