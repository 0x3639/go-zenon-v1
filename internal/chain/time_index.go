package chain

import (
	"encoding/binary"
	"errors"
	"fmt"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
)

// Timestamp index sentinel errors.
var (
	ErrTimestampNotMonotonic = errors.New("chain: momentum timestamp decreases below previous height")
)

// TimestampIndex maintains a flat noscan slice mapping momentum height h (1..H)
// to TimestampUnix, enabling O(log H) zero-DB-read binary search for
// GetMomentumBeforeTime (spec/02 §4.3, spec/04 §2.4).
//
// Lock rank: L6 (leaf).
type TimestampIndex struct {
	mu         sync.RWMutex
	timestamps []uint64 // timestamps[0] == 0 sentinel; timestamps[h] == Momentum(h).TimestampUnix
}

// NewTimestampIndex constructs an empty TimestampIndex.
func NewTimestampIndex() *TimestampIndex {
	return &TimestampIndex{
		timestamps: []uint64{0},
	}
}

// NewTimestampIndexWithCap constructs an empty TimestampIndex pre-sized for
// capHeights momentums.
func NewTimestampIndexWithCap(capHeights int) *TimestampIndex {
	if capHeights < 0 {
		capHeights = 0
	}
	ts := make([]uint64, 1, capHeights+1)
	return &TimestampIndex{
		timestamps: ts,
	}
}

// Height returns the highest momentum height currently indexed (0 when empty).
func (t *TimestampIndex) Height() uint64 {
	t.mu.RLock()
	defer t.mu.RUnlock()
	return uint64(len(t.timestamps) - 1)
}

// TimestampAt returns the indexed TimestampUnix at momentum height h (1..Height).
func (t *TimestampIndex) TimestampAt(height uint64) (uint64, bool) {
	t.mu.RLock()
	defer t.mu.RUnlock()
	if height == 0 || height >= uint64(len(t.timestamps)) {
		return 0, false
	}
	return t.timestamps[height], true
}

// Append records tsUnix for the next contiguous momentum height (Height()+1).
// Rejects non-contiguous heights or timestamps strictly smaller than the
// preceding height (preserving the sorted binary-search invariant).
func (t *TimestampIndex) Append(height, tsUnix uint64) error {
	t.mu.Lock()
	defer t.mu.Unlock()

	expected := uint64(len(t.timestamps))
	if height != expected {
		return fmt.Errorf("%w: append height %d, want %d", ErrInvalidHeight, height, expected)
	}
	if height > 1 && tsUnix < t.timestamps[height-1] {
		return fmt.Errorf("%w: height %d ts=%d < prev ts=%d", ErrTimestampNotMonotonic, height, tsUnix, t.timestamps[height-1])
	}
	t.timestamps = append(t.timestamps, tsUnix)
	return nil
}

// TruncateTo discards all indexed heights strictly greater than height.
// No-op when height >= Height().
func (t *TimestampIndex) TruncateTo(height uint64) {
	t.mu.Lock()
	defer t.mu.Unlock()

	cur := uint64(len(t.timestamps) - 1)
	if height >= cur {
		return
	}
	t.timestamps = t.timestamps[:height+1]
}

// Reset clears all indexed momentum timestamps back to height 0.
func (t *TimestampIndex) Reset() {
	t.mu.Lock()
	defer t.mu.Unlock()
	t.timestamps = t.timestamps[:1]
}

// GetHeightBeforeTime performs O(log H) binary search to find the maximum
// momentum height h in [1 .. min(maxHeight, Height())] satisfying strictly
// timestamps[h] < targetUnix (NEVER <=; spec/04 §2.4, spec/09 §3.4).
// Returns (0, false) if no such height exists.
func (t *TimestampIndex) GetHeightBeforeTime(targetUnix uint64, maxHeight uint64) (uint64, bool) {
	t.mu.RLock()
	defer t.mu.RUnlock()

	cur := uint64(len(t.timestamps) - 1)
	if cur == 0 || maxHeight == 0 {
		return 0, false
	}
	hi := maxHeight
	if hi > cur {
		hi = cur
	}

	lo := uint64(1)
	var best uint64
	for lo <= hi {
		mid := lo + (hi-lo)/2
		if t.timestamps[mid] < targetUnix {
			best = mid
			lo = mid + 1
		} else {
			hi = mid - 1
		}
	}
	if best == 0 {
		return 0, false
	}
	return best, true
}

// RebuildFromReader populates t by scanning Momentums 1..frontierHeight from r.
// Each backing Get closer is released immediately on every iteration.
func (t *TimestampIndex) RebuildFromReader(r storage.KVReader, frontierHeight uint64) error {
	if r == nil {
		return storage.ErrClosed
	}
	rebuilt := make([]uint64, 1, frontierHeight+1)
	var key [9]byte
	key[0] = PrefixEntryByHeight
	for h := uint64(1); h <= frontierHeight; h++ {
		binary.BigEndian.PutUint64(key[1:9], h)
		raw, closer, err := r.Get(key[:])
		if err != nil {
			if closer != nil {
				_ = closer.Close()
			}
			return fmt.Errorf("chain: rebuild timestamp index at height %d: %w", h, err)
		}
		m, decErr := nom.DeserializeMomentumProto(raw)
		closeErr := closer.Close()
		if decErr != nil {
			return fmt.Errorf("chain: decode momentum %d: %w", h, decErr)
		}
		if closeErr != nil {
			return closeErr
		}
		if h > 1 && m.TimestampUnix < rebuilt[h-1] {
			return fmt.Errorf("%w: height %d ts=%d < prev ts=%d", ErrTimestampNotMonotonic, h, m.TimestampUnix, rebuilt[h-1])
		}
		rebuilt = append(rebuilt, m.TimestampUnix)
	}

	t.mu.Lock()
	defer t.mu.Unlock()
	t.timestamps = rebuilt
	return nil
}
