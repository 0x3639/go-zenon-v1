package protocol

import (
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// ReorgStageMemBytes bounds how many bytes of a staged reorg candidate a sync
// session keeps in RAM. Blocks beyond it spill to a temporary file (LUP-185).
const ReorgStageMemBytes = 8 * 1024 * 1024

// MaxReorgStageFileBytes bounds total bytes written to a temporary reorg stage
// spill file (4 GiB) so an unverified pre-anchor candidate cannot exhaust disk.
const MaxReorgStageFileBytes int64 = 4 << 30

// maxInMemStageMeta caps how many stagedBlock descriptors stay in s.blocks
// before further spilled blocks are written as self-describing sequential FIFO
// records on disk (keeping RAM O(1) even across multi-million-block streams).
const maxInMemStageMeta = 4096

// seqRecordHdrSize is [8B height][8B bytes][32B hash][64B deliverer][8B rlpLen].
const seqRecordHdrSize = 8 + 8 + 32 + 64 + 8

// ErrReorgStageSpillCapExceeded reports that a staged candidate exceeded MaxReorgStageFileBytes.
var ErrReorgStageSpillCapExceeded = errors.New("protocol: reorg stage spill file cap exceeded")

// maxStagedReorgBlocks bounds a staged reorg candidate. A side chain may roll
// back at most MaxSideChainRollback canonical blocks, so it surpasses the
// local frontier after at most one more block.
const maxStagedReorgBlocks = int(MaxSideChainRollback) + 1

// reorgStageFilePattern names the temporary files reorg candidates spill to.
const reorgStageFilePattern = "zenon-reorg-stage-*.rlp"

// readyBlock is a block taken from the block cache for import.
type readyBlock struct {
	hash types.Hash
	// height is the height the session origin's header chain queued hash at.
	height uint64
	dm     *nom.DetailedMomentum
	bytes  int64 // block cache size estimate
	// deliverer is the peer that delivered dm in reply to a request for hash
	// (cachedBlock.origin). An import failure of dm that its hash does not
	// decide is held against this peer, not the session origin (LUP-184). A
	// block retained across an import deferral goes back into the block cache
	// under the same peer (LUP-193).
	deliverer p2p.NodeID
}

// stagedBlock is a readyBlock held by a reorgStage. Spilling moves only dm to
// the stage file: hash, height, bytes and deliverer stay in RAM, so a block
// read back by take is still attributed to the peer that delivered it.
type stagedBlock struct {
	readyBlock       // dm is nil while the block is spilled
	off, n     int64 // location of the spilled RLP encoding in the stage file
}

// reorgStage holds the leading blocks of a side-chain reorg candidate that do
// not yet surpass the local frontier, so the block cache can drain while the
// rest of the candidate downloads. ReorgManager only accepts a side chain whose
// tail is above the frontier, so submitting this prefix alone would fail with
// ErrBatchInconclusive and drop an honest origin (LUP-185).
//
// At most memCap bytes stay in RAM. Blocks past memCap spill to a temporary
// file in dir; once maxInMemStageMeta descriptors are queued, overflow records
// spill sequentially with their 120-byte metadata header so RAM stays O(1).
//
// A reorgStage belongs to one SynchroniseWith call and is not safe for
// concurrent use.
type reorgStage struct {
	dir        string // "" means os.TempDir()
	memCap     int64
	fileCap    int64
	blocks     []stagedBlock
	readIdx    int // index of first unread block in blocks (advanced by takeChunk)
	memBytes   int64
	file       *os.File
	fileEnd    int64
	seqStart   int64 // byte offset where sequential self-describing records start
	seqReadOff int64 // current read cursor inside sequential records
	seqCount   int   // unread sequential records on disk
	lastH      uint64
}

func newReorgStage(dir string) *reorgStage {
	return &reorgStage{dir: dir, memCap: ReorgStageMemBytes, fileCap: MaxReorgStageFileBytes}
}

func (s *reorgStage) len() int { return (len(s.blocks) - s.readIdx) + s.seqCount }

func (s *reorgStage) lastHeight() uint64 {
	if s.len() == 0 {
		return 0
	}
	return s.lastH
}

func (s *reorgStage) ensureFile(addBytes int64) error {
	fileCap := s.fileCap
	if fileCap <= 0 {
		fileCap = MaxReorgStageFileBytes
	}
	if addBytes > fileCap-s.fileEnd {
		return ErrReorgStageSpillCapExceeded
	}
	if s.file == nil {
		f, err := os.CreateTemp(s.dir, reorgStageFilePattern)
		if err != nil {
			return fmt.Errorf("create reorg stage file: %w", err)
		}
		s.file = f
		s.fileEnd = 0
	}
	return nil
}

// add appends rb to the stage. It spills rb to the stage file when keeping it
// in RAM would exceed memCap, and switches to 0-RAM-per-block sequential disk
// records once maxInMemStageMeta descriptors are already queued.
func (s *reorgStage) add(rb readyBlock) error {
	inMemCount := len(s.blocks) - s.readIdx
	if s.seqCount == 0 && inMemCount < maxInMemStageMeta && rb.bytes <= s.memCap-s.memBytes {
		s.blocks = append(s.blocks, stagedBlock{readyBlock: rb})
		s.memBytes += rb.bytes
		s.lastH = rb.height
		return nil
	}
	enc, err := rb.dm.EncodeRLP()
	if err != nil {
		return fmt.Errorf("encode staged momentum %s: %w", rb.hash, err)
	}
	if s.seqCount == 0 && inMemCount < maxInMemStageMeta {
		if err := s.ensureFile(int64(len(enc))); err != nil {
			return err
		}
		if _, err := s.file.WriteAt(enc, s.fileEnd); err != nil {
			return fmt.Errorf("spill staged momentum %s: %w", rb.hash, err)
		}
		spilled := rb
		spilled.dm = nil
		s.blocks = append(s.blocks, stagedBlock{readyBlock: spilled, off: s.fileEnd, n: int64(len(enc))})
		s.fileEnd += int64(len(enc))
		s.lastH = rb.height
		return nil
	}

	// Sequential O(1)-RAM overflow record on disk.
	recBytes := int64(seqRecordHdrSize + len(enc))
	if err := s.ensureFile(recBytes); err != nil {
		return err
	}
	if s.seqCount == 0 && s.seqStart == 0 && s.seqReadOff == 0 {
		s.seqStart = s.fileEnd
		s.seqReadOff = s.fileEnd
	}
	var hdr [seqRecordHdrSize]byte
	binary.BigEndian.PutUint64(hdr[0:8], rb.height)
	binary.BigEndian.PutUint64(hdr[8:16], uint64(rb.bytes))
	copy(hdr[16:48], rb.hash[:])
	copy(hdr[48:112], rb.deliverer[:])
	binary.BigEndian.PutUint64(hdr[112:120], uint64(len(enc)))
	if _, err := s.file.WriteAt(hdr[:], s.fileEnd); err != nil {
		return fmt.Errorf("spill sequential header %s: %w", rb.hash, err)
	}
	if _, err := s.file.WriteAt(enc, s.fileEnd+seqRecordHdrSize); err != nil {
		return fmt.Errorf("spill sequential momentum %s: %w", rb.hash, err)
	}
	s.fileEnd += recBytes
	s.seqCount++
	s.lastH = rb.height
	return nil
}

func (s *reorgStage) materialize(sb stagedBlock) (readyBlock, error) {
	rb := sb.readyBlock
	if rb.dm == nil {
		buf := make([]byte, sb.n)
		if _, err := s.file.ReadAt(buf, sb.off); err != nil {
			return readyBlock{}, fmt.Errorf("read staged momentum %s: %w", rb.hash, err)
		}
		dm, err := nom.DecodeDetailedMomentumRLP(buf)
		if err != nil {
			return readyBlock{}, fmt.Errorf("decode staged momentum %s: %w", rb.hash, err)
		}
		if dm.Momentum == nil || dm.Momentum.Hash != rb.hash {
			return readyBlock{}, fmt.Errorf("staged momentum %s read back with a different hash", rb.hash)
		}
		rb.dm = dm
	}
	return rb, nil
}

func (s *reorgStage) readSeqAt(off int64) (readyBlock, int64, error) {
	var hdr [seqRecordHdrSize]byte
	if _, err := s.file.ReadAt(hdr[:], off); err != nil {
		return readyBlock{}, 0, fmt.Errorf("read sequential stage header: %w", err)
	}
	var rb readyBlock
	rb.height = binary.BigEndian.Uint64(hdr[0:8])
	rb.bytes = int64(binary.BigEndian.Uint64(hdr[8:16]))
	copy(rb.hash[:], hdr[16:48])
	copy(rb.deliverer[:], hdr[48:112])
	rlpLen := int64(binary.BigEndian.Uint64(hdr[112:120]))
	if rlpLen < 0 || off+seqRecordHdrSize+rlpLen > s.fileEnd {
		return readyBlock{}, 0, fmt.Errorf("corrupt sequential stage record length %d", rlpLen)
	}
	buf := make([]byte, rlpLen)
	if _, err := s.file.ReadAt(buf, off+seqRecordHdrSize); err != nil {
		return readyBlock{}, 0, fmt.Errorf("read sequential staged momentum %s: %w", rb.hash, err)
	}
	dm, err := nom.DecodeDetailedMomentumRLP(buf)
	if err != nil {
		return readyBlock{}, 0, fmt.Errorf("decode sequential staged momentum %s: %w", rb.hash, err)
	}
	if dm.Momentum == nil || dm.Momentum.Hash != rb.hash {
		return readyBlock{}, 0, fmt.Errorf("sequential staged momentum %s read back with a different hash", rb.hash)
	}
	rb.dm = dm
	return rb, off + seqRecordHdrSize + rlpLen, nil
}

// take returns the staged blocks in order, reading spilled blocks back from the
// stage file. Every block keeps the deliverer it was added with, spilled or
// not. It leaves the stage as it is; the caller resets it.
func (s *reorgStage) take() ([]readyBlock, error) {
	unread := s.blocks[s.readIdx:]
	out := make([]readyBlock, 0, len(unread)+s.seqCount)
	for _, sb := range unread {
		rb, err := s.materialize(sb)
		if err != nil {
			return nil, err
		}
		out = append(out, rb)
	}
	off := s.seqReadOff
	for range s.seqCount {
		rb, nextOff, err := s.readSeqAt(off)
		if err != nil {
			return nil, err
		}
		off = nextOff
		out = append(out, rb)
	}
	return out, nil
}

// takeChunk consumes and returns up to maxBlocks unread staged blocks in FIFO
// order, freeing in-memory block references as each chunk is consumed so large
// disk-spilled pre-SunsetAnchor chains stream in O(1) RAM (DEEZ-B11, M-1).
func (s *reorgStage) takeChunk(maxBlocks int) ([]readyBlock, error) {
	if maxBlocks <= 0 || s.len() == 0 {
		return nil, nil
	}
	want := min(maxBlocks, s.len())
	out := make([]readyBlock, 0, want)
	for len(out) < want && s.readIdx < len(s.blocks) {
		sb := s.blocks[s.readIdx]
		rb, err := s.materialize(sb)
		if err != nil {
			return nil, err
		}
		if sb.readyBlock.dm != nil {
			s.memBytes -= sb.readyBlock.bytes
			if s.memBytes < 0 {
				s.memBytes = 0
			}
		}
		s.blocks[s.readIdx] = stagedBlock{}
		s.readIdx++
		out = append(out, rb)
	}
	if s.readIdx >= len(s.blocks) && len(s.blocks) > 0 {
		s.blocks = s.blocks[:0]
		s.readIdx = 0
	}
	for len(out) < want && s.seqCount > 0 {
		rb, nextOff, err := s.readSeqAt(s.seqReadOff)
		if err != nil {
			return nil, err
		}
		s.seqReadOff = nextOff
		s.seqCount--
		out = append(out, rb)
	}
	return out, nil
}

// reset empties the stage and closes and removes its file. It is idempotent.
func (s *reorgStage) reset() error {
	clear(s.blocks)
	s.blocks = s.blocks[:0]
	s.readIdx = 0
	s.memBytes = 0
	s.seqStart = 0
	s.seqReadOff = 0
	s.seqCount = 0
	s.lastH = 0
	if s.file == nil {
		return nil
	}
	name := s.file.Name()
	errClose := s.file.Close()
	s.file = nil
	s.fileEnd = 0
	if err := os.Remove(name); err != nil && !errors.Is(err, os.ErrNotExist) {
		return errors.Join(errClose, err)
	}
	return errClose
}

// removeStaleReorgStageFiles deletes the stage files a crashed run left in dir.
func removeStaleReorgStageFiles(dir string) error {
	entries, err := os.ReadDir(dir)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil
		}
		return err
	}
	prefix, suffix, _ := strings.Cut(reorgStageFilePattern, "*")
	var errs []error
	for _, e := range entries {
		name := e.Name()
		if !e.Type().IsRegular() || !strings.HasPrefix(name, prefix) || !strings.HasSuffix(name, suffix) {
			continue
		}
		if err := os.Remove(filepath.Join(dir, name)); err != nil && !errors.Is(err, os.ErrNotExist) {
			errs = append(errs, err)
		}
	}
	return errors.Join(errs...)
}
