package smt

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math/rand/v2"
	"sync"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/pebble"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

type naiveLeaf struct {
	path  types.Hash
	value []byte
}

// naiveUncompressedRoot computes the exact depth-256 smt-v1 Merkle root directly
// from the mathematical specification without any storage path compression, serving
// as an independent differential oracle across all tests.
func naiveUncompressedRoot(live map[string][]byte) types.Hash {
	if len(live) == 0 {
		return EmptyHash
	}
	leaves := make([]naiveLeaf, 0, len(live))
	for k, v := range live {
		if !IsSMTV1CommittedKey([]byte(k)) {
			continue
		}
		vc := make([]byte, len(v))
		copy(vc, v)
		leaves = append(leaves, naiveLeaf{
			path:  LeafPath([]byte(k)),
			value: vc,
		})
	}
	if len(leaves) == 0 {
		return EmptyHash
	}
	return naiveSubtreeHash(0, leaves)
}

func naiveSubtreeHash(depth int, leaves []naiveLeaf) types.Hash {
	if len(leaves) == 0 {
		return EmptyHash
	}
	if depth == TreeDepth {
		if len(leaves) != 1 {
			panic("duplicate 256-bit path in naiveSubtreeHash")
		}
		return LeafHash(leaves[0].path, leaves[0].value)
	}
	var left, right []naiveLeaf
	for _, lf := range leaves {
		if PathBit(lf.path, depth) == 0 {
			left = append(left, lf)
		} else {
			right = append(right, lf)
		}
	}
	lh := naiveSubtreeHash(depth+1, left)
	rh := naiveSubtreeHash(depth+1, right)
	return InternalHash(lh, rh)
}

func makeCommittedAcctKey(addrByte byte, idx uint32, sub byte) []byte {
	k := make([]byte, 22+4)
	k[0] = 0x03
	k[1] = addrByte
	binary.BigEndian.PutUint32(k[2:6], idx)
	k[21] = sub
	binary.BigEndian.PutUint32(k[22:26], idx)
	return k
}

// collectReachableNodes walks root down to all live branch & shortcut nodes.
func collectReachableNodes(t *testing.T, tr *Tree, root types.Hash) map[types.Hash]struct{} {
	t.Helper()
	out := make(map[types.Hash]struct{})
	var walk func(h types.Hash, d int)
	walk = func(h types.Hash, d int) {
		if h == EmptyHash {
			return
		}
		out[h] = struct{}{}
		n, err := tr.loadNode(h, d)
		if err != nil {
			t.Fatalf("loadNode(%s, depth=%d): %v", h, d, err)
		}
		if n.isBranch {
			walk(n.left, d+1)
			walk(n.right, d+1)
		}
	}
	walk(root, 0)
	return out
}

// collectDiskNodeKeys scans all 33-byte [0x10] || nodeHash[32] keys currently stored in engine.
func collectDiskNodeKeys(t *testing.T, eng storage.KVReader) map[types.Hash]struct{} {
	t.Helper()
	it, err := eng.NewIter(smtNamespaceLo, smtNamespaceHi)
	if err != nil {
		t.Fatalf("NewIter: %v", err)
	}
	out := make(map[types.Hash]struct{})
	for valid := it.First(); valid; valid = it.Next() {
		k := it.Key()
		if len(k) == nodeKeyLen && k[0] == PrefixSMT {
			var h types.Hash
			copy(h[:], k[1:])
			out[h] = struct{}{}
		}
	}
	if err := it.Error(); err != nil {
		_ = it.Close()
		t.Fatalf("iter error: %v", err)
	}
	if err := it.Close(); err != nil {
		t.Fatalf("iter close: %v", err)
	}
	return out
}

func TestIsSMTV1CommittedKeyFilterAndExcludedKeyRejection(t *testing.T) {
	t.Parallel()

	// Excluded keys (D-1, Ch.13 §4.2.3, R2-01): empty, top-level [0x00, 0x01, 0x02],
	// and per-account historical block index/blob [0x03]||addr||{0x01, 0x02}.
	excluded := [][]byte{
		nil,
		{},
		{0x00},
		append([]byte{0x01}, make([]byte, 32)...),
		append([]byte{0x02}, make([]byte, 8)...),
		append(append([]byte{0x03}, make([]byte, 20)...), append([]byte{0x01}, make([]byte, 32)...)...),
		append(append([]byte{0x03}, make([]byte, 20)...), append([]byte{0x02}, make([]byte, 8)...)...),
	}
	for i, k := range excluded {
		if IsSMTV1CommittedKey(k) {
			t.Fatalf("excluded[%d] (%x) unexpectedly admitted into smt-v1", i, k)
		}
	}

	// Committed consensus keys (R2-01): AccountStore {0x00, 0x03..0x0a} (including [0x06]
	// double-receive markers!), all [0x04] AccountMailbox subkeys, [0x05] confirmation heights,
	// [0x08] ZNN balance weights, and [0x09] account headers.
	for _, sub := range []byte{0x00, 0x03, 0x04, 0x05, 0x06, 0x07, 0x09, 0x0a} {
		k := make([]byte, 22)
		k[0] = 0x03
		k[1] = 0x02 // PQUserAddrByte
		k[21] = sub
		if !IsSMTV1CommittedKey(k) {
			t.Fatalf("AccountStore subkey %#02x unexpectedly excluded from smt-v1", sub)
		}
	}
	for _, msub := range []byte{0x04, 0x05, 0x06, 0x07, 0x08} {
		k := make([]byte, 54)
		k[0] = 0x04
		k[1] = 0x02
		k[21] = msub
		if !IsSMTV1CommittedKey(k) {
			t.Fatalf("AccountMailbox subkey %#02x unexpectedly excluded from smt-v1", msub)
		}
	}
	for _, top := range []byte{0x05, 0x09} {
		k := append([]byte{top}, make([]byte, 32)...)
		if !IsSMTV1CommittedKey(k) {
			t.Fatalf("MomentumStore top-level %#02x unexpectedly excluded from smt-v1", top)
		}
	}
	znnKey := make([]byte, 21)
	znnKey[0] = 0x08
	znnKey[1] = 0x02
	if !IsSMTV1CommittedKey(znnKey) {
		t.Fatal("21B [0x08]||addr[20] ZNN balance weight key unexpectedly excluded")
	}

	// M-2 regression: Prove*, Get*, and VerifySMT* MUST reject excluded keys so an
	// existing AccountBlock or Momentum key can never be falsely "proven absent".
	eng := storage.NewMemEngine()
	defer eng.Close()
	tr, err := OpenTree(eng, TreeOptions{})
	if err != nil {
		t.Fatalf("OpenTree: %v", err)
	}
	if _, err := tr.BuildFromLogicalReader(eng, 2); err != nil {
		t.Fatalf("init: %v", err)
	}
	root, err := tr.ApplyMutations(3, []Mutation{{Key: znnKey, Value: make([]byte, 32)}})
	if err != nil {
		t.Fatalf("ApplyMutations: %v", err)
	}
	rawEmptyProof := make([]byte, BitmapBytes)
	for i, excl := range excluded {
		if _, _, _, _, err := tr.Prove(excl); !errors.Is(err, ErrExcludedSMTKey) {
			t.Fatalf("Prove(excluded[%d]) err = %v, want ErrExcludedSMTKey", i, err)
		}
		if _, _, _, err := tr.ProveAtRoot(root, excl); !errors.Is(err, ErrExcludedSMTKey) {
			t.Fatalf("ProveAtRoot(excluded[%d]) err = %v, want ErrExcludedSMTKey", i, err)
		}
		if _, _, err := tr.Get(excl); !errors.Is(err, ErrExcludedSMTKey) {
			t.Fatalf("Get(excluded[%d]) err = %v, want ErrExcludedSMTKey", i, err)
		}
		if VerifySMTNonInclusion(EmptyHash, excl, SMTProof{}) ||
			VerifySMTNonInclusionBytes(EmptyHash, excl, rawEmptyProof) ||
			VerifySMTInclusion(root, excl, []byte("v"), SMTProof{}) ||
			VerifySMTInclusionBytes(root, excl, []byte("v"), rawEmptyProof) {
			t.Fatalf("VerifySMT accepted excluded[%d] (%x)", i, excl)
		}
	}

	// L-6 regression: unknown root returns ErrSMTRootNotFound, not ErrCorruptSMTNode.
	var unknownRoot types.Hash
	unknownRoot[0] = 0x99
	if _, _, err := tr.GetAtRoot(unknownRoot, znnKey); !errors.Is(err, ErrSMTRootNotFound) {
		t.Fatalf("GetAtRoot(unknownRoot) err = %v, want ErrSMTRootNotFound", err)
	}
	if _, _, _, err := tr.ProveAtRoot(unknownRoot, znnKey); !errors.Is(err, ErrSMTRootNotFound) {
		t.Fatalf("ProveAtRoot(unknownRoot) err = %v, want ErrSMTRootNotFound", err)
	}
}

func TestDomainSeparationAndDepth256Boundary(t *testing.T) {
	t.Parallel()

	// R4-07: LeafHash([0x00] || path[32] || val[32]) MUST never collide with InternalHash([0x01] || path[32] || val[32]).
	var hA, hB types.Hash
	for i := range hA {
		hA[i] = 0xaa
		hB[i] = 0xbb
	}
	lh := LeafHash(hA, hB[:])
	ih := InternalHash(hA, hB)
	if lh == ih || lh == EmptyHash || ih == EmptyHash {
		t.Fatalf("domain separation failure: leaf=%s internal=%s", lh, ih)
	}
	if InternalHash(EmptyHash, EmptyHash) != EmptyHash {
		t.Fatal("InternalHash(0, 0) must equal EmptyHash")
	}
	if LeafHash(hA, nil) == EmptyHash || LeafHash(hA, []byte{}) != LeafHash(hA, nil) {
		t.Fatal("0-byte value LeafHash invariant failed")
	}

	// Test direct depth-255 divergence (shortcuts stored at maximum depth = 256!).
	eng := storage.NewMemEngine()
	defer eng.Close()
	p0 := crypto.SHA3256([]byte("adjacent-base"))
	p1 := p0
	p1[31] ^= 0x01 // differs ONLY at bit 255 (final level -> children at depth 256!)

	var col recordCollector
	rootRef := buildFromSortedLiveOps(&col, 0, []pathOp{
		{path: types.Hash(minPath(p0, p1)), value: []byte("val-left")},
		{path: types.Hash(maxPath(p0, p1)), value: []byte("val-right")},
	})
	batch := eng.NewBatch()
	for _, rec := range col.records {
		nk := makePhysicalNodeKey(rec.node.hash)
		if err := batch.Set(nk[:], wrapDiskNodeValue(2, 0, rec.payload)); err != nil {
			t.Fatalf("batch.Set: %v", err)
		}
	}
	if err := batch.Commit(false); err != nil {
		t.Fatalf("batch.Commit: %v", err)
	}
	_ = batch.Close()

	wantRoot := naiveSubtreeHash(0, []naiveLeaf{
		{path: types.Hash(minPath(p0, p1)), value: []byte("val-left")},
		{path: types.Hash(maxPath(p0, p1)), value: []byte("val-right")},
	})
	if rootRef.hash != wantRoot {
		t.Fatalf("depth-256 adjacent leaf root = %s, want %s", rootRef.hash, wantRoot)
	}

	coldTree, err := OpenTree(eng, TreeOptions{})
	if err != nil {
		t.Fatalf("OpenTree(cold): %v", err)
	}
	leftLeafHash := LeafHash(types.Hash(minPath(p0, p1)), []byte("val-left"))
	n256, err := coldTree.loadNode(leftLeafHash, TreeDepth)
	if err != nil || n256.isBranch || n256.depth != TreeDepth || string(n256.value) != "val-left" {
		t.Fatalf("loadNode(depth=256) = (%+v, %v)", n256, err)
	}
}

func minPath(a, b [32]byte) [32]byte {
	if bytes.Compare(a[:], b[:]) <= 0 {
		return a
	}
	return b
}

func maxPath(a, b [32]byte) [32]byte {
	if bytes.Compare(a[:], b[:]) > 0 {
		return a
	}
	return b
}

func TestTreeDifferentialOracleHistoryIndependencePruningAndABA(t *testing.T) {
	t.Parallel()

	eng := storage.NewMemEngine()
	defer eng.Close()
	tr, err := OpenTree(eng, TreeOptions{NodeCacheBytes: 64 << 10})
	if err != nil {
		t.Fatalf("OpenTree: %v", err)
	}

	emptyReader := storage.NewMemEngine()
	defer emptyReader.Close()
	root0, err := tr.BuildFromLogicalReader(emptyReader, 10)
	if err != nil || root0 != EmptyHash {
		t.Fatalf("empty BuildFromLogicalReader = (%s, %v), want EmptyHash", root0, err)
	}

	kSample := makeCommittedAcctKey(0x02, 1, 0x00)
	emptyProof, val, inc, gotRoot, err := tr.Prove(kSample)
	if err != nil || inc || val != nil || gotRoot != EmptyHash {
		t.Fatalf("empty Prove = (inc=%v, val=%x, root=%s, err=%v)", inc, val, gotRoot, err)
	}
	if !VerifySMTNonInclusion(EmptyHash, kSample, emptyProof) {
		t.Fatal("VerifySMTNonInclusion on EmptyHash failed")
	}
	if VerifySMTInclusion(EmptyHash, kSample, []byte("v"), emptyProof) {
		t.Fatal("VerifySMTInclusion on EmptyHash must return false")
	}

	rng := rand.New(rand.NewPCG(0x5a4e4e5051, 0x736d747631))
	live := make(map[string][]byte)
	const keyPool = 96
	keys := make([][]byte, keyPool)
	for i := range keys {
		keys[i] = makeCommittedAcctKey(byte(i%3), uint32(i), 0x04)
	}

	// Run 30 randomized state transitions (inserts, 0-byte values, overwrites, deletes, excluded keys).
	for step := 1; step <= 30; step++ {
		h := uint64(10 + step)
		p := storage.NewPatch()
		// Inject excluded write-once keys ([0x00..0x02] and [0x03]||addr||{0x01, 0x02}) to verify they NEVER perturb StateRoot.
		p.Put([]byte{0x00}, []byte("mom-frontier"))
		p.Put(append([]byte{0x01}, make([]byte, 32)...), make([]byte, 8))
		p.Put(append([]byte{0x02}, make([]byte, 8)...), []byte("mom-blob"))
		p.Put(append(append([]byte{0x03}, make([]byte, 20)...), append([]byte{0x01}, make([]byte, 32)...)...), make([]byte, 8))
		p.Put(append(append([]byte{0x03}, make([]byte, 20)...), append([]byte{0x02}, make([]byte, 8)...)...), []byte("acct-blob"))

		nOps := 1 + rng.IntN(14)
		for j := 0; j < nOps; j++ {
			k := keys[rng.IntN(keyPool)]
			action := rng.IntN(5)
			if action <= 2 {
				var v []byte
				if action == 0 {
					v = []byte{} // live 0-byte value!
				} else {
					v = make([]byte, 1+rng.IntN(80))
					for b := range v {
						v[b] = byte(rng.UintN(256))
					}
				}
				p.Put(k, v)
				live[string(k)] = v
			} else {
				p.Delete(k)
				delete(live, string(k))
			}
		}

		gotRoot, err := tr.ApplyNomPatch(h, p)
		if err != nil {
			t.Fatalf("step %d ApplyNomPatch: %v", step, err)
		}
		wantRoot := naiveUncompressedRoot(live)
		if gotRoot != wantRoot {
			t.Fatalf("step %d root = %s, want naive %s (live=%d)", step, gotRoot, wantRoot, len(live))
		}

		for idx := 0; idx < keyPool; idx += 7 {
			k := keys[idx]
			proof, gotVal, included, proofRoot, err := tr.Prove(k)
			if err != nil || proofRoot != gotRoot {
				t.Fatalf("step %d Prove(%d): err=%v root=%s", step, idx, err, proofRoot)
			}
			rawProof, err := EncodeSMTProof(proof)
			if err != nil {
				t.Fatalf("EncodeSMTProof: %v", err)
			}
			wantVal, shouldExist := live[string(k)]
			if included != shouldExist {
				t.Fatalf("step %d key %d included=%v, want %v", step, idx, included, shouldExist)
			}
			if shouldExist {
				if !bytes.Equal(gotVal, wantVal) {
					t.Fatalf("step %d key %d value mismatch", step, idx)
				}
				if !VerifySMTInclusionBytes(gotRoot, k, wantVal, rawProof) {
					t.Fatalf("step %d key %d VerifySMTInclusionBytes failed", step, idx)
				}
				if VerifySMTNonInclusionBytes(gotRoot, k, rawProof) {
					t.Fatalf("step %d present key %d passed VerifySMTNonInclusionBytes", step, idx)
				}
				if VerifySMTInclusionBytes(gotRoot, k, append([]byte(nil), append(wantVal, 0x01)...), rawProof) {
					t.Fatalf("step %d tampered value passed VerifySMTInclusionBytes", step)
				}
			} else {
				if !VerifySMTNonInclusionBytes(gotRoot, k, rawProof) {
					t.Fatalf("step %d absent key %d VerifySMTNonInclusionBytes failed", step, idx)
				}
				if VerifySMTInclusionBytes(gotRoot, k, []byte{}, rawProof) {
					t.Fatalf("step %d absent key %d passed VerifySMTInclusionBytes with 0-byte value!", step, idx)
				}
			}
		}
	}

	// M-1 exact zero-orphan disk GC verification:
	// Explicitly exercise A-B-A state recurrence (state at height 41 -> mutated at 42 -> restored at 43),
	// prune up to 42, roll back 43 -> 42, re-apply 43, and prune all the way to 43!
	abaKey := keys[0]
	origABAVal := append([]byte(nil), live[string(abaKey)]...)
	if _, err := tr.ApplyMutations(41, []Mutation{{Key: abaKey, Value: []byte("aba-v1")}}); err != nil {
		t.Fatalf("h41: %v", err)
	}
	root42, err := tr.ApplyMutations(42, []Mutation{{Key: abaKey, Value: []byte("aba-v2")}})
	if err != nil {
		t.Fatalf("h42: %v", err)
	}
	root43, err := tr.ApplyMutations(43, []Mutation{{Key: abaKey, Value: []byte("aba-v1")}})
	if err != nil {
		t.Fatalf("h43 (re-create aba-v1): %v", err)
	}
	// PruneBelow(42): aba-v1 was retired at 42 AND re-created at 43, so PruneBelow(42) MUST NOT delete aba-v1!
	if _, err := tr.PruneBelow(42); err != nil {
		t.Fatalf("PruneBelow(42): %v", err)
	}
	if v, ok, err := tr.Get(abaKey); err != nil || !ok || string(v) != "aba-v1" {
		t.Fatalf("Get(abaKey) after PruneBelow(42) = (%q, %v, %v), want aba-v1", v, ok, err)
	}
	// Rolling back below pruned BaseHeight(42) MUST fail closed with ErrBelowBaseHeight!
	if _, err := tr.RollbackTo(41); !errors.Is(err, ErrBelowBaseHeight) {
		t.Fatalf("RollbackTo(41 < base 42) err = %v, want ErrBelowBaseHeight", err)
	}
	// Rolling back 43 -> 42 MUST succeed AND delete aba-v1 (whose prior live interval ended at 41 < base 42)!
	rolled42, err := tr.RollbackTo(42)
	if err != nil || rolled42 != root42 {
		t.Fatalf("RollbackTo(42) = (%s, %v), want %s", rolled42, err, root42)
	}
	reachable42 := collectReachableNodes(t, tr, root42)
	disk42 := collectDiskNodeKeys(t, eng)
	if len(disk42) != len(reachable42) {
		t.Fatalf("post-ABA Prune+Rollback disk nodes = %d, want exact live reachable = %d", len(disk42), len(reachable42))
	}
	for h := range reachable42 {
		if _, ok := disk42[h]; !ok {
			t.Fatalf("missing reachable node %s on disk", h)
		}
	}

	// Re-advance to 43 with original live value and prune to 43 -> exact 0 orphan nodes on disk!
	var restoreMut Mutation
	if origABAVal != nil {
		restoreMut = Mutation{Key: abaKey, Value: origABAVal}
		live[string(abaKey)] = origABAVal
	} else {
		restoreMut = Mutation{Key: abaKey, Deleted: true}
		delete(live, string(abaKey))
	}
	_ = root43
	finalRoot, err := tr.ApplyMutations(43, []Mutation{restoreMut})
	if err != nil || finalRoot != naiveUncompressedRoot(live) {
		t.Fatalf("restore 43 = (%s, %v)", finalRoot, err)
	}
	if _, err := tr.PruneBelow(43); err != nil {
		t.Fatalf("PruneBelow(43): %v", err)
	}
	reachable43 := collectReachableNodes(t, tr, finalRoot)
	disk43 := collectDiskNodeKeys(t, eng)
	if len(disk43) != len(reachable43) {
		t.Fatalf("PruneBelow(43) disk nodes = %d, want exact reachable = %d (0 orphans)", len(disk43), len(reachable43))
	}
}

func TestChunkedInitConcurrentCommitOpenTreeChecksAndReset(t *testing.T) {
	t.Parallel()

	// 1. H-2 chunked initial commit (InitBatchMaxBytes = 4096 across 700 keys, covering
	// parallel 64-bucket build + multi-batch flush + SeekGE skips across all 5 write-once classes).
	eng := storage.NewMemEngine()
	defer eng.Close()

	src := storage.NewMemEngine()
	defer src.Close()
	srcBatch := src.NewBatch()
	live := make(map[string][]byte)
	// Populate excluded write-once noise in [0x00..0x02] and [0x03]/{0x01,0x02}.
	_ = srcBatch.Set([]byte{0x00}, []byte("mom-hh"))
	_ = srcBatch.Set(append([]byte{0x01}, make([]byte, 32)...), make([]byte, 8))
	_ = srcBatch.Set(append([]byte{0x02}, make([]byte, 8)...), make([]byte, 128))
	for i := uint32(0); i < 700; i++ {
		var addr [20]byte
		addr[0] = byte(i % 3)
		binary.BigEndian.PutUint32(addr[1:5], i)

		for _, exclSub := range []byte{0x01, 0x02} {
			ek := make([]byte, 54)
			if exclSub == 0x02 {
				ek = make([]byte, 30)
			}
			ek[0] = 0x03
			copy(ek[1:21], addr[:])
			ek[21] = exclSub
			_ = srcBatch.Set(ek, []byte("skip-me"))
		}

		ck := makeCommittedAcctKey(byte(i%3), i, 0x03)
		cv := []byte(fmt.Sprintf("bal-%04d", i))
		_ = srcBatch.Set(ck, cv)
		live[string(ck)] = cv
	}
	if err := srcBatch.Commit(false); err != nil {
		t.Fatalf("srcBatch.Commit: %v", err)
	}
	_ = srcBatch.Close()

	// R2-04: plant stray [0x10] records simulating a prior interrupted chunked init and verify
	// BuildFromLogicalReader wipes them cleanly leaving 0 orphan records!
	strayB := eng.NewBatch()
	var strayHash types.Hash
	strayHash[0] = 0xee
	strayKey := makePhysicalNodeKey(strayHash)
	_ = strayB.Set(strayKey[:], wrapDiskNodeValue(50, 0, encodeBranchPayload(strayHash, EmptyHash)))
	_ = strayB.Commit(false)
	_ = strayB.Close()

	tr, err := OpenTree(eng, TreeOptions{InitBatchMaxBytes: 4096})
	if err != nil {
		t.Fatalf("OpenTree: %v", err)
	}
	initRoot, err := tr.BuildFromLogicalReader(src, 100)
	if err != nil {
		t.Fatalf("chunked BuildFromLogicalReader: %v", err)
	}
	if want := naiveUncompressedRoot(live); initRoot != want {
		t.Fatalf("chunked init root = %s, want %s", initRoot, want)
	}
	if gotDisk, wantReach := len(collectDiskNodeKeys(t, eng)), len(collectReachableNodes(t, tr, initRoot)); gotDisk != wantReach {
		t.Fatalf("chunked init disk nodes = %d, want exact reachable = %d (R2-04)", gotDisk, wantReach)
	}
	// R2-05: verify fromInit journal at height 100 is compact 2-byte marker ([0x00, 0x00]).
	jk100 := makeJournalMetaKey(100)
	rawJ100, jCloser, jErr := eng.Get(jk100[:])
	if jErr != nil || len(rawJ100) != 2 {
		if jCloser != nil {
			_ = jCloser.Close()
		}
		t.Fatalf("fromInit journal len = %d, err = %v, want 2 bytes (R2-05)", len(rawJ100), jErr)
	}
	_ = jCloser.Close()

	// R2-03: non-contiguous commit height (100 -> 102) MUST fail with ErrInvalidCommitHeight!
	sGap, _, err := tr.StageMutations([]Mutation{{Key: makeCommittedAcctKey(0x02, 1, 0x05), Value: []byte("gap")}})
	if err != nil {
		t.Fatalf("StageMutations(gap): %v", err)
	}
	if err := tr.CommitStaged(102, sGap); !errors.Is(err, ErrInvalidCommitHeight) {
		t.Fatalf("CommitStaged(102 after 100) err = %v, want ErrInvalidCommitHeight (R2-03)", err)
	}

	// 2. L-1 regression: two concurrent CommitStaged calls staged against the SAME baseRoot
	// serialize on commitMu so exactly 1 succeeds and 1 fails with ErrStaleBaseRoot.
	sA, _, err := tr.StageMutations([]Mutation{{Key: makeCommittedAcctKey(0x02, 1, 0x05), Value: []byte("A")}})
	if err != nil {
		t.Fatalf("StageMutations(A): %v", err)
	}
	sB, _, err := tr.StageMutations([]Mutation{{Key: makeCommittedAcctKey(0x02, 2, 0x05), Value: []byte("B")}})
	if err != nil {
		t.Fatalf("StageMutations(B): %v", err)
	}
	var wg sync.WaitGroup
	errs := make([]error, 2)
	for idx, st := range []*StagedPatch{sA, sB} {
		wg.Add(1)
		go func(i int, sp *StagedPatch) {
			defer wg.Done()
			errs[i] = tr.CommitStaged(101, sp)
		}(idx, st)
	}
	wg.Wait()
	nNil, nStale := 0, 0
	for _, e := range errs {
		if e == nil {
			nNil++
		} else if errors.Is(e, ErrStaleBaseRoot) {
			nStale++
		} else {
			t.Fatalf("unexpected concurrent CommitStaged error: %v", e)
		}
	}
	if nNil != 1 || nStale != 1 {
		t.Fatalf("concurrent CommitStaged results = %v, want 1 nil + 1 ErrStaleBaseRoot", errs)
	}

	// 3. L-3 regression: Reset() wipes [0x10] cleanly and allows fresh BuildFromLogicalReader!
	if err := tr.Reset(); err != nil {
		t.Fatalf("Reset(): %v", err)
	}
	if tr.Initialized() || tr.Height() != 0 || tr.Root() != EmptyHash || len(collectDiskNodeKeys(t, eng)) != 0 {
		t.Fatal("Reset() did not wipe Tree state and [0x10] disk keys")
	}
	reopenedEmpty, err := OpenTree(eng, TreeOptions{})
	if err != nil || reopenedEmpty.Initialized() {
		t.Fatalf("OpenTree after Reset = (init=%v, err=%v)", reopenedEmpty != nil && reopenedEmpty.Initialized(), err)
	}
	if _, err := tr.BuildFromLogicalReader(src, 200); err != nil {
		t.Fatalf("re-BuildFromLogicalReader after Reset: %v", err)
	}

	// 4. L-2 regression: OpenTree detects swapped latestRoot, missing height index, and orphan base metadata!
	// Case 4a: swapped latestRoot in metaLatestKey.
	var wrongLatest [latestMetaValueLen]byte
	binary.BigEndian.PutUint64(wrongLatest[:8], 200)
	// Leave root bytes all-zero while height 200 index has non-empty initRoot!
	bSwap := eng.NewBatch()
	_ = bSwap.Set(metaLatestKey, wrongLatest[:])
	_ = bSwap.Commit(false)
	_ = bSwap.Close()
	if _, err := OpenTree(eng, TreeOptions{}); !errors.Is(err, ErrCorruptSMTMetadata) {
		t.Fatalf("OpenTree(swapped latestRoot) err = %v, want ErrCorruptSMTMetadata", err)
	}

	// Case 4b: missing metaLatestKey while metaBaseKey/height keys still exist.
	bDelLatest := eng.NewBatch()
	_ = bDelLatest.Delete(metaLatestKey)
	_ = bDelLatest.Commit(false)
	_ = bDelLatest.Close()
	if _, err := OpenTree(eng, TreeOptions{}); !errors.Is(err, ErrCorruptSMTMetadata) {
		t.Fatalf("OpenTree(missing metaLatestKey with orphan base/height keys) err = %v, want ErrCorruptSMTMetadata", err)
	}
}

func TestSameValuePutSiblingCollapseStaleClosureAndConcurrentProvePrune(t *testing.T) {
	t.Parallel()

	// 1. R2-02 exact minimal repro: two keys A and B; Put(A, same) + Delete(B) collapses A
	// from depth >= 1 up to depth 0; PruneBelow MUST leave exact 1 reachable node (0 orphans)!
	eng := storage.NewMemEngine()
	defer eng.Close()
	tr, err := OpenTree(eng, TreeOptions{})
	if err != nil {
		t.Fatalf("OpenTree: %v", err)
	}
	if _, err := tr.BuildFromLogicalReader(eng, 9); err != nil {
		t.Fatalf("init: %v", err)
	}
	kA := makeCommittedAcctKey(0x02, 10, 0x03)
	kB := makeCommittedAcctKey(0x02, 20, 0x03)
	if _, err := tr.ApplyMutations(10, []Mutation{
		{Key: kA, Value: []byte("same-val")},
		{Key: kB, Value: []byte("temp-val")},
	}); err != nil {
		t.Fatalf("h10: %v", err)
	}
	r11, err := tr.ApplyMutations(11, []Mutation{
		{Key: kA, Value: []byte("same-val")},
		{Key: kB, Deleted: true},
	})
	if err != nil {
		t.Fatalf("h11: %v", err)
	}
	if _, err := tr.PruneBelow(11); err != nil {
		t.Fatalf("PruneBelow(11): %v", err)
	}
	if gotDisk, wantReach := len(collectDiskNodeKeys(t, eng)), len(collectReachableNodes(t, tr, r11)); gotDisk != 1 || wantReach != 1 {
		t.Fatalf("R2-02 same-value Put + sibling Delete collapse: disk=%d reachable=%d, want 1 & 1", gotDisk, wantReach)
	}

	// 2. R2-06 stale rollback / reset applyMem closures MUST fail closed with ErrStaleBaseRoot!
	if _, err := tr.ApplyMutations(12, []Mutation{{Key: kB, Value: []byte("v12")}}); err != nil {
		t.Fatalf("h12: %v", err)
	}
	dummyBatch := eng.NewBatch()
	defer dummyBatch.Close()
	_, staleRollbackApply, err := tr.WriteRollbackToBatch(dummyBatch, 11)
	if err != nil {
		t.Fatalf("WriteRollbackToBatch: %v", err)
	}
	staleResetApply, err := tr.WriteResetToBatch(dummyBatch)
	if err != nil {
		t.Fatalf("WriteResetToBatch: %v", err)
	}
	// Advance tree to 13 before invoking stale closures!
	if _, err := tr.ApplyMutations(13, []Mutation{{Key: kB, Value: []byte("v13")}}); err != nil {
		t.Fatalf("h13: %v", err)
	}
	if err := staleRollbackApply(); !errors.Is(err, ErrStaleBaseRoot) {
		t.Fatalf("staleRollbackApply() err = %v, want ErrStaleBaseRoot (R2-06)", err)
	}
	if err := staleResetApply(); !errors.Is(err, ErrStaleBaseRoot) {
		t.Fatalf("staleResetApply() err = %v, want ErrStaleBaseRoot (R2-06)", err)
	}
	if tr.Height() != 13 {
		t.Fatalf("stale applyMem mutated height to %d, want 13", tr.Height())
	}

	// 3. R2-07 concurrent RLock Prove/Get readers during Commit + PruneBelow + RollbackTo
	// MUST NEVER observe mid-walk ErrCorruptSMTNode!
	stopCh := make(chan struct{})
	var readerWG sync.WaitGroup
	errCh := make(chan error, 8)
	for r := 0; r < 4; r++ {
		readerWG.Add(1)
		go func(id int) {
			defer readerWG.Done()
			qk := makeCommittedAcctKey(0x02, uint32(10+id), 0x03)
			for {
				select {
				case <-stopCh:
					return
				default:
				}
				if _, _, _, _, pErr := tr.Prove(qk); pErr != nil {
					select {
					case errCh <- pErr:
					default:
					}
					return
				}
				if _, _, gErr := tr.Get(qk); gErr != nil {
					select {
					case errCh <- gErr:
					default:
					}
					return
				}
			}
		}(r)
	}

	curH := tr.Height()
	for iter := 0; iter < 40; iter++ {
		for step := 0; step < 3; step++ {
			curH++
			if _, err := tr.ApplyMutations(curH, []Mutation{
				{Key: makeCommittedAcctKey(0x02, uint32(10+(iter+step)%6), 0x03), Value: []byte(fmt.Sprintf("v-%d-%d", iter, step))},
			}); err != nil {
				close(stopCh)
				readerWG.Wait()
				t.Fatalf("writer ApplyMutations(%d): %v", curH, err)
			}
		}
		curH--
		if _, err := tr.RollbackTo(curH); err != nil {
			close(stopCh)
			readerWG.Wait()
			t.Fatalf("writer RollbackTo(%d): %v", curH, err)
		}
		if curH > tr.BaseHeight()+1 {
			if _, err := tr.PruneBelow(curH - 1); err != nil {
				close(stopCh)
				readerWG.Wait()
				t.Fatalf("writer PruneBelow(%d): %v", curH-1, err)
			}
		}
	}
	close(stopCh)
	readerWG.Wait()
	select {
	case rErr := <-errCh:
		t.Fatalf("concurrent reader observed error during Rollback/Prune (R2-07): %v", rErr)
	default:
	}
}

func TestSMTProofMalleabilityTamperAndZeroAlloc(t *testing.T) {
	// Intentionally not t.Parallel() because testing.AllocsPerRun requires no parallel tests active.
	eng := storage.NewMemEngine()
	defer eng.Close()
	tr, err := OpenTree(eng, TreeOptions{})
	if err != nil {
		t.Fatalf("OpenTree: %v", err)
	}
	if _, err := tr.BuildFromLogicalReader(eng, 2); err != nil {
		t.Fatalf("init: %v", err)
	}

	var muts []Mutation
	for i := uint32(0); i < 16; i++ {
		muts = append(muts, Mutation{
			Key:   makeCommittedAcctKey(0x02, i, 0x03),
			Value: []byte(fmt.Sprintf("balance-%d", i)),
		})
	}
	root, err := tr.ApplyMutations(3, muts)
	if err != nil {
		t.Fatalf("ApplyMutations: %v", err)
	}

	targetKey := muts[5].Key
	targetVal := muts[5].Value
	proof, _, inc, _, err := tr.Prove(targetKey)
	if err != nil || !inc {
		t.Fatalf("Prove: inc=%v err=%v", inc, err)
	}
	raw, err := EncodeSMTProof(proof)
	if err != nil {
		t.Fatalf("EncodeSMTProof: %v", err)
	}

	for byteIdx := range raw {
		for bit := 0; bit < 8; bit++ {
			mutated := append([]byte(nil), raw...)
			mutated[byteIdx] ^= byte(1 << uint(bit))
			if VerifySMTInclusionBytes(root, targetKey, targetVal, mutated) {
				t.Fatalf("bit flip at byte=%d bit=%d accepted by VerifySMTInclusionBytes", byteIdx, bit)
			}
		}
	}

	if _, err := DecodeSMTProof(raw[:31]); !errors.Is(err, ErrInvalidSMTProofBytes) {
		t.Fatalf("short proof err = %v", err)
	}
	if _, err := DecodeSMTProof(append(append([]byte(nil), raw...), 0x00)); !errors.Is(err, ErrInvalidSMTProofBytes) {
		t.Fatalf("trailing byte err = %v", err)
	}
	if _, err := DecodeSMTProof(append(append([]byte(nil), raw...), make([]byte, 32)...)); !errors.Is(err, ErrInvalidSMTProofBytes) {
		t.Fatalf("extra unflagged sibling err = %v", err)
	}

	for d := 0; d < TreeDepth; d++ {
		if !bitmapBit(proof.Bitmap, d) {
			badProof := SMTProof{
				Bitmap:   proof.Bitmap,
				Siblings: make([]types.Hash, 0, len(proof.Siblings)+1),
			}
			setBitmapBit(&badProof.Bitmap, d)
			sibCursor := 0
			for j := 0; j < TreeDepth; j++ {
				if j == d {
					badProof.Siblings = append(badProof.Siblings, EmptyHash)
				} else if bitmapBit(proof.Bitmap, j) {
					badProof.Siblings = append(badProof.Siblings, proof.Siblings[sibCursor])
					sibCursor++
				}
			}
			if VerifySMTInclusion(root, targetKey, targetVal, badProof) {
				t.Fatal("VerifySMTInclusion accepted non-canonical EmptyHash sibling struct")
			}
			if _, err := EncodeSMTProof(badProof); !errors.Is(err, ErrNonCanonicalSMTProof) {
				t.Fatalf("EncodeSMTProof(EmptyHash sibling) err = %v", err)
			}
			badWire := make([]byte, BitmapBytes+len(badProof.Siblings)*types.HashSize)
			copy(badWire[:BitmapBytes], badProof.Bitmap[:])
			for sIdx, s := range badProof.Siblings {
				copy(badWire[BitmapBytes+sIdx*32:], s[:])
			}
			if _, err := DecodeSMTProof(badWire); !errors.Is(err, ErrNonCanonicalSMTProof) {
				t.Fatalf("DecodeSMTProof(EmptyHash sibling) err = %v, want ErrNonCanonicalSMTProof", err)
			}
			break
		}
	}

	absentKey := makeCommittedAcctKey(0x02, 9999, 0x03)
	nonIncProof, _, inc2, _, err := tr.Prove(absentKey)
	if err != nil || inc2 {
		t.Fatalf("Prove(absent): inc=%v err=%v", inc2, err)
	}
	if allocs := testing.AllocsPerRun(100, func() {
		if !VerifySMTInclusion(root, targetKey, targetVal, proof) {
			t.Fatal("VerifySMTInclusion failed")
		}
		if !VerifySMTNonInclusion(root, absentKey, nonIncProof) {
			t.Fatal("VerifySMTNonInclusion failed")
		}
	}); allocs != 0 {
		t.Fatalf("VerifySMT allocated %.1f allocs/op, want 0", allocs)
	}
}

func TestPebbleVersionedStoreCoexistenceReorg35BlocksAndCorruptionDetection(t *testing.T) {
	t.Parallel()

	pebDB, err := pebble.Open(t.TempDir(), pebble.DefaultConfig(nil))
	if err != nil {
		t.Fatalf("pebble.Open: %v", err)
	}
	defer pebDB.Close()
	peb := pebDB.AsKVEngine()

	vsOpts := storage.DefaultVersionedOptions()
	vsOpts.KnownNewKey = storage.IsNomKnownNewKey
	vsOpts.HotCache = storage.NewHotStateCache(1 << 20)
	vs, err := storage.NewVersionedStore(peb, vsOpts)
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer vs.Close()

	for h := uint64(1); h <= 10; h++ {
		p := storage.NewPatch()
		momEntry := make([]byte, 9)
		momEntry[0] = 0x02
		binary.BigEndian.PutUint64(momEntry[1:], h)
		p.Put(momEntry, bytes.Repeat([]byte{byte(h)}, 256))

		for acct := uint32(0); acct < 12; acct++ {
			var addr [20]byte
			addr[0] = 0x00
			binary.BigEndian.PutUint32(addr[1:5], acct)

			k01 := make([]byte, 54)
			k01[0] = 0x03
			copy(k01[1:21], addr[:])
			k01[21] = 0x01
			binary.BigEndian.PutUint64(k01[22:30], h)
			p.Put(k01, make([]byte, 8))

			k02 := make([]byte, 30)
			k02[0] = 0x03
			copy(k02[1:21], addr[:])
			k02[21] = 0x02
			binary.BigEndian.PutUint64(k02[22:30], h)
			p.Put(k02, bytes.Repeat([]byte{0xdd}, 180))

			k00 := make([]byte, 22)
			k00[0] = 0x03
			copy(k00[1:21], addr[:])
			k00[21] = 0x00
			var hhBuf [8]byte
			binary.BigEndian.PutUint64(hhBuf[:], h)
			p.Put(k00, hhBuf[:])

			kBal := makeCommittedAcctKey(0x00, acct, 0x03)
			p.Put(kBal, []byte(fmt.Sprintf("bal-%d-h%d", acct, h)))
		}
		var mh types.Hash
		binary.BigEndian.PutUint64(mh[:8], h)
		if err := vs.Add(h, mh, p); err != nil {
			t.Fatalf("vs.Add(%d): %v", h, err)
		}
	}

	tr, err := OpenTree(peb, TreeOptions{})
	if err != nil {
		t.Fatalf("OpenTree: %v", err)
	}
	p11 := storage.NewPatch()
	p11.Put(makeCommittedAcctKey(0x02, 100, 0x09), bytes.Repeat([]byte{0x01}, 1313))
	var mh11 types.Hash
	mh11[0] = 11
	if err := vs.Add(11, mh11, p11); err != nil {
		t.Fatalf("vs.Add(11): %v", err)
	}
	v11 := vs.AcquireView()
	root11, err := tr.BuildFromLogicalReader(v11, 11)
	v11.Release()
	if err != nil || root11 == EmptyHash {
		t.Fatalf("BuildFromLogicalReader(11) = (%s, %v)", root11, err)
	}

	rootsByHeight := map[uint64]types.Hash{11: root11}
	for h := uint64(12); h <= 50; h++ {
		p := storage.NewPatch()
		p.Put(makeCommittedAcctKey(0x02, uint32(h), 0x03), []byte(fmt.Sprintf("pq-val-%d", h)))
		if h%3 == 0 {
			p.Delete(makeCommittedAcctKey(0x00, uint32(h%12), 0x03))
		}
		var mh types.Hash
		binary.BigEndian.PutUint64(mh[:8], h)
		if err := vs.Add(h, mh, p); err != nil {
			t.Fatalf("vs.Add(%d): %v", h, err)
		}
		r, err := tr.ApplyNomPatch(h, p)
		if err != nil {
			t.Fatalf("tr.ApplyNomPatch(%d): %v", h, err)
		}
		rootsByHeight[h] = r
	}

	memCheck := storage.NewMemEngine()
	defer memCheck.Close()
	freshTree, err := OpenTree(memCheck, TreeOptions{})
	if err != nil {
		t.Fatalf("OpenTree(fresh): %v", err)
	}
	v50 := vs.AcquireView()
	scanRoot50, err := freshTree.BuildFromLogicalReader(v50, 50)
	v50.Release()
	if err != nil {
		t.Fatalf("fresh BuildFromLogicalReader(50): %v", err)
	}
	if scanRoot50 != rootsByHeight[50] {
		t.Fatalf("incremental root50 (%s) != full frontier scan (%s)", rootsByHeight[50], scanRoot50)
	}

	// Reorg 35 blocks back: 50 -> 15!
	if err := vs.PopTo(15); err != nil {
		t.Fatalf("vs.PopTo(15): %v", err)
	}
	rolledRoot, err := tr.RollbackTo(15)
	if err != nil || rolledRoot != rootsByHeight[15] {
		t.Fatalf("RollbackTo(15) = (%s, %v), want %s", rolledRoot, err, rootsByHeight[15])
	}
	if _, err := tr.RootAtHeight(16); !errors.Is(err, ErrSMTRootNotFound) {
		t.Fatalf("RootAtHeight(16) after rollback err = %v, want ErrSMTRootNotFound", err)
	}

	reopened, err := OpenTree(peb, TreeOptions{})
	if err != nil {
		t.Fatalf("OpenTree(reopened): %v", err)
	}
	if !reopened.Initialized() || reopened.BaseHeight() != 11 || reopened.Height() != 15 || reopened.Root() != rootsByHeight[15] {
		t.Fatalf("reopened state mismatch: init=%v base=%d h=%d root=%s",
			reopened.Initialized(), reopened.BaseHeight(), reopened.Height(), reopened.Root())
	}
	v15 := vs.AcquireView()
	freshMem15 := storage.NewMemEngine()
	defer freshMem15.Close()
	fresh15, _ := OpenTree(freshMem15, TreeOptions{})
	want15, err := fresh15.BuildFromLogicalReader(v15, 15)
	v15.Release()
	if err != nil || want15 != reopened.Root() {
		t.Fatalf("post-rollback height 15 root (%s) != VersionedStore frontier scan (%s)", reopened.Root(), want15)
	}

	// Rewind across unpruned Spork #9 activation boundary (15 -> 9 < BaseHeight=11) and verify clean wipe!
	if err := vs.PopTo(9); err != nil {
		t.Fatalf("vs.PopTo(9): %v", err)
	}
	preSporkRoot, err := reopened.RollbackTo(9)
	if err != nil || preSporkRoot != EmptyHash || reopened.Initialized() || reopened.Height() != 0 {
		t.Fatalf("pre-Spork#9 RollbackTo(9) = (%s, %v, init=%v, h=%d)",
			preSporkRoot, err, reopened.Initialized(), reopened.Height())
	}
	if diskLeft := len(collectDiskNodeKeys(t, peb)); diskLeft != 0 {
		t.Fatalf("RollbackTo(< unpruned BaseHeight) left %d [0x10] node keys on disk, want 0", diskLeft)
	}

	// Corrupt disk record detection: wrong-branch shortcut MUST fail closed with ErrCorruptSMTNode!
	corruptEng := storage.NewMemEngine()
	defer corruptEng.Close()
	corruptTree, _ := OpenTree(corruptEng, TreeOptions{})
	wrongSideKey := makeCommittedAcctKey(0x02, 77, 0x03)
	wrongPath := LeafPath(wrongSideKey)
	childHash := chainToDepth(LeafHash(wrongPath, []byte("v")), wrongPath, 1)
	var badLeft, badRight types.Hash
	if PathBit(wrongPath, 0) == 0 {
		badRight = childHash
	} else {
		badLeft = childHash
	}
	badRoot := InternalHash(badLeft, badRight)
	cb := corruptEng.NewBatch()
	ckChild := makePhysicalNodeKey(childHash)
	ckRoot := makePhysicalNodeKey(badRoot)
	_ = cb.Set(ckChild[:], wrapDiskNodeValue(2, 0, encodeShortcutPayload(1, wrongPath, []byte("v"))))
	_ = cb.Set(ckRoot[:], wrapDiskNodeValue(2, 0, encodeBranchPayload(badLeft, badRight)))
	_ = cb.Commit(false)
	_ = cb.Close()

	for i := uint32(0); i < 256; i++ {
		qk := makeCommittedAcctKey(0x02, 5000+i, 0x03)
		qp := LeafPath(qk)
		if PathBit(qp, 0) != PathBit(wrongPath, 0) {
			if _, _, _, err := corruptTree.ProveAtRoot(badRoot, qk); !errors.Is(err, ErrCorruptSMTNode) {
				t.Fatalf("wrong-branch shortcut ProveAtRoot err = %v, want ErrCorruptSMTNode", err)
			}
			if _, _, err := corruptTree.GetAtRoot(badRoot, qk); !errors.Is(err, ErrCorruptSMTNode) {
				t.Fatalf("wrong-branch shortcut GetAtRoot err = %v, want ErrCorruptSMTNode", err)
			}
			break
		}
	}
}

func FuzzVerifySMTProof(f *testing.F) {
	var root [32]byte
	root[0] = 0x42
	f.Add(root[:], makeCommittedAcctKey(0x02, 1, 0x03), []byte("value"), make([]byte, 32))
	f.Add(make([]byte, 32), []byte{}, []byte{}, make([]byte, 32))

	f.Fuzz(func(t *testing.T, rootBytes, key, val, rawProof []byte) {
		var r types.Hash
		copy(r[:], rootBytes)
		inc := VerifySMTInclusionBytes(r, key, val, rawProof)
		nonInc := VerifySMTNonInclusionBytes(r, key, rawProof)
		if inc && nonInc {
			t.Fatalf("key %x simultaneously verified inclusion and non-inclusion under root %s", key, r)
		}
		if (inc || nonInc) && !IsSMTV1CommittedKey(key) {
			t.Fatalf("excluded key %x verified under root %s", key, r)
		}
	})
}

func BenchmarkBuild100kKeys(b *testing.B) {
	const numKeys = 100_000
	muts := make([]Mutation, numKeys)
	val := bytes.Repeat([]byte{0x5a}, 32)
	for i := 0; i < numKeys; i++ {
		muts[i] = Mutation{
			Key:   makeCommittedAcctKey(0x02, uint32(i), 0x03),
			Value: val,
		}
	}

	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		eng := storage.NewMemEngine()
		tr, err := OpenTree(eng, TreeOptions{})
		if err != nil {
			b.Fatal(err)
		}
		ops := prepareSortedOps(muts)
		staged, root, err := tr.stageSortedOpsFromRoot(EmptyHash, true, ops)
		if err != nil || root == EmptyHash || staged.NodeCount() == 0 {
			b.Fatalf("stageSortedOpsFromRoot failed: root=%s err=%v", root, err)
		}
		_ = eng.Close()
	}
}
