package pipeline_test

import (
	"context"
	"crypto/ed25519"
	"encoding/binary"
	"errors"
	"io"
	"slices"
	"sync/atomic"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// readCountingEngine wraps a KVEngine and counts every point Get executed on
// the engine or any snapshot created from it (omitting optional PrefixedKVReader
// / PrefixedKVViewer interfaces so FrontierView.Get routes through Get).
type readCountingEngine struct {
	base storage.KVEngine
	gets atomic.Int64
}

func newReadCountingEngine() *readCountingEngine {
	return &readCountingEngine{base: storage.NewMemEngine()}
}

func (e *readCountingEngine) Get(key []byte) ([]byte, io.Closer, error) {
	e.gets.Add(1)
	return e.base.Get(key)
}

func (e *readCountingEngine) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	return e.base.NewIter(lower, upper)
}

func (e *readCountingEngine) NewSnapshot() storage.KVSnapshot {
	return &readCountingSnapshot{snap: e.base.NewSnapshot(), gets: &e.gets}
}

func (e *readCountingEngine) NewBatch() storage.KVBatch       { return e.base.NewBatch() }
func (e *readCountingEngine) Compact(start, end []byte) error { return e.base.Compact(start, end) }
func (e *readCountingEngine) Flush() error                    { return e.base.Flush() }
func (e *readCountingEngine) Close() error                    { return e.base.Close() }

type readCountingSnapshot struct {
	snap storage.KVSnapshot
	gets *atomic.Int64
}

func (s *readCountingSnapshot) Get(key []byte) ([]byte, io.Closer, error) {
	s.gets.Add(1)
	return s.snap.Get(key)
}

func (s *readCountingSnapshot) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	return s.snap.NewIter(lower, upper)
}

func (s *readCountingSnapshot) Close() error { return s.snap.Close() }

func testUserAddr(id uint32) types.Address {
	var a types.Address
	a[0] = types.UserAddrByte
	binary.BigEndian.PutUint32(a[16:20], id+1)
	return a
}

func testHash(tag byte, id uint32) types.Hash {
	var h types.Hash
	h[0] = tag
	binary.BigEndian.PutUint32(h[28:32], id+1)
	return h
}

func testZTS(id uint32) types.ZenonTokenStandard {
	var z types.ZenonTokenStandard
	z[0] = 0x5a
	binary.BigEndian.PutUint32(z[6:10], id+1)
	return z
}

func testAccountFrontierKey(addr types.Address) []byte {
	k := make([]byte, 1+types.AddressSize+1)
	k[0] = chain.PrefixMomentumAccountStore
	copy(k[1:], addr[:])
	k[1+types.AddressSize] = chain.KeyFrontierIdentifier
	return k
}

func testAccountBalanceKey(addr types.Address, zts types.ZenonTokenStandard) []byte {
	k := make([]byte, 1+types.AddressSize+1+types.ZTSSize)
	k[0] = chain.PrefixMomentumAccountStore
	copy(k[1:], addr[:])
	k[1+types.AddressSize] = chain.PrefixAccountBalance
	copy(k[1+types.AddressSize+1:], zts[:])
	return k
}

func testMailboxSeqNumKey(addr types.Address) []byte {
	k := make([]byte, 1+types.AddressSize+1)
	k[0] = chain.PrefixMomentumAccountMailbox
	copy(k[1:], addr[:])
	k[1+types.AddressSize] = chain.KeyMailboxSequencerNumInserted
	return k
}

func testHeaderByHashKey(h types.Hash) []byte {
	k := make([]byte, 1+types.HashSize)
	k[0] = chain.PrefixMomentumAccountHeaderByHash
	copy(k[1:], h[:])
	return k
}

func makeSignedDetailedMomentum(
	producer testKey,
	height uint64,
	blocks []*nom.AccountBlock,
) *nom.DetailedMomentum {
	ordered := make([]*nom.AccountBlock, len(blocks))
	copy(ordered, blocks)
	slices.SortFunc(ordered, func(a, b *nom.AccountBlock) int {
		return a.Header().Cmp(b.Header())
	})
	m := &nom.Momentum{
		Version:         1,
		ChainIdentifier: common.AlphanetParams().ChainIdentifier(),
		Height:          height,
		PreviousHash:    testHash(0xaa, uint32(height)),
		TimestampUnix:   testGenesisTs + height*10,
		Content:         nom.NewMomentumContent(ordered),
		PublicKey:       append([]byte(nil), producer.pub...),
	}
	m.Hash = m.ComputeHash()
	m.Signature = ed25519.Sign(producer.priv, m.Hash[:])
	return &nom.DetailedMomentum{
		Momentum:      m,
		AccountBlocks: ordered,
	}
}

func makeSignedUserSend(t *testing.T, k testKey, to types.Address, height uint64) *nom.AccountBlock {
	t.Helper()
	blk := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      common.AlphanetParams().ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               height,
		MomentumAcknowledged: types.HashHeight{Hash: testHash(0x11, 1), Height: 1},
		Address:              k.addr,
		ToAddress:            to,
		Amount:               common.FromUint64(1),
		TokenStandard:        types.ZnnTokenStandard,
		FusedPlasma:          21_000,
	}
	if height > 1 {
		blk.PreviousHash = testHash(0x22, uint32(height))
	}
	return signUserBlock(t, k, blk)
}

func makeValidContractSendDesc(contractAddr, toAddr types.Address, zts types.ZenonTokenStandard, height uint64) *nom.AccountBlock {
	desc := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      common.AlphanetParams().ChainIdentifier(),
		BlockType:            nom.BlockTypeContractSend,
		Height:               height,
		MomentumAcknowledged: types.HashHeight{Hash: testHash(0x11, 1), Height: 1},
		Address:              contractAddr,
		ToAddress:            toAddr,
		Amount:               common.FromUint64(10),
		TokenStandard:        zts,
	}
	if height > 1 {
		desc.PreviousHash = testHash(0x33, uint32(height))
	}
	desc.Hash = desc.ComputeHash()
	return desc
}

func makeContractReceiveRoot(contractAddr types.Address, fromHash types.Hash, descendants []*nom.AccountBlock) *nom.AccountBlock {
	root := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      common.AlphanetParams().ChainIdentifier(),
		BlockType:            nom.BlockTypeContractReceive,
		Height:               10,
		PreviousHash:         testHash(0x44, 1),
		MomentumAcknowledged: types.HashHeight{Hash: testHash(0x11, 1), Height: 1},
		Address:              contractAddr,
		FromBlockHash:        fromHash,
		DescendantBlocks:     descendants,
	}
	root.Hash = root.ComputeHash()
	return root
}

// buildNestedChain constructs a chain of depth blocks where each node has the
// next node as its sole descendant (root -> d_0 -> d_1 -> ... -> d_{depth-1}).
func buildNestedChain(depth int, makeNode func(i int) *nom.AccountBlock) []*nom.AccountBlock {
	nodes := make([]*nom.AccountBlock, depth)
	for i := depth - 1; i >= 0; i-- {
		n := makeNode(i)
		if i+1 < depth {
			n.DescendantBlocks = []*nom.AccountBlock{nodes[i+1]}
		}
		n.Hash = n.ComputeHash()
		nodes[i] = n
	}
	return nodes
}

// runBothPreverifyPaths runs Stage-2 preverify on both the serial
// PreverifyDetailedMomentum path (<64 top-level blocks) and the parallel
// preverifyDetailedMomentumParallel path (>=64 top-level blocks, 4 workers).
func runBothPreverifyPaths(
	t *testing.T,
	producer testKey,
	height uint64,
	subjectBlocks []*nom.AccountBlock,
	check func(t *testing.T, mode string, res *pipeline.PreverifiedDetailed, fillers []*nom.AccountBlock),
) {
	t.Helper()
	params := common.AlphanetParams()

	// 1. Serial path: PreverifyDetailedMomentum directly (len < 64).
	t.Run("serial", func(t *testing.T) {
		dm := makeSignedDetailedMomentum(producer, height, subjectBlocks)
		res := pipeline.PreverifyDetailedMomentum(dm, params)
		if res == nil || res.Preverified == nil {
			t.Fatalf("serial PreverifyDetailedMomentum returned nil result")
		}
		if res.StructErr != nil {
			t.Fatalf("serial unexpected StructErr: %v", res.StructErr)
		}
		if !res.Preverified.HashOK || !res.Preverified.SigOK {
			t.Fatalf("serial momentum preverify failed: HashOK=%v SigOK=%v", res.Preverified.HashOK, res.Preverified.SigOK)
		}
		check(t, "serial", res, nil)
	})

	// 2. Parallel single-momentum path: PreverifyBatch with 1 momentum carrying
	//    >= 64 top-level blocks and workers=4 (exercises preverifyDetailedMomentumParallel).
	t.Run("parallel", func(t *testing.T) {
		fillerKey := makeKey(120)
		fillerTo := testUserAddr(9999)
		fillers := make([]*nom.AccountBlock, 64)
		for i := range fillers {
			fillers[i] = makeSignedUserSend(t, fillerKey, fillerTo, uint64(i+1))
		}
		all := make([]*nom.AccountBlock, 0, len(subjectBlocks)+len(fillers))
		all = append(all, subjectBlocks...)
		all = append(all, fillers...)

		dm := makeSignedDetailedMomentum(producer, height, all)
		batchRes, err := pipeline.PreverifyBatch(context.Background(), []*nom.DetailedMomentum{dm}, 4, params)
		if err != nil {
			t.Fatalf("parallel PreverifyBatch: %v", err)
		}
		if len(batchRes) != 1 || batchRes[0] == nil || batchRes[0].Preverified == nil {
			t.Fatalf("parallel PreverifyBatch returned unexpected result: %+v", batchRes)
		}
		if batchRes[0].StructErr != nil {
			t.Fatalf("parallel unexpected StructErr: %v", batchRes[0].StructErr)
		}
		if !batchRes[0].Preverified.HashOK || !batchRes[0].Preverified.SigOK {
			t.Fatalf("parallel momentum preverify failed: HashOK=%v SigOK=%v", batchRes[0].Preverified.HashOK, batchRes[0].Preverified.SigOK)
		}
		check(t, "parallel", batchRes[0], fillers)
	})
}

// TestLUP61_Stage2PreverifyBoundsDescendantTraversal verifies that both
// PreverifyDetailedMomentum and preverifyDetailedMomentumParallel:
//   - never traverse descendants of non-ContractReceive roots;
//   - never traverse descendants of non-embedded ContractReceive roots;
//   - never recurse past depth 1 on deeply nested ContractReceive chains;
//   - only preverify depth-1 leaf embedded ContractSend descendants for the
//     same contract address when contractReceiveRules is active (>= 14,567,887);
//   - cap flat depth-1 descendant fan-out per ContractReceive root;
//   - skip account-block preverify on StructErr / !HashOK / !SigOK.
func TestLUP61_Stage2PreverifyBoundsDescendantTraversal(t *testing.T) {
	producer := makeKey(101)
	attacker := makeKey(102)
	const (
		preRulesHeight  = uint64(100)
		postRulesHeight = vmerr.ContractReceiveRulesHeight
	)

	t.Run("non-ContractReceive-root-deep-descendant-chain", func(t *testing.T) {
		const depth = 2000
		for _, rootCase := range []struct {
			name      string
			blockType uint64
		}{
			{"UserSend", nom.BlockTypeUserSend},
			{"UserReceive", nom.BlockTypeUserReceive},
		} {
			t.Run(rootCase.name, func(t *testing.T) {
				descChain := buildNestedChain(depth, func(i int) *nom.AccountBlock {
					return &nom.AccountBlock{
						Version:         1,
						ChainIdentifier: 1,
						BlockType:       nom.BlockTypeUserSend,
						Height:          uint64(i + 1),
						Address:         testUserAddr(uint32(i)),
						ToAddress:       testUserAddr(uint32(i + 10_000)),
						Difficulty:      1 << 20, // fake PoW that would burn CPU if checked
						PublicKey:       append([]byte(nil), attacker.pub...),
						Signature:       make([]byte, ed25519.SignatureSize),
					}
				})
				userRoot := makeSignedUserSend(t, attacker, testUserAddr(1), 1)
				userRoot.BlockType = rootCase.blockType
				if rootCase.blockType == nom.BlockTypeUserReceive {
					userRoot.ToAddress = types.ZeroAddress
					userRoot.TokenStandard = types.ZeroTokenStandard
					userRoot.Amount = common.ZeroUint256()
					userRoot.FromBlockHash = testHash(0x51, 1)
				}
				userRoot.DescendantBlocks = []*nom.AccountBlock{descChain[0]}
				userRoot.Hash = userRoot.ComputeHash()
				userRoot.Signature = ed25519.Sign(attacker.priv, userRoot.Hash[:])

				for _, tc := range []struct {
					name   string
					height uint64
				}{
					{"pre-contractReceiveRules", preRulesHeight},
					{"post-contractReceiveRules", postRulesHeight},
				} {
					t.Run(tc.name, func(t *testing.T) {
						runBothPreverifyPaths(t, producer, tc.height, []*nom.AccountBlock{userRoot}, func(t *testing.T, mode string, res *pipeline.PreverifiedDetailed, fillers []*nom.AccountBlock) {
							if _, ok := res.Preverified.Blocks[userRoot]; ok {
								t.Fatalf("%s: invalid %s root carrying descendants must not be preverified", mode, rootCase.name)
							}
							for i, d := range descChain {
								if _, ok := res.Preverified.Blocks[d]; ok {
									t.Fatalf("%s: descendant %d under %s root must not be preverified", mode, i, rootCase.name)
								}
							}
							if len(res.Preverified.Blocks) != len(fillers) {
								t.Fatalf("%s: preverified block count = %d, want %d (fillers only)", mode, len(res.Preverified.Blocks), len(fillers))
							}
						})
					})
				}
			})
		}
	})

	t.Run("non-embedded-ContractReceive-root-skipped", func(t *testing.T) {
		validDesc := makeValidContractSendDesc(types.PillarContract, types.TokenContract, types.QsrTokenStandard, 1)
		badRoot := makeContractReceiveRoot(attacker.addr, testHash(0x55, 1), []*nom.AccountBlock{validDesc})
		badRoot.PublicKey = append([]byte(nil), attacker.pub...)
		badRoot.Signature = make([]byte, ed25519.SignatureSize)
		badRoot.Difficulty = 1 << 20

		runBothPreverifyPaths(t, producer, postRulesHeight, []*nom.AccountBlock{badRoot}, func(t *testing.T, mode string, res *pipeline.PreverifiedDetailed, fillers []*nom.AccountBlock) {
			if _, ok := res.Preverified.Blocks[badRoot]; ok {
				t.Fatalf("%s: non-embedded ContractReceive root must not be preverified", mode)
			}
			if _, ok := res.Preverified.Blocks[validDesc]; ok {
				t.Fatalf("%s: descendant under non-embedded ContractReceive root must not be preverified", mode)
			}
			if len(res.Preverified.Blocks) != len(fillers) {
				t.Fatalf("%s: preverified block count = %d, want %d", mode, len(res.Preverified.Blocks), len(fillers))
			}
		})
	})

	t.Run("deep-ContractReceive-chain-never-recurses", func(t *testing.T) {
		const depth = 2000
		nestedCRs := buildNestedChain(depth, func(i int) *nom.AccountBlock {
			return &nom.AccountBlock{
				Version:         1,
				ChainIdentifier: 1,
				BlockType:       nom.BlockTypeContractReceive,
				Height:          uint64(i + 1),
				Address:         types.PillarContract,
				FromBlockHash:   testHash(0x66, uint32(i)),
			}
		})
		root := makeContractReceiveRoot(types.PillarContract, testHash(0x66, 9999), []*nom.AccountBlock{nestedCRs[0]})

		for _, tc := range []struct {
			name   string
			height uint64
		}{
			{"pre-contractReceiveRules", preRulesHeight},
			{"post-contractReceiveRules", postRulesHeight},
		} {
			t.Run(tc.name, func(t *testing.T) {
				runBothPreverifyPaths(t, producer, tc.height, []*nom.AccountBlock{root}, func(t *testing.T, mode string, res *pipeline.PreverifiedDetailed, fillers []*nom.AccountBlock) {
					pv, ok := res.Preverified.Blocks[root]
					if !ok || !pv.HashOK {
						t.Fatalf("%s: embedded ContractReceive root should be preverified with HashOK=true, got ok=%v pv=%+v", mode, ok, pv)
					}
					for i, d := range nestedCRs {
						if _, ok := res.Preverified.Blocks[d]; ok {
							t.Fatalf("%s: nested ContractReceive descendant %d must not be preverified", mode, i)
						}
					}
					if len(res.Preverified.Blocks) != 1+len(fillers) {
						t.Fatalf("%s: preverified block count = %d, want %d", mode, len(res.Preverified.Blocks), 1+len(fillers))
					}
				})
			})
		}
	})

	t.Run("ContractReceive-depth1-filtering-and-depth2-bound", func(t *testing.T) {
		validLeaf := makeValidContractSendDesc(types.PillarContract, types.TokenContract, types.QsrTokenStandard, 1)

		// Non-embedded UserSend descendant (must never trigger Ed25519/PoW/hash).
		userSendDesc := &nom.AccountBlock{
			Version:         1,
			ChainIdentifier: 1,
			BlockType:       nom.BlockTypeUserSend,
			Height:          2,
			Address:         attacker.addr,
			ToAddress:       testUserAddr(2),
			Difficulty:      1 << 20,
			PublicKey:       append([]byte(nil), attacker.pub...),
			Signature:       make([]byte, ed25519.SignatureSize),
		}
		userSendDesc.Hash = userSendDesc.ComputeHash()

		// Non-embedded ContractSend descendant (must never be preverified).
		userContractSendDesc := &nom.AccountBlock{
			Version:         1,
			ChainIdentifier: 1,
			BlockType:       nom.BlockTypeContractSend,
			Height:          3,
			Address:         attacker.addr,
			ToAddress:       testUserAddr(3),
			Difficulty:      1 << 20,
			PublicKey:       append([]byte(nil), attacker.pub...),
			Signature:       make([]byte, ed25519.SignatureSize),
		}
		userContractSendDesc.Hash = userContractSendDesc.ComputeHash()

		// Different embedded contract address ContractSend descendant (must not be preverified).
		otherContractDesc := makeValidContractSendDesc(types.TokenContract, testUserAddr(4), types.ZnnTokenStandard, 4)

		// Depth-1 embedded ContractSend carrying a depth-2..depth-500 chain.
		deepSub := buildNestedChain(500, func(i int) *nom.AccountBlock {
			return &nom.AccountBlock{
				Version:         1,
				ChainIdentifier: 1,
				BlockType:       nom.BlockTypeContractSend,
				Height:          uint64(i + 10),
				Address:         types.PillarContract,
				ToAddress:       testUserAddr(uint32(i + 100)),
				TokenStandard:   types.ZnnTokenStandard,
			}
		})
		nonLeafContractSend := makeValidContractSendDesc(types.PillarContract, testUserAddr(5), types.ZnnTokenStandard, 5)
		nonLeafContractSend.DescendantBlocks = []*nom.AccountBlock{deepSub[0]}
		nonLeafContractSend.Hash = nonLeafContractSend.ComputeHash()

		root := makeContractReceiveRoot(types.PillarContract, testHash(0x77, 1), []*nom.AccountBlock{
			userSendDesc,
			userContractSendDesc,
			otherContractDesc,
			nonLeafContractSend,
			validLeaf,
		})

		// Post-14,567,887: root + validLeaf ONLY.
		t.Run("post-contractReceiveRules", func(t *testing.T) {
			runBothPreverifyPaths(t, producer, postRulesHeight, []*nom.AccountBlock{root}, func(t *testing.T, mode string, res *pipeline.PreverifiedDetailed, fillers []*nom.AccountBlock) {
				if pv, ok := res.Preverified.Blocks[root]; !ok || !pv.HashOK {
					t.Fatalf("%s: root missing or HashOK=false", mode)
				}
				if pv, ok := res.Preverified.Blocks[validLeaf]; !ok || !pv.HashOK {
					t.Fatalf("%s: valid depth-1 embedded ContractSend descendant should be preverified post-14,567,887", mode)
				}
				for name, bad := range map[string]*nom.AccountBlock{
					"userSendDesc":         userSendDesc,
					"userContractSendDesc": userContractSendDesc,
					"otherContractDesc":    otherContractDesc,
					"nonLeafContractSend":  nonLeafContractSend,
					"depth2":               deepSub[0],
					"depth500":             deepSub[len(deepSub)-1],
				} {
					if _, ok := res.Preverified.Blocks[bad]; ok {
						t.Fatalf("%s: %s must not be preverified", mode, name)
					}
				}
				if len(res.Preverified.Blocks) != 2+len(fillers) {
					t.Fatalf("%s: preverified block count = %d, want %d", mode, len(res.Preverified.Blocks), 2+len(fillers))
				}
			})
		})

		// Pre-14,567,887: root ONLY (validLeaf skipped since contractReceiveRules == false).
		t.Run("pre-contractReceiveRules", func(t *testing.T) {
			runBothPreverifyPaths(t, producer, preRulesHeight, []*nom.AccountBlock{root}, func(t *testing.T, mode string, res *pipeline.PreverifiedDetailed, fillers []*nom.AccountBlock) {
				if pv, ok := res.Preverified.Blocks[root]; !ok || !pv.HashOK {
					t.Fatalf("%s: root missing or HashOK=false", mode)
				}
				if _, ok := res.Preverified.Blocks[validLeaf]; ok {
					t.Fatalf("%s: depth-1 ContractSend descendant must not be preverified pre-14,567,887", mode)
				}
				if len(res.Preverified.Blocks) != 1+len(fillers) {
					t.Fatalf("%s: preverified block count = %d, want %d", mode, len(res.Preverified.Blocks), 1+len(fillers))
				}
			})
		})
	})

	t.Run("flat-wide-depth1-ContractSend-fanout-capped", func(t *testing.T) {
		const wide = 500
		descs := make([]*nom.AccountBlock, wide)
		for i := range descs {
			descs[i] = makeValidContractSendDesc(types.PillarContract, types.TokenContract, testZTS(uint32(i)), uint64(i+1))
		}
		root := makeContractReceiveRoot(types.PillarContract, testHash(0x88, 1), descs)

		runBothPreverifyPaths(t, producer, postRulesHeight, []*nom.AccountBlock{root}, func(t *testing.T, mode string, res *pipeline.PreverifiedDetailed, fillers []*nom.AccountBlock) {
			// Cap is 64 depth-1 descendants per root (+ 1 root + fillers).
			want := 1 + 64 + len(fillers)
			if len(res.Preverified.Blocks) != want {
				t.Fatalf("%s: preverified block count = %d, want exact capped bound %d", mode, len(res.Preverified.Blocks), want)
			}
			if _, ok := res.Preverified.Blocks[descs[0]]; !ok {
				t.Fatalf("%s: first valid depth-1 descendant should be preverified", mode)
			}
			if _, ok := res.Preverified.Blocks[descs[wide-1]]; ok {
				t.Fatalf("%s: descendant beyond per-root cap must not be preverified", mode)
			}
		})
	})

	t.Run("skip-account-blocks-on-StructErr-HashInvalid-SigInvalid", func(t *testing.T) {
		for _, path := range []struct {
			name   string
			blocks int
		}{
			{"serial", 4},
			{"parallel", 64},
		} {
			t.Run(path.name, func(t *testing.T) {
				params := common.AlphanetParams()
				makeBlocks := func() []*nom.AccountBlock {
					blks := make([]*nom.AccountBlock, path.blocks)
					for i := range blks {
						blks[i] = makeSignedUserSend(t, attacker, testUserAddr(uint32(i+1)), uint64(i+1))
					}
					return blks
				}
				runPreverify := func(dm *nom.DetailedMomentum) *pipeline.PreverifiedDetailed {
					if path.blocks < 64 {
						return pipeline.PreverifyDetailedMomentum(dm, params)
					}
					res, err := pipeline.PreverifyBatch(context.Background(), []*nom.DetailedMomentum{dm}, 4, params)
					if err != nil {
						t.Fatalf("PreverifyBatch: %v", err)
					}
					return res[0]
				}

				// 1. StructErr != nil (mismatched Content)
				dmStruct := makeSignedDetailedMomentum(producer, postRulesHeight, makeBlocks())
				dmStruct.Momentum.Content = dmStruct.Momentum.Content[:1]
				dmStruct.Momentum.Hash = dmStruct.Momentum.ComputeHash()
				dmStruct.Momentum.Signature = ed25519.Sign(producer.priv, dmStruct.Momentum.Hash[:])
				if res := runPreverify(dmStruct); res.StructErr == nil || len(res.Preverified.Blocks) != 0 {
					t.Fatalf("StructErr case: StructErr=%v len(Blocks)=%d, want non-nil err and 0 blocks", res.StructErr, len(res.Preverified.Blocks))
				}

				// 2. !pm.HashOK
				dmBadHash := makeSignedDetailedMomentum(producer, postRulesHeight, makeBlocks())
				dmBadHash.Momentum.Hash[0] ^= 0xff
				if res := runPreverify(dmBadHash); res.Preverified.HashOK || len(res.Preverified.Blocks) != 0 {
					t.Fatalf("bad Hash case: HashOK=%v len(Blocks)=%d, want false and 0 blocks", res.Preverified.HashOK, len(res.Preverified.Blocks))
				}

				// 3. !pm.SigOK
				dmBadSig := makeSignedDetailedMomentum(producer, postRulesHeight, makeBlocks())
				dmBadSig.Momentum.Signature[0] ^= 0xff
				if res := runPreverify(dmBadSig); !res.Preverified.HashOK || res.Preverified.SigOK || len(res.Preverified.Blocks) != 0 {
					t.Fatalf("bad Sig case: HashOK=%v SigOK=%v len(Blocks)=%d, want true/false and 0 blocks",
						res.Preverified.HashOK, res.Preverified.SigOK, len(res.Preverified.Blocks))
				}
			})
		}
	})
}

// TestLUP61_Stage3PrefetchBoundsDescendantTraversal verifies that PrefetchBatch
// and Pipeline.PrefetchPreverified do not amplify KVEngine reads via nested or
// invalid DescendantBlocks, while still warming depth-1 embedded ContractSend
// balance and embedded receiver mailbox keys.
func TestLUP61_Stage3PrefetchBoundsDescendantTraversal(t *testing.T) {
	producer := makeKey(111)
	attacker := makeKey(112)

	nomEng := newReadCountingEngine()
	cacheEng := storage.NewMemEngine()
	node := newTestNodeWithEngines(t, []testKey{attacker}, nomEng, cacheEng)
	defer node.close()

	pipe, err := pipeline.New(pipeline.Config{
		MomentumPool:     node.mp,
		NomStore:         node.nomStore,
		HotCache:         node.hotCache,
		MomentumVM:       node.mvm,
		SealVerifier:     nopSealVerifier{},
		Params:           node.params,
		Clock:            node.clock,
		PreverifyWorkers: 4,
		PrefetchWorkers:  4,
	})
	if err != nil {
		t.Fatalf("pipeline.New: %v", err)
	}

	view := node.nomStore.AcquireView()
	if view == nil {
		t.Fatal("AcquireView returned nil")
	}
	defer view.Release()

	t.Run("non-ContractReceive-root-deep-descendant-chain", func(t *testing.T) {
		const depth = 2000
		descChain := buildNestedChain(depth, func(i int) *nom.AccountBlock {
			return &nom.AccountBlock{
				Version:         1,
				ChainIdentifier: 1,
				BlockType:       nom.BlockTypeUserSend,
				Height:          uint64(i + 1),
				Address:         testUserAddr(uint32(i + 100)),
				ToAddress:       testUserAddr(uint32(i + 20_000)),
				TokenStandard:   testZTS(uint32(i + 100)),
				FromBlockHash:   testHash(0x91, uint32(i)),
			}
		})
		userRoot := makeSignedUserSend(t, attacker, testUserAddr(1), 1)
		userRoot.DescendantBlocks = []*nom.AccountBlock{descChain[0]}
		userRoot.Hash = userRoot.ComputeHash()
		userRoot.Signature = ed25519.Sign(attacker.priv, userRoot.Hash[:])

		dm := makeSignedDetailedMomentum(producer, 2, []*nom.AccountBlock{userRoot})

		before := nomEng.gets.Load()
		ra, err := pipeline.PrefetchBatch(context.Background(), view, []*nom.DetailedMomentum{dm}, 4)
		reads := nomEng.gets.Load() - before
		if err != nil {
			t.Fatalf("PrefetchBatch: %v", err)
		}
		// Only the 2 baseline keys (KeyFrontierIdentifier + PlasmaVars); zero
		// reads for the invalid UserSend root or any of its 2,000 descendants.
		if reads > 4 || ra.Len() > 4 {
			t.Fatalf("Stage-3 prefetch amplified reads on UserSend descendant chain: reads=%d cached=%d, want <= 4", reads, ra.Len())
		}
		for _, idx := range []int{0, 1, depth / 2, depth - 1} {
			if _, _, cached := ra.Get(testAccountFrontierKey(descChain[idx].Address)); cached {
				t.Fatalf("descendant %d address must not be prefetched", idx)
			}
			if _, _, cached := ra.Get(testHeaderByHashKey(descChain[idx].FromBlockHash)); cached {
				t.Fatalf("descendant %d FromBlockHash must not be prefetched", idx)
			}
		}
	})

	t.Run("deep-ContractReceive-chain-never-recurses", func(t *testing.T) {
		const depth = 2000
		nestedCRs := buildNestedChain(depth, func(i int) *nom.AccountBlock {
			return &nom.AccountBlock{
				Version:         1,
				ChainIdentifier: 1,
				BlockType:       nom.BlockTypeContractReceive,
				Height:          uint64(i + 1),
				Address:         types.TokenContract,
				FromBlockHash:   testHash(0x92, uint32(i)),
			}
		})
		rootFrom := testHash(0x92, 99999)
		root := makeContractReceiveRoot(types.PillarContract, rootFrom, []*nom.AccountBlock{nestedCRs[0]})
		dm := makeSignedDetailedMomentum(producer, 2, []*nom.AccountBlock{root})

		before := nomEng.gets.Load()
		ra, err := pipeline.PrefetchBatch(context.Background(), view, []*nom.DetailedMomentum{dm}, 4)
		reads := nomEng.gets.Load() - before
		if err != nil {
			t.Fatalf("PrefetchBatch: %v", err)
		}
		// Root ContractReceive warms ~10 keys (2 base + 4 contract + 4 fromHash);
		// depth-2000 nested ContractReceive chain must add ZERO keys/reads.
		if reads > 16 || ra.Len() > 16 {
			t.Fatalf("Stage-3 prefetch amplified reads on nested ContractReceive chain: reads=%d cached=%d, want <= 16", reads, ra.Len())
		}
		if _, _, cached := ra.Get(testAccountFrontierKey(types.PillarContract)); !cached {
			t.Fatal("root ContractReceive frontier key should be prefetched")
		}
		if _, _, cached := ra.Get(testHeaderByHashKey(rootFrom)); !cached {
			t.Fatal("root ContractReceive FromBlockHash header key should be prefetched")
		}
		for _, idx := range []int{0, 1, depth / 2, depth - 1} {
			if _, _, cached := ra.Get(testHeaderByHashKey(nestedCRs[idx].FromBlockHash)); cached {
				t.Fatalf("nested ContractReceive %d FromBlockHash must not be prefetched", idx)
			}
		}
	})

	t.Run("ContractReceive-valid-depth1-warmed-invalid-and-depth2-ignored", func(t *testing.T) {
		userRecipient := testUserAddr(555)
		validToEmbedded := makeValidContractSendDesc(types.PillarContract, types.TokenContract, types.QsrTokenStandard, 1)
		validToUser := makeValidContractSendDesc(types.PillarContract, userRecipient, types.ZnnTokenStandard, 2)

		badUserDesc := &nom.AccountBlock{
			Version:       1,
			BlockType:     nom.BlockTypeUserSend,
			Height:        3,
			Address:       testUserAddr(777),
			ToAddress:     testUserAddr(778),
			TokenStandard: testZTS(777),
			FromBlockHash: testHash(0x93, 777),
		}
		badUserDesc.Hash = badUserDesc.ComputeHash()

		depth2 := &nom.AccountBlock{
			Version:       1,
			BlockType:     nom.BlockTypeContractSend,
			Height:        4,
			Address:       types.PillarContract,
			ToAddress:     types.SwapContract,
			TokenStandard: testZTS(888),
		}
		depth2.Hash = depth2.ComputeHash()

		nonLeafDesc := makeValidContractSendDesc(types.PillarContract, types.StakeContract, testZTS(887), 5)
		nonLeafDesc.DescendantBlocks = []*nom.AccountBlock{depth2}
		nonLeafDesc.Hash = nonLeafDesc.ComputeHash()

		root := makeContractReceiveRoot(types.PillarContract, testHash(0x93, 1), []*nom.AccountBlock{
			badUserDesc,
			nonLeafDesc,
			validToEmbedded,
			validToUser,
		})
		dm := makeSignedDetailedMomentum(producer, 2, []*nom.AccountBlock{root})

		ra, err := pipeline.PrefetchBatch(context.Background(), view, []*nom.DetailedMomentum{dm}, 4)
		if err != nil {
			t.Fatalf("PrefetchBatch: %v", err)
		}

		// Valid depth-1 leaf ContractSend descendants warm contract balance and
		// embedded receiver mailbox sequencer keys.
		if _, _, cached := ra.Get(testAccountBalanceKey(types.PillarContract, types.QsrTokenStandard)); !cached {
			t.Fatal("expected valid depth-1 ContractSend QSR balance key to be prefetched")
		}
		if _, _, cached := ra.Get(testAccountBalanceKey(types.PillarContract, types.ZnnTokenStandard)); !cached {
			t.Fatal("expected valid depth-1 ContractSend ZNN balance key to be prefetched")
		}
		if _, _, cached := ra.Get(testMailboxSeqNumKey(types.TokenContract)); !cached {
			t.Fatal("expected valid depth-1 ContractSend embedded ToAddress mailbox seq key to be prefetched")
		}
		// User ToAddress of a ContractSend is not read by ConfirmSend and must not
		// be prefetched (preventing wide-fanout ToAddress read amplification).
		if _, _, cached := ra.Get(testAccountFrontierKey(userRecipient)); cached {
			t.Fatal("user ToAddress frontier of depth-1 ContractSend must not be prefetched")
		}
		// Invalid descendants and depth-2 descendants must not be prefetched.
		if _, _, cached := ra.Get(testAccountFrontierKey(badUserDesc.Address)); cached {
			t.Fatal("non-embedded depth-1 descendant address must not be prefetched")
		}
		if _, _, cached := ra.Get(testAccountBalanceKey(types.PillarContract, testZTS(887))); cached {
			t.Fatal("non-leaf depth-1 descendant carrying depth-2 children must not be prefetched")
		}
		if _, _, cached := ra.Get(testAccountBalanceKey(types.PillarContract, testZTS(888))); cached {
			t.Fatal("depth-2 descendant balance must not be prefetched")
		}
		if _, _, cached := ra.Get(testMailboxSeqNumKey(types.SwapContract)); cached {
			t.Fatal("depth-2 descendant embedded ToAddress must not be prefetched")
		}
	})

	t.Run("flat-wide-depth1-ContractSend-fanout-capped", func(t *testing.T) {
		const wide = 500
		descs := make([]*nom.AccountBlock, wide)
		for i := range descs {
			descs[i] = makeValidContractSendDesc(types.PillarContract, testUserAddr(uint32(i+5000)), testZTS(uint32(i+5000)), uint64(i+1))
		}
		root := makeContractReceiveRoot(types.PillarContract, testHash(0x94, 1), descs)
		dm := makeSignedDetailedMomentum(producer, 2, []*nom.AccountBlock{root})

		before := nomEng.gets.Load()
		ra, err := pipeline.PrefetchBatch(context.Background(), view, []*nom.DetailedMomentum{dm}, 4)
		reads := nomEng.gets.Load() - before
		if err != nil {
			t.Fatalf("PrefetchBatch: %v", err)
		}
		// At most 64 balance keys from depth-1 descendants + ~10 root/base keys.
		if reads > 80 || ra.Len() > 80 {
			t.Fatalf("flat wide ContractSend fanout amplified Stage-3 prefetch: reads=%d cached=%d, want <= 80", reads, ra.Len())
		}
		if _, _, cached := ra.Get(testAccountBalanceKey(types.PillarContract, testZTS(uint32(wide-1+5000)))); cached {
			t.Fatal("descendant beyond per-root cap must not be prefetched")
		}
	})

	t.Run("skip-prefetch-on-StructErr-HashInvalid-SigInvalid", func(t *testing.T) {
		validBlk := makeSignedUserSend(t, attacker, testUserAddr(1), 1)

		// 1. StructErr != nil skipped directly by PrefetchBatch.
		dmStruct := makeSignedDetailedMomentum(producer, 2, []*nom.AccountBlock{validBlk})
		dmStruct.Momentum.Content = nil
		before := nomEng.gets.Load()
		ra, err := pipeline.PrefetchBatch(context.Background(), view, []*nom.DetailedMomentum{dmStruct}, 4)
		reads := nomEng.gets.Load() - before
		if err != nil {
			t.Fatalf("PrefetchBatch(StructErr): %v", err)
		}
		if reads != 0 || ra.Len() != 0 {
			t.Fatalf("PrefetchBatch(StructErr): reads=%d cached=%d, want 0/0", reads, ra.Len())
		}

		// 2. !HashOK and !SigOK skipped by Pipeline.PrefetchPreverified with zero reads.
		for _, tc := range []struct {
			name   string
			mutate func(dm *nom.DetailedMomentum)
		}{
			{"bad-hash", func(dm *nom.DetailedMomentum) { dm.Momentum.Hash[0] ^= 0xff }},
			{"bad-sig", func(dm *nom.DetailedMomentum) { dm.Momentum.Signature[0] ^= 0xff }},
		} {
			t.Run(tc.name, func(t *testing.T) {
				dm := makeSignedDetailedMomentum(producer, 2, []*nom.AccountBlock{validBlk})
				tc.mutate(dm)
				pre, err := pipe.Preverify(context.Background(), []*nom.DetailedMomentum{dm})
				if err != nil {
					t.Fatalf("Preverify: %v", err)
				}
				before := nomEng.gets.Load()
				ra, err := pipe.PrefetchPreverified(context.Background(), pre)
				reads := nomEng.gets.Load() - before
				if err != nil {
					t.Fatalf("PrefetchPreverified: %v", err)
				}
				if reads != 0 || ra != nil {
					t.Fatalf("PrefetchPreverified(%s): reads=%d ra=%v, want 0 and nil", tc.name, reads, ra)
				}
			})
		}
	})
}

// TestLUP61_Stage4ErrorPrecedenceParityWithInvalidDescendants verifies that
// skipping invalid descendants in Stage 2 and Stage 3 preserves 100% identical
// Stage-4 rejection errors between ImportBatch and ImportSerial.
func TestLUP61_Stage4ErrorPrecedenceParityWithInvalidDescendants(t *testing.T) {
	alice := makeKey(130)
	bob := makeKey(131)
	funded := []testKey{alice, bob}

	base := buildSyntheticChain(t, 1, funded)
	dmBase := base[0]

	makeDM := func(t *testing.T, blocks []*nom.AccountBlock) *nom.DetailedMomentum {
		t.Helper()
		m := dmBase.Momentum.Copy()
		m.Content = nom.NewMomentumContent(blocks)
		m.Hash = m.ComputeHash()
		// Re-sign with testNode producer key (makeKey(1)).
		prod := makeKey(1)
		m.PublicKey = append([]byte(nil), prod.pub...)
		m.Signature = ed25519.Sign(prod.priv, m.Hash[:])
		return &nom.DetailedMomentum{
			Momentum:      m,
			AccountBlocks: blocks,
		}
	}

	// 1. UserSend root carrying 500 nested user descendants -> ErrABDescendantMustBeZero.
	// 2. ContractReceive root carrying 500 nested ContractReceive descendants -> identical rejection.
	cases := []struct {
		name      string
		buildBlk  func() *nom.AccountBlock
		wantErrIs error
	}{
		{
			name: "UserSend-with-nested-descendants",
			buildBlk: func() *nom.AccountBlock {
				descChain := buildNestedChain(500, func(i int) *nom.AccountBlock {
					return &nom.AccountBlock{
						Version:         1,
						ChainIdentifier: 1,
						BlockType:       nom.BlockTypeUserSend,
						Height:          uint64(i + 1),
						Address:         testUserAddr(uint32(i + 1)),
						ToAddress:       bob.addr,
						Difficulty:      1 << 20,
						PublicKey:       append([]byte(nil), alice.pub...),
						Signature:       make([]byte, ed25519.SignatureSize),
					}
				})
				badUserRoot := dmBase.AccountBlocks[0].Copy()
				badUserRoot.DescendantBlocks = []*nom.AccountBlock{descChain[0]}
				badUserRoot.Hash = badUserRoot.ComputeHash()
				badUserRoot.Signature = ed25519.Sign(alice.priv, badUserRoot.Hash[:])
				return badUserRoot
			},
			wantErrIs: vmerr.ErrABDescendantMustBeZero,
		},
		{
			name: "ContractReceive-with-nested-ContractReceive-chain",
			buildBlk: func() *nom.AccountBlock {
				nestedCRs := buildNestedChain(500, func(i int) *nom.AccountBlock {
					return &nom.AccountBlock{
						Version:         1,
						ChainIdentifier: 1,
						BlockType:       nom.BlockTypeContractReceive,
						Height:          uint64(i + 1),
						Address:         types.PillarContract,
						FromBlockHash:   testHash(0xaa, uint32(i)),
					}
				})
				return makeContractReceiveRoot(types.PillarContract, testHash(0xaa, 9999), []*nom.AccountBlock{nestedCRs[0]})
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			blk := tc.buildBlk()
			sBatch := []*nom.DetailedMomentum{makeDM(t, []*nom.AccountBlock{blk.Copy()})}
			pBatch := []*nom.DetailedMomentum{makeDM(t, []*nom.AccountBlock{blk.Copy()})}

			sNode := newTestNode(t, funded)
			defer sNode.close()
			pNode := newTestNode(t, funded)
			defer pNode.close()

			sPipe, err := pipeline.New(pipeline.Config{
				MomentumPool: sNode.mp,
				NomStore:     sNode.nomStore,
				MomentumVM:   sNode.mvm,
				SealVerifier: nopSealVerifier{},
				Params:       sNode.params,
				Clock:        sNode.clock,
			})
			if err != nil {
				t.Fatalf("serial pipeline.New: %v", err)
			}
			pPipe, err := pipeline.New(pipeline.Config{
				MomentumPool:     pNode.mp,
				NomStore:         pNode.nomStore,
				HotCache:         pNode.hotCache,
				MomentumVM:       pNode.mvm,
				SealVerifier:     nopSealVerifier{},
				Params:           pNode.params,
				Clock:            pNode.clock,
				PreverifyWorkers: 4,
				PrefetchWorkers:  4,
			})
			if err != nil {
				t.Fatalf("fast pipeline.New: %v", err)
			}

			nowUnix := uint64(sNode.clock.Now().Unix())
			sRes, sErr := sPipe.ImportSerial(context.Background(), sBatch, pipeline.ImportOptions{NowUnix: nowUnix})
			pRes, pErr := pPipe.ImportBatch(context.Background(), pBatch, pipeline.ImportOptions{NowUnix: nowUnix})

			if sErr == nil || pErr == nil {
				t.Fatalf("expected both serial and pipeline to fail: serial=%v pipe=%v", sErr, pErr)
			}
			if tc.wantErrIs != nil {
				if !errors.Is(sErr, tc.wantErrIs) {
					t.Fatalf("ImportSerial err = %v, want %v", sErr, tc.wantErrIs)
				}
				if !errors.Is(pErr, tc.wantErrIs) {
					t.Fatalf("ImportBatch err = %v, want %v", pErr, tc.wantErrIs)
				}
			}
			if sErr.Error() != pErr.Error() {
				t.Fatalf("Stage-4 error mismatch: serial=%q pipe=%q", sErr.Error(), pErr.Error())
			}
			if sRes.Imported != 0 || pRes.Imported != 0 || sRes.FirstFailedIndex != 0 || pRes.FirstFailedIndex != 0 {
				t.Fatalf("result mismatch: serial=%+v pipe=%+v", sRes, pRes)
			}
		})
	}
}
