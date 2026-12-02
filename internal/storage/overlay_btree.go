package storage

// overlayBTree is a lightweight, stdlib-only in-memory B-tree of unique string
// keys (order t = 16: 15..31 keys per node) embedded inside FlatOverlay so
// NewIter(lower, upper) runs in O(log N + matches) instead of O(N).
//
// Small overlays (<= 31 keys, the vast majority of per-tx VM overlays) live
// entirely inside the struct-embedded inlineRoot node with zero extra heap
// allocations.
const (
	btreeOrder   = 16
	btreeMinKeys = btreeOrder - 1   // 15
	btreeMaxKeys = 2*btreeOrder - 1 // 31
	btreeMaxKids = 2 * btreeOrder   // 32
)

type btreeNode struct {
	leaf     bool
	n        int
	keys     [btreeMaxKeys]string
	children [btreeMaxKids]*btreeNode
}

type overlayBTree struct {
	root       *btreeNode
	inlineRoot btreeNode
	count      int
}

func (t *overlayBTree) init() {
	t.inlineRoot = btreeNode{leaf: true}
	t.root = &t.inlineRoot
	t.count = 0
}

func (t *overlayBTree) reset() {
	if t.root != nil && t.root != &t.inlineRoot {
		// Release child pointers so GC reclaims any large tree immediately.
		t.root = nil
	}
	t.inlineRoot = btreeNode{leaf: true}
	t.root = &t.inlineRoot
	t.count = 0
}

// compareStringBytes compares s and b lexicographically without allocating.
func compareStringBytes(s string, b []byte) int {
	n := len(s)
	if len(b) < n {
		n = len(b)
	}
	for i := 0; i < n; i++ {
		if s[i] < b[i] {
			return -1
		}
		if s[i] > b[i] {
			return 1
		}
	}
	if len(s) < len(b) {
		return -1
	}
	if len(s) > len(b) {
		return 1
	}
	return 0
}

// findKeyIndex returns the smallest index i in [0, n.n] such that n.keys[i] >= k.
func (n *btreeNode) findKeyIndex(k string) (int, bool) {
	lo, hi := 0, n.n
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if n.keys[mid] < k {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo, lo < n.n && n.keys[lo] == k
}

// findKeyBytesIndex returns the smallest index i in [0, n.n] such that n.keys[i] >= b.
func (n *btreeNode) findKeyBytesIndex(b []byte) int {
	lo, hi := 0, n.n
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if compareStringBytes(n.keys[mid], b) < 0 {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}

// Insert inserts key k into the B-tree if not already present.
func (t *overlayBTree) Insert(k string) {
	if t.root == nil {
		t.init()
	}
	r := t.root
	if r.n == btreeMaxKeys {
		// When inlineRoot splits for the first time, copy it to a heap node so
		// internal pointers never alias the value-embedded inlineRoot across resets.
		if r == &t.inlineRoot {
			moved := new(btreeNode)
			*moved = t.inlineRoot
			t.inlineRoot = btreeNode{leaf: true}
			r = moved
		}
		newRoot := &btreeNode{leaf: false}
		newRoot.children[0] = r
		newRoot.splitChild(0)
		t.root = newRoot
		if newRoot.insertNonFull(k) {
			t.count++
		}
		return
	}
	if r.insertNonFull(k) {
		t.count++
	}
}

// splitChild splits full child n.children[i] (having btreeMaxKeys keys) into two
// nodes of btreeMinKeys keys each, promoting the median key into n at index i.
func (n *btreeNode) splitChild(i int) {
	y := n.children[i]
	z := &btreeNode{
		leaf: y.leaf,
		n:    btreeMinKeys,
	}
	copy(z.keys[:btreeMinKeys], y.keys[btreeOrder:btreeMaxKeys])
	clear(y.keys[btreeOrder:btreeMaxKeys])
	if !y.leaf {
		copy(z.children[:btreeOrder], y.children[btreeOrder:btreeMaxKids])
		clear(y.children[btreeOrder:btreeMaxKids])
	}
	midKey := y.keys[btreeMinKeys]
	y.keys[btreeMinKeys] = ""
	y.n = btreeMinKeys

	copy(n.children[i+2:n.n+2], n.children[i+1:n.n+1])
	n.children[i+1] = z
	copy(n.keys[i+1:n.n+1], n.keys[i:n.n])
	n.keys[i] = midKey
	n.n++
}

func (n *btreeNode) insertNonFull(k string) bool {
	i, exact := n.findKeyIndex(k)
	if exact {
		return false
	}
	if n.leaf {
		copy(n.keys[i+1:n.n+1], n.keys[i:n.n])
		n.keys[i] = k
		n.n++
		return true
	}
	if n.children[i].n == btreeMaxKeys {
		n.splitChild(i)
		if k == n.keys[i] {
			return false
		}
		if k > n.keys[i] {
			i++
		}
	}
	return n.children[i].insertNonFull(k)
}

// Delete removes key k from the B-tree if present.
func (t *overlayBTree) Delete(k string) {
	if t.root == nil || t.count == 0 {
		return
	}
	if !t.root.deleteKey(k) {
		return
	}
	t.count--
	if t.root.n == 0 && !t.root.leaf {
		t.root = t.root.children[0]
	}
}

func (n *btreeNode) deleteKey(k string) bool {
	idx, exact := n.findKeyIndex(k)
	if exact {
		if n.leaf {
			copy(n.keys[idx:n.n-1], n.keys[idx+1:n.n])
			n.keys[n.n-1] = ""
			n.n--
			return true
		}
		return n.deleteFromInternal(idx)
	}
	if n.leaf {
		return false
	}
	isLast := idx == n.n
	if n.children[idx].n < btreeOrder {
		n.fillChild(idx)
	}
	if isLast && idx > n.n {
		return n.children[idx-1].deleteKey(k)
	}
	return n.children[idx].deleteKey(k)
}

func (n *btreeNode) deleteFromInternal(idx int) bool {
	k := n.keys[idx]
	if n.children[idx].n >= btreeOrder {
		pred := n.children[idx].maxKey()
		n.keys[idx] = pred
		return n.children[idx].deleteKey(pred)
	}
	if n.children[idx+1].n >= btreeOrder {
		succ := n.children[idx+1].minKey()
		n.keys[idx] = succ
		return n.children[idx+1].deleteKey(succ)
	}
	n.mergeChildren(idx)
	return n.children[idx].deleteKey(k)
}

func (n *btreeNode) minKey() string {
	cur := n
	for !cur.leaf {
		cur = cur.children[0]
	}
	return cur.keys[0]
}

func (n *btreeNode) maxKey() string {
	cur := n
	for !cur.leaf {
		cur = cur.children[cur.n]
	}
	return cur.keys[cur.n-1]
}

func (n *btreeNode) fillChild(idx int) {
	if idx > 0 && n.children[idx-1].n >= btreeOrder {
		n.borrowFromPrev(idx)
		return
	}
	if idx < n.n && n.children[idx+1].n >= btreeOrder {
		n.borrowFromNext(idx)
		return
	}
	if idx < n.n {
		n.mergeChildren(idx)
	} else {
		n.mergeChildren(idx - 1)
	}
}

func (n *btreeNode) borrowFromPrev(idx int) {
	child := n.children[idx]
	sibling := n.children[idx-1]

	copy(child.keys[1:child.n+1], child.keys[0:child.n])
	child.keys[0] = n.keys[idx-1]
	if !child.leaf {
		copy(child.children[1:child.n+2], child.children[0:child.n+1])
		child.children[0] = sibling.children[sibling.n]
		sibling.children[sibling.n] = nil
	}
	n.keys[idx-1] = sibling.keys[sibling.n-1]
	sibling.keys[sibling.n-1] = ""
	child.n++
	sibling.n--
}

func (n *btreeNode) borrowFromNext(idx int) {
	child := n.children[idx]
	sibling := n.children[idx+1]

	child.keys[child.n] = n.keys[idx]
	if !child.leaf {
		child.children[child.n+1] = sibling.children[0]
	}
	n.keys[idx] = sibling.keys[0]

	copy(sibling.keys[0:sibling.n-1], sibling.keys[1:sibling.n])
	sibling.keys[sibling.n-1] = ""
	if !sibling.leaf {
		copy(sibling.children[0:sibling.n], sibling.children[1:sibling.n+1])
		sibling.children[sibling.n] = nil
	}
	child.n++
	sibling.n--
}

func (n *btreeNode) mergeChildren(idx int) {
	child := n.children[idx]
	sibling := n.children[idx+1]

	child.keys[btreeMinKeys] = n.keys[idx]
	copy(child.keys[btreeOrder:btreeOrder+sibling.n], sibling.keys[:sibling.n])
	if !child.leaf {
		copy(child.children[btreeOrder:btreeOrder+sibling.n+1], sibling.children[:sibling.n+1])
	}
	child.n += sibling.n + 1

	copy(n.keys[idx:n.n-1], n.keys[idx+1:n.n])
	n.keys[n.n-1] = ""
	copy(n.children[idx+1:n.n], n.children[idx+2:n.n+1])
	n.children[n.n] = nil
	n.n--
}

// Range visits every key k in [lower, upper) in strictly ascending order in
// O(log N + matches) time, stopping immediately if fn returns false or k >= upper.
func (t *overlayBTree) Range(lower, upper []byte, fn func(k string) bool) {
	if t.root == nil || t.count == 0 {
		return
	}
	if upper != nil && len(upper) == 0 {
		return
	}
	if lower != nil && upper != nil {
		// Compare lower and upper without importing bytes.
		n := len(lower)
		if len(upper) < n {
			n = len(upper)
		}
		cmp := 0
		for i := 0; i < n; i++ {
			if lower[i] < upper[i] {
				cmp = -1
				break
			}
			if lower[i] > upper[i] {
				cmp = 1
				break
			}
		}
		if cmp == 0 {
			if len(lower) < len(upper) {
				cmp = -1
			} else if len(lower) > len(upper) {
				cmp = 1
			}
		}
		if cmp >= 0 {
			return
		}
	}
	t.root.rangeWalk(lower, upper, fn)
}

func (n *btreeNode) rangeWalk(lower, upper []byte, fn func(k string) bool) bool {
	start := 0
	if lower != nil {
		start = n.findKeyBytesIndex(lower)
	}
	if n.leaf {
		for i := start; i < n.n; i++ {
			k := n.keys[i]
			if upper != nil && compareStringBytes(k, upper) >= 0 {
				return false
			}
			if !fn(k) {
				return false
			}
		}
		return true
	}
	for i := start; i < n.n; i++ {
		if !n.children[i].rangeWalk(lower, upper, fn) {
			return false
		}
		k := n.keys[i]
		if upper != nil && compareStringBytes(k, upper) >= 0 {
			return false
		}
		if !fn(k) {
			return false
		}
		// Once we've moved past the initial child containing lower, subsequent
		// subtrees are guaranteed >= lower.
		lower = nil
	}
	return n.children[n.n].rangeWalk(lower, upper, fn)
}
