package rpc

import (
	"bytes"
	"encoding/base64"
	"encoding/json"
	"errors"
	"fmt"
	"math/rand/v2"
	"reflect"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/codec/jsonx"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Regression and parity tests for LUP-198 (issue #61): nested descendantBlocks
// must parse in linear time and memory, with results and errors identical to
// the previous per-level json.RawMessage parser, which is kept below as
// legacyParseIncomingAccountBlockJSON and used as the oracle.

var descFixture = strings.NewReplacer(
	"{{addr}}", types.PlasmaContract.String(),
	"{{addr2}}", types.TokenContract.String(),
	"{{hash}}", types.NewHash([]byte("lup-198")).String(),
	"{{zts}}", types.ZnnTokenStandard.String(),
	"{{bigdata}}", base64.StdEncoding.EncodeToString(bytes.Repeat([]byte{0xA5}, 200)),
)

// requireDescendantParity parses raw with both implementations and fails
// unless the block trees, negative-amount flags and errors are identical.
func requireDescendantParity(t testing.TB, name string, raw []byte) (*nom.AccountBlock, error) {
	t.Helper()
	wantBlk, wantNeg, wantErr := legacyParseIncomingAccountBlockJSON(raw)
	gotBlk, gotNeg, gotErr := parseIncomingAccountBlockJSON(raw)
	if !sameParseError(gotErr, wantErr) {
		t.Fatalf("%s: error mismatch\n input: %s\n   got: %#v\n  want: %#v", name, clipJSON(raw), gotErr, wantErr)
	}
	if gotNeg != wantNeg {
		t.Fatalf("%s: negative amount flag = %v, want %v\n input: %s", name, gotNeg, wantNeg, clipJSON(raw))
	}
	if !reflect.DeepEqual(gotBlk, wantBlk) {
		t.Fatalf("%s: block tree mismatch\n input: %s\n   got: %s\n  want: %s", name, clipJSON(raw), dumpBlock(gotBlk), dumpBlock(wantBlk))
	}
	return gotBlk, gotErr
}

func sameParseError(a, b error) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	ra, okA := a.(*RPCError)
	rb, okB := b.(*RPCError)
	if okA != okB {
		return false
	}
	if okA {
		return ra.Code == rb.Code && ra.Message == rb.Message
	}
	return reflect.TypeOf(a) == reflect.TypeOf(b) && a.Error() == b.Error()
}

func clipJSON(raw []byte) string {
	const limit = 600
	if len(raw) > limit {
		return fmt.Sprintf("%s… (%d bytes)", raw[:limit], len(raw))
	}
	return string(raw)
}

func dumpBlock(b *nom.AccountBlock) string {
	if b == nil {
		return "<nil>"
	}
	out, err := json.Marshal(b)
	if err != nil {
		return fmt.Sprintf("%+v", *b)
	}
	return clipJSON(out)
}

// descendantParityCases are hand-written vectors over the valid shapes and the
// malformed shapes whose error text and precedence the P7 suite pins.
var descendantParityCases = []struct {
	name    string
	raw     string
	wantErr string // exact RPCError message, or "" for success
}{
	// Valid shapes.
	{"root only", `{"version":1,"address":"{{addr}}","amount":"10","tokenStandard":"{{zts}}"}`, ""},
	{"one child", `{"version":1,"descendantBlocks":[{"version":2,"height":3,"address":"{{addr2}}"}]}`, ""},
	{"siblings and grandchildren", `{"version":1,"descendantBlocks":[{"version":2,"descendantBlocks":[{"version":3,"hash":"{{hash}}"},{"height":9}]},{"blockType":4,"descendantBlocks":[{"version":5,"data":"{{bigdata}}"}]}]}`, ""},
	{"whitespace everywhere", " {\n\t\"version\" : 1 ,\r\n \"descendantBlocks\" :\t[ { \"version\" : 2 , \"descendantBlocks\" : [ { \"height\" : 1 } ] } , { \"height\" : 4 } ] } \n", ""},
	{"empty descendant array", `{"version":1,"descendantBlocks":[]}`, ""},
	{"empty descendant array with space", `{"version":1,"descendantBlocks":[ ]}`, ""},
	{"null descendants", `{"version":1,"descendantBlocks":null}`, ""},
	{"large data at every level", `{"version":1,"data":"{{bigdata}}","descendantBlocks":[{"version":2,"data":"{{bigdata}}","descendantBlocks":[{"version":3,"data":"{{bigdata}}"}]}]}`, ""},
	{"negative amount at root", `{"version":1,"amount":"-5","descendantBlocks":[{"version":2}]}`, ""},
	{"negative amount in child is ignored", `{"version":1,"descendantBlocks":[{"version":2,"amount":"-5"}]}`, ""},
	{"non-hex nonce tolerated", `{"version":1,"nonce":"zz","descendantBlocks":[{"version":2,"nonce":"0102030405060708"}]}`, ""},
	{"totalPlasma fallback", `{"version":1,"totalPlasma":7,"descendantBlocks":[{"version":2,"usedPlasma":3,"totalPlasma":9}]}`, ""},
	{"momentumAcknowledged", `{"version":1,"momentumAcknowledged":{"hash":"{{hash}}","height":5},"descendantBlocks":[{"version":2,"momentumAcknowledged":null}]}`, ""},

	// Field-name matching follows encoding/json: exact, then case-folded, after unescaping.
	{"key upper camel", `{"version":1,"DescendantBlocks":[{"version":2}]}`, ""},
	{"key all caps", `{"version":1,"DESCENDANTBLOCKS":[{"version":2}]}`, ""},
	{"key lower", `{"version":1,"descendantblocks":[{"version":2}]}`, ""},
	{"key escaped letter", `{"version":1,"descendantBlocks":[{"version":2}]}`, ""},
	{"key fully escaped", `{"version":1,"descendantBlocks":[{"version":2}]}`, ""},
	{"key kelvin sign raw", "{\"version\":1,\"descendantBlocKs\":[{\"version\":2}]}", ""},
	{"key kelvin sign escaped", `{"version":1,"descendantBlocKs":[{"version":2}]}`, ""},
	{"key long s raw", "{\"version\":1,\"deſcendantBlocks\":[{\"version\":2}]}", ""},
	{"key long s escaped", `{"version":1,"deſcendantBlocks":[{"version":2}]}`, ""},
	{"key with underscore is unknown", `{"version":1,"descendant_blocks":[null,{}]}`, ""},
	{"key with dash is unknown", `{"version":1,"descendant-blocks":[1]}`, ""},
	{"key prefix is unknown", `{"version":1,"descendantBlock":[1]}`, ""},
	{"key with trailing space is unknown", `{"version":1,"descendantBlocks ":[1]}`, ""},
	{"key with escaped quote is unknown", `{"version":1,"descendantBlocks\"":[1]}`, ""},
	{"key with invalid utf8 is unknown", "{\"version\":1,\"descendantBlock\xff\":[1]}", ""},

	// Duplicate keys: the last value wins, exactly as encoding/json decides.
	{"duplicate array then array", `{"version":1,"descendantBlocks":[{"version":2}],"descendantBlocks":[{"version":3},{"version":4}]}`, ""},
	{"duplicate array then null", `{"version":1,"descendantBlocks":[null],"descendantBlocks":null}`, ""},
	{"duplicate null then array", `{"version":1,"descendantBlocks":null,"descendantBlocks":[{"version":3}]}`, ""},
	{"duplicate array then empty", `{"version":1,"descendantBlocks":[{}],"descendantBlocks":[]}`, ""},
	{"duplicate mixed case", `{"version":1,"descendantBlocks":[{"version":2}],"DescendantBlocks":[{"version":3}]}`, ""},
	{"losing array is never parsed", `{"version":1,"descendantBlocks":[1,null,{}],"DESCENDANTBLOCKS":[{"version":3}]}`, ""},

	// descendantBlocks keys that do not belong to a block are not descendants.
	{"descendants under momentumAcknowledged", `{"version":1,"momentumAcknowledged":{"height":1,"descendantBlocks":[null]}}`, ""},
	{"descendants under unknown key", `{"version":1,"x":{"descendantBlocks":[{"descendantBlocks":[1]}]},"y":[{"descendantBlocks":[null]}]}`, ""},
	{"brackets and quotes inside strings", `{"version":1,"nonce":"\"]}[{\\","x\\\"y":["]",{"a":"}"}],"descendantBlocks":[{"version":2,"nonce":"[\"\\\\\"]"}]}`, ""},

	// Malformed descendants (P7 vectors and their neighbours).
	{"null element", `{"version":1,"descendantBlocks":[null]}`, "invalid argument 0: descendant block must not be null"},
	{"empty object element", `{"version":1,"descendantBlocks":[{}]}`, "invalid argument 0: descendant block must not be empty"},
	{"zero-valued element", `{"version":0,"descendantBlocks":[{"version":0,"height":0,"blockType":0}]}`, "invalid argument 0: descendant block must not be empty"},
	{"number element", `{"version":1,"descendantBlocks":[1]}`, ""},
	{"string element", `{"version":1,"descendantBlocks":["x"]}`, ""},
	{"bool element", `{"version":1,"descendantBlocks":[true]}`, ""},
	{"array element", `{"version":1,"descendantBlocks":[[{"version":1}]]}`, ""},
	{"descendants object", `{"version":1,"descendantBlocks":{}}`, ""},
	{"descendants string", `{"version":1,"descendantBlocks":"x"}`, ""},
	{"descendants number", `{"version":1,"descendantBlocks":1}`, ""},
	{"descendants bool", `{"version":1,"descendantBlocks":true}`, ""},
	{"descendants object at depth 2", `{"version":1,"descendantBlocks":[{"version":2,"descendantBlocks":{"a":1}}]}`, ""},
	{"duplicate array then object", `{"version":1,"descendantBlocks":[{"version":2}],"descendantBlocks":{}}`, ""},
	{"duplicate object then array", `{"version":1,"descendantBlocks":{},"descendantBlocks":[{"version":2}]}`, ""},
	{"type error then abort error", `{"version":"x","descendantBlocks":[{"version":2}],"amount":5}`, ""},
	{"abort error then type error", `{"amount":5,"descendantBlocks":[{"version":2}],"version":"x"}`, ""},
	{"null element after valid sibling", `{"version":1,"descendantBlocks":[{"version":2},null]}`, "invalid argument 0: descendant block must not be null"},
	{"sibling error beats grandchild error", `{"version":1,"descendantBlocks":[{"version":2,"descendantBlocks":[{"amount":5}]},{"version":3,"hash":"zz"}]}`, ""},
	{"last frame is processed first", `{"version":1,"descendantBlocks":[{"version":2,"descendantBlocks":[{"version":4,"amount":7}]},{"version":3,"descendantBlocks":[{"version":5,"hash":"zz"}]}]}`, ""},
	{"parent error beats child error", `{"version":1,"amount":5,"descendantBlocks":[{"version":2,"hash":"zz"}]}`, ""},
	{"bad amount digits deep", `{"version":1,"descendantBlocks":[{"version":2,"descendantBlocks":[{"version":3,"amount":"` + strings.Repeat("9", 78) + `"}]}]}`, ""},
	{"bad base64 deep", `{"version":1,"descendantBlocks":[{"version":2,"descendantBlocks":[{"version":3,"data":"!!"}]}]}`, ""},
	{"bad data array deep", `{"version":1,"descendantBlocks":[{"version":2,"data":[1,300]}]}`, ""},
	{"bad momentumAcknowledged deep", `{"version":1,"descendantBlocks":[{"version":2,"momentumAcknowledged":[]}]}`, ""},
	{"bad address deep", `{"version":1,"descendantBlocks":[{"version":2,"address":"z1bad"}]}`, ""},

	// Errors located after a replaced descendant array: the shell is shorter
	// than the block, so these pin that no message depends on byte offsets.
	{"bad hash after descendants", `{"version":1,"descendantBlocks":[{"version":2,"data":"{{bigdata}}"}],"hash":"zz"}`, ""},
	{"hash type error after descendants", `{"version":1,"descendantBlocks":[{"version":2}],"hash":5}`, ""},
	{"bad address after descendants", `{"version":1,"descendantBlocks":[{"version":2,"data":"{{bigdata}}"}],"address":"z1bad"}`, ""},
	{"bad zts after descendants", `{"version":1,"descendantBlocks":[{"version":2}],"tokenStandard":"zts1bad"}`, ""},
	{"bad base64 after descendants", `{"version":1,"descendantBlocks":[{"version":2,"data":"{{bigdata}}"}],"data":"!!"}`, ""},
	{"bad data array after descendants", `{"version":1,"descendantBlocks":[{"version":2}],"data":[300]}`, ""},
	{"bad publicKey after descendants", `{"version":1,"descendantBlocks":[{"version":2}],"publicKey":"!!"}`, ""},
	{"version type error after descendants", `{"version":1,"descendantBlocks":[{"version":2,"data":"{{bigdata}}"}],"version":"x"}`, ""},
	{"uint overflow after descendants", `{"version":1,"descendantBlocks":[{"version":2}],"height":18446744073709551616}`, ""},
	{"nested type error after descendants", `{"version":1,"descendantBlocks":[{"version":2}],"momentumAcknowledged":{"height":"x"}}`, ""},
	{"nested hash error after descendants", `{"version":1,"descendantBlocks":[{"version":2}],"momentumAcknowledged":{"hash":"zz"}}`, ""},
	{"amount error after duplicate descendants", `{"descendantBlocks":[{"version":2}],"version":1,"DescendantBlocks":[{"version":3}],"amount":"` + strings.Repeat("1", 78) + `"}`, ""},
	{"error between duplicate descendants", `{"version":1,"descendantBlocks":[{"version":2,"data":"{{bigdata}}"}],"nonce":5,"descendantBlocks":[{"version":3}]}`, ""},

	// Root shapes and syntax.
	{"root null", `null`, "account block must not be null"},
	{"root null with space", " null ", "account block must not be null"},
	{"root empty", ``, "account block must not be null"},
	{"root array", `[]`, ""},
	{"root string", `"x"`, ""},
	{"root number", `1`, ""},
	{"root bool", `true`, ""},
	{"truncated", `{"version":1,"descendantBlocks":[{"version":2}]`, ""},
	{"trailing tokens", `{"version":1}}`, ""},
	{"trailing comma", `{"version":1,"descendantBlocks":[{"version":2},]}`, ""},
	{"unterminated string", `{"version":1,"descendantBlocks":[{"nonce":"]}]}`, ""},
}

func TestParseIncomingAccountBlockJSONDescendantParityGrid(t *testing.T) {
	for _, tc := range descendantParityCases {
		raw := []byte(descFixture.Replace(tc.raw))
		_, err := requireDescendantParity(t, tc.name, raw)
		if tc.wantErr != "" {
			re, ok := err.(*RPCError)
			if !ok || re.Message != tc.wantErr {
				t.Fatalf("%s: err = %#v, want message %q", tc.name, err, tc.wantErr)
			}
		}
	}
}

// TestParseIncomingAccountBlockJSONDescendantPinnedErrors pins the exact codes
// and messages the P7 suite depends on, independent of the oracle.
func TestParseIncomingAccountBlockJSONDescendantPinnedErrors(t *testing.T) {
	cases := []struct {
		raw  string
		code int
		msg  string
	}{
		{`null`, ErrCodeDefault, "account block must not be null"},
		{`{"version":1,"descendantBlocks":[null]}`, ErrCodeInvalidParams, "invalid argument 0: descendant block must not be null"},
		{`{"version":1,"descendantBlocks":[{}]}`, ErrCodeInvalidParams, "invalid argument 0: descendant block must not be empty"},
		{`{"version":1,"descendantBlocks":{}}`, ErrCodeInvalidParams, "invalid argument 0: cannot unmarshal object into field descendantBlocks"},
		{`{"version":1,"descendantBlocks":[{"version":2,"descendantBlocks":"x"}]}`, ErrCodeInvalidParams, "invalid argument 0: cannot unmarshal string into field descendantBlocks"},
		{`{"version":1,"descendantBlocks":[{"version":2,"amount":5}]}`, ErrCodeInvalidParams, "invalid argument 0: invalid amount: amount must be a base-10 string"},
		{`{"version":1,"descendantBlocks":[{"version":2}]`, ErrCodeInvalidParams, "invalid argument 0: account block JSON invalid or exceeds max depth: jsonx: invalid JSON syntax"},
	}
	for _, tc := range cases {
		_, _, err := parseIncomingAccountBlockJSON([]byte(tc.raw))
		re, ok := err.(*RPCError)
		if !ok || re.Code != tc.code || re.Message != tc.msg {
			t.Fatalf("%s: err = %#v, want {%d %q}", tc.raw, err, tc.code, tc.msg)
		}
	}
}

// descGen produces random block trees mixing valid and malformed members,
// duplicate and case-folded descendantBlocks keys, non-object descendants,
// junk under unknown keys, large values and random whitespace.
type descGen struct {
	r   *rand.Rand
	buf bytes.Buffer
}

var descKeySpellings = []string{
	`"descendantBlocks"`, `"descendantBlocks"`, `"descendantBlocks"`,
	`"DescendantBlocks"`, `"DESCENDANTBLOCKS"`, `"descendantBlocks"`,
	`"descendantBlocKs"`, "\"deſcendantBlocks\"",
	`"descendant_blocks"`, `"descendantBlock"`,
}

func (g *descGen) ws() {
	switch g.r.IntN(8) {
	case 0:
		g.buf.WriteString(" ")
	case 1:
		g.buf.WriteString("\n\t")
	case 2:
		g.buf.WriteString(" \r\n ")
	}
}

func (g *descGen) pick(opts ...string) string { return opts[g.r.IntN(len(opts))] }

// rare returns true with probability 1/n.
func (g *descGen) rare(n int) bool { return g.r.IntN(n) == 0 }

func (g *descGen) junk(depth int) {
	switch k := g.r.IntN(8); {
	case depth < 3 && k < 2:
		g.buf.WriteByte('{')
		n := g.r.IntN(3)
		for i := 0; i < n; i++ {
			if i > 0 {
				g.buf.WriteByte(',')
			}
			g.ws()
			g.buf.WriteString(g.pick(`"a"`, `"descendantBlocks"`, `"x\"]"`, `"version"`))
			g.ws()
			g.buf.WriteByte(':')
			g.ws()
			g.junk(depth + 1)
			g.ws()
		}
		g.buf.WriteByte('}')
	case depth < 3 && k < 4:
		g.buf.WriteByte('[')
		n := g.r.IntN(3)
		for i := 0; i < n; i++ {
			if i > 0 {
				g.buf.WriteByte(',')
			}
			g.ws()
			g.junk(depth + 1)
			g.ws()
		}
		g.buf.WriteByte(']')
	case k < 6:
		g.buf.WriteString(g.pick(`"]}"`, `"\"{["`, `"\\"`, `"plain"`, `"`+strings.Repeat("q", 70)+`"`))
	default:
		g.buf.WriteString(g.pick(`0`, `-1.5e3`, `true`, `false`, `null`))
	}
}

func (g *descGen) member(key string, value func()) {
	g.ws()
	g.buf.WriteString(key)
	g.ws()
	g.buf.WriteByte(':')
	g.ws()
	value()
	g.ws()
}

func (g *descGen) lit(s string) func() { return func() { g.buf.WriteString(s) } }

func (g *descGen) block(depth int) {
	var members []func()
	add := func(key string, value func()) {
		members = append(members, func() { g.member(key, value) })
	}
	// Mostly-valid scalar fields; each malformed choice is rare.
	add(`"version"`, g.lit(g.pick(`1`, `2`, `3`)))
	if g.rare(40) {
		add(`"version"`, g.lit(g.pick(`"x"`, `-1`, `1.5`, `null`)))
	}
	if g.rare(2) {
		add(`"height"`, g.lit(g.pick(`1`, `7`, `18446744073709551615`)))
	}
	if g.rare(3) {
		add(`"address"`, g.lit(g.pick(`"{{addr}}"`, `"{{addr2}}"`, `"{{addr}}"`, `null`)))
	}
	if g.rare(60) {
		add(`"address"`, g.lit(g.pick(`"z1bad"`, `5`)))
	}
	if g.rare(3) {
		add(`"hash"`, g.lit(g.pick(`"{{hash}}"`, `null`)))
	}
	if g.rare(60) {
		add(`"hash"`, g.lit(g.pick(`"zz"`, `[]`)))
	}
	if g.rare(2) {
		add(`"amount"`, g.lit(g.pick(`"10"`, `"0"`, `"-5"`, `"abc"`, `null`, `"-0"`)))
	}
	if g.rare(50) {
		add(`"amount"`, g.lit(g.pick(`5`, `"`+strings.Repeat("9", 78)+`"`, `{}`)))
	}
	if g.rare(3) {
		add(`"data"`, g.lit(g.pick(`"AQID"`, `"{{bigdata}}"`, `""`, `[1,2]`, `null`)))
	}
	if g.rare(60) {
		add(`"data"`, g.lit(g.pick(`"!!"`, `[300]`, `{}`)))
	}
	if g.rare(4) {
		add(`"nonce"`, g.lit(g.pick(`"0102030405060708"`, `"zz"`, `""`)))
	}
	if g.rare(4) {
		add(`"momentumAcknowledged"`, g.lit(g.pick(`{"hash":"{{hash}}","height":2}`, `null`, `{"height":1,"descendantBlocks":[null]}`)))
	}
	if g.rare(60) {
		add(`"momentumAcknowledged"`, g.lit(g.pick(`[]`, `{"hash":"zz"}`)))
	}
	if g.rare(3) {
		add(g.pick(`"x"`, `"unknown"`, `"x\\\"y"`), func() { g.junk(0) })
	}
	// Descendants, sometimes several times under different spellings.
	if depth < 5 {
		n := 0
		if g.rare(2) {
			n = 1
			if g.rare(6) {
				n += 1 + g.r.IntN(2)
			}
		}
		for i := 0; i < n; i++ {
			key := descKeySpellings[g.r.IntN(len(descKeySpellings))]
			add(key, func() { g.descendants(depth + 1) })
		}
	}
	g.r.Shuffle(len(members), func(i, j int) { members[i], members[j] = members[j], members[i] })
	g.buf.WriteByte('{')
	for i, m := range members {
		if i > 0 {
			g.buf.WriteByte(',')
		}
		m()
	}
	g.buf.WriteByte('}')
}

func (g *descGen) descendants(depth int) {
	switch {
	case g.rare(30):
		g.buf.WriteString(g.pick(`null`, `{}`, `"x"`, `1`, `true`))
		return
	}
	g.buf.WriteByte('[')
	n := g.r.IntN(4)
	for i := 0; i < n; i++ {
		if i > 0 {
			g.buf.WriteByte(',')
		}
		g.ws()
		if g.rare(25) {
			g.buf.WriteString(g.pick(`null`, `{}`, `1`, `"s"`, `[]`, `[{"version":1}]`, `true`, `{"version":0}`))
		} else {
			g.block(depth)
		}
		g.ws()
	}
	g.buf.WriteByte(']')
}

func (g *descGen) document() []byte {
	g.buf.Reset()
	g.ws()
	g.block(0)
	g.ws()
	return []byte(descFixture.Replace(g.buf.String()))
}

const descMutationBytes = "{}[],:\"\\ 0n"

func TestParseIncomingAccountBlockJSONDescendantParityRandom(t *testing.T) {
	g := &descGen{r: rand.New(rand.NewPCG(198, 61))}
	const docs = 3000
	var ok, failed, mutated int
	for i := 0; i < docs; i++ {
		raw := g.document()
		if _, err := requireDescendantParity(t, fmt.Sprintf("random #%d", i), raw); err == nil {
			ok++
		} else {
			failed++
		}
		// Byte-level mutations reach the syntax/depth path and odd shapes.
		for m := 0; m < 2; m++ {
			mut := append([]byte(nil), raw...)
			p := g.r.IntN(len(mut))
			switch g.r.IntN(3) {
			case 0:
				mut = append(mut[:p], mut[p+1:]...)
			case 1:
				mut[p] = descMutationBytes[g.r.IntN(len(descMutationBytes))]
			default:
				mut = append(mut[:p], append([]byte{descMutationBytes[g.r.IntN(len(descMutationBytes))]}, mut[p:]...)...)
			}
			requireDescendantParity(t, fmt.Sprintf("random #%d mutation %d", i, m), mut)
			mutated++
		}
	}
	t.Logf("compared %d generated documents (%d parsed, %d rejected) and %d mutations", docs, ok, failed, mutated)
	if ok < docs/10 || failed < docs/10 {
		t.Fatalf("generator is unbalanced: %d parsed, %d rejected", ok, failed)
	}
}

func FuzzParseIncomingAccountBlockJSONDescendantParity(f *testing.F) {
	for _, tc := range descendantParityCases {
		f.Add([]byte(descFixture.Replace(tc.raw)))
	}
	g := &descGen{r: rand.New(rand.NewPCG(61, 198))}
	for i := 0; i < 32; i++ {
		f.Add(g.document())
	}
	f.Fuzz(func(t *testing.T, raw []byte) {
		if len(raw) > 32<<10 {
			t.Skip("the legacy oracle is quadratic; keep inputs small")
		}
		requireDescendantParity(t, "fuzz", raw)
	})
}

// descKeyProbe has the JSON field names of wireBlock, so encoding/json's
// exact-before-folded matching is evaluated against the same name set.
type descKeyProbe struct {
	Version              json.RawMessage   `json:"version"`
	ChainIdentifier      json.RawMessage   `json:"chainIdentifier"`
	BlockType            json.RawMessage   `json:"blockType"`
	Hash                 json.RawMessage   `json:"hash"`
	PreviousHash         json.RawMessage   `json:"previousHash"`
	Height               json.RawMessage   `json:"height"`
	MomentumAcknowledged json.RawMessage   `json:"momentumAcknowledged"`
	Address              json.RawMessage   `json:"address"`
	ToAddress            json.RawMessage   `json:"toAddress"`
	Amount               json.RawMessage   `json:"amount"`
	TokenStandard        json.RawMessage   `json:"tokenStandard"`
	FromBlockHash        json.RawMessage   `json:"fromBlockHash"`
	DescendantBlocks     []json.RawMessage `json:"descendantBlocks"`
	Data                 json.RawMessage   `json:"data"`
	FusedPlasma          json.RawMessage   `json:"fusedPlasma"`
	Difficulty           json.RawMessage   `json:"difficulty"`
	Nonce                json.RawMessage   `json:"nonce"`
	BasePlasma           json.RawMessage   `json:"basePlasma"`
	UsedPlasma           json.RawMessage   `json:"usedPlasma"`
	TotalPlasma          json.RawMessage   `json:"totalPlasma"`
	ChangesHash          json.RawMessage   `json:"changesHash"`
	PublicKey            json.RawMessage   `json:"publicKey"`
	Signature            json.RawMessage   `json:"signature"`
}

// TestIsDescendantBlocksKeyMatchesEncodingJSON checks the key predicate
// against the decoder itself for case, Unicode-fold, escape and delimiter
// variants of every letter of the field name.
func TestIsDescendantBlocksKeyMatchesEncodingJSON(t *testing.T) {
	engineBinds := func(quoted string) bool {
		var p descKeyProbe
		if err := json.Unmarshal([]byte("{"+quoted+":[1]}"), &p); err != nil {
			t.Fatalf("probe %s: %v", quoted, err)
		}
		return p.DescendantBlocks != nil
	}
	check := func(quoted string) {
		t.Helper()
		if got, want := isDescendantBlocksKey([]byte(quoted)), engineBinds(quoted); got != want {
			t.Fatalf("isDescendantBlocksKey(%s) = %v, encoding/json binds = %v", quoted, got, want)
		}
	}
	name := []rune(descendantBlocksField)
	subst := []rune{'_', '-', ' ', 'K', 'ſ', 'İ', 'ı', 'ß', '�', 'x', '0'}
	for c := 'a'; c <= 'z'; c++ {
		subst = append(subst, c, c-'a'+'A')
	}
	encodings := []func(r rune) string{
		func(r rune) string { return string(r) },
		func(r rune) string { return fmt.Sprintf(`\u%04x`, r) },
		func(r rune) string { return fmt.Sprintf(`\u%04X`, r) },
	}
	for i := range name {
		for _, r := range subst {
			for _, enc := range encodings {
				var sb strings.Builder
				sb.WriteByte('"')
				for j, c := range name {
					if j == i {
						sb.WriteString(enc(r))
					} else {
						sb.WriteRune(c)
					}
				}
				sb.WriteByte('"')
				check(sb.String())
			}
		}
	}
	rng := rand.New(rand.NewPCG(4, 61))
	for n := 0; n < 2000; n++ {
		var sb strings.Builder
		sb.WriteByte('"')
		for _, c := range name {
			if rng.IntN(2) == 0 {
				c = []rune(strings.ToUpper(string(c)))[0]
			}
			if rng.IntN(4) == 0 {
				fmt.Fprintf(&sb, `\u%04x`, c)
			} else {
				sb.WriteRune(c)
			}
		}
		sb.WriteByte('"')
		check(sb.String())
	}
	for _, quoted := range []string{
		`""`, `"descendantBlocks"`, `"descendantBlocksx"`, `"xdescendantBlocks"`, `"descendantBlock"`,
		`"descendant\"Blocks"`, `"descendantBlocks\u0000"`, `"\ud800escendantBlocks"`,
		"\"descendantBlock\xff\"", "\"descendantBlocks\xc0\x80\"", `"descendant\/Blocks"`,
	} {
		check(quoted)
	}
}

// TestSelectedDescendantsUnboundArrayFallback covers the defensive path taken
// when the decoded DescendantBlocks value is not one of the shell markers.
func TestSelectedDescendantsUnboundArrayFallback(t *testing.T) {
	src := newDescendantSource([]byte(`{"descendantBlocks":[{"version":1}]}`))
	cuts := src.descendantArrays(nil, 0, len(src.buf))
	if len(cuts) != 1 {
		t.Fatalf("descendantArrays = %v, want one span", cuts)
	}
	for _, decoded := range [][]json.RawMessage{
		{json.RawMessage(`{"version":7}`), json.RawMessage(`null`)},
		{json.RawMessage(`1`)},  // marker index out of range
		{json.RawMessage(`00`)}, // not a marker
		{json.RawMessage(`{"version":7,"descendantBlocks":[{"height":1}]}`)},
	} {
		l := src.selectedDescendants(cuts, decoded)
		if l.count != len(decoded) {
			t.Fatalf("count = %d, want %d", l.count, len(decoded))
		}
		var got []json.RawMessage
		for pos := l.first(); pos >= 0; {
			end := l.src.valueEnd(pos)
			got = append(got, json.RawMessage(l.src.buf[pos:end]))
			pos = l.next(end)
		}
		if !reflect.DeepEqual(got, decoded) {
			t.Fatalf("fallback elements = %q, want %q", got, decoded)
		}
	}
	if l := src.selectedDescendants(cuts, []json.RawMessage{json.RawMessage(`0`)}); l.count != 1 || string(src.buf[l.start:l.end]) != `[{"version":1}]` {
		t.Fatalf("marker 0 = %+v, want the cut array", l)
	}
	if l := src.selectedDescendants(nil, nil); !l.empty() {
		t.Fatalf("nil descendants = %+v, want empty", l)
	}
}

// TestDescendantSourceValueEnd checks the indexed skip against a plain scan
// for every container of generated documents, and that truncated input
// cannot make the helpers panic.
func TestDescendantSourceValueEnd(t *testing.T) {
	g := &descGen{r: rand.New(rand.NewPCG(7, 198))}
	plainEnd := func(buf []byte, pos int) int {
		depth := 0
		for i := pos; i < len(buf); i++ {
			switch buf[i] {
			case '"':
				for i++; buf[i] != '"'; i++ {
					if buf[i] == '\\' {
						i++
					}
				}
			case '{', '[':
				depth++
			case '}', ']':
				if depth--; depth == 0 {
					return i + 1
				}
			}
		}
		return -1
	}
	indexed := 0
	for n := 0; n < 300; n++ {
		raw := g.document()
		if jsonx.CheckDepth(raw, jsonx.MaxDescendantDepth) != nil {
			t.Fatalf("generator produced invalid JSON: %s", raw)
		}
		src := newDescendantSource(raw)
		indexed += len(src.index)
		for i := 1; i < len(src.index); i++ {
			if src.index[i-1].start >= src.index[i].start {
				t.Fatalf("index not sorted: %v", src.index)
			}
		}
		for i := 0; i < len(raw); i++ {
			switch raw[i] {
			case '"':
				i = jsonStringEnd(raw, i) - 1
			case '{', '[':
				if got, want := src.valueEnd(i), plainEnd(raw, i); got != want {
					t.Fatalf("valueEnd(%d) = %d, want %d in %s", i, got, want, raw)
				}
			}
		}
	}
	if indexed == 0 {
		t.Fatal("no container reached minIndexedContainer; the index path is untested")
	}
	for _, bad := range []string{`{"a":[`, `{"a":"`, `]]}}`, `{"descendantBlocks":[{"x":`, `"\`, `{"descendantBlocks"`, `{"descendantBlocks":`} {
		src := newDescendantSource([]byte(bad))
		_ = src.valueEnd(0)
		_ = src.appendShell(nil, 0, len(bad), src.descendantArrays(nil, 0, len(bad)))
	}
}

// deepDescendantPayload nests depth descendant levels, each with a few scalar
// fields, ending in a leaf whose data field carries leafData bytes.
func deepDescendantPayload(depth, leafData int) []byte {
	var b bytes.Buffer
	for i := 0; i < depth; i++ {
		fmt.Fprintf(&b, `{"version":1,"height":%d,"amount":"1","descendantBlocks":[`, i+1)
	}
	b.WriteString(`{"version":1,"data":"`)
	b.WriteString(base64.StdEncoding.EncodeToString(bytes.Repeat([]byte{0x5a}, leafData)))
	b.WriteString(`"}`)
	for i := 0; i < depth; i++ {
		b.WriteString(`]}`)
	}
	return b.Bytes()
}

// measureParse returns the fastest wall time and the matching allocation of
// runs calls to parseIncomingAccountBlockJSON.
func measureParse(t *testing.T, raw []byte, runs int) (*nom.AccountBlock, time.Duration, uint64) {
	t.Helper()
	var (
		best  time.Duration
		alloc uint64
		blk   *nom.AccountBlock
	)
	for i := 0; i < runs; i++ {
		runtime.GC()
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		start := time.Now()
		b, _, err := parseIncomingAccountBlockJSON(raw)
		elapsed := time.Since(start)
		runtime.ReadMemStats(&after)
		if err != nil {
			t.Fatalf("parse: %v", err)
		}
		if i == 0 || elapsed < best {
			best, alloc, blk = elapsed, after.TotalAlloc-before.TotalAlloc, b
		}
	}
	return blk, best, alloc
}

func descendantDepth(b *nom.AccountBlock) (int, *nom.AccountBlock) {
	depth := 0
	for len(b.DescendantBlocks) == 1 {
		b = b.DescendantBlocks[0]
		depth++
	}
	return depth, b
}

// TestParseIncomingAccountBlockJSONDeepDescendantsLinear is the LUP-198
// regression: 4,900 nested descendant levels around a 3 MiB leaf (4.3 MiB on
// the wire, under the 5 MiB HTTP body cap) previously took 13.5 s of CPU and
// allocated 20 GiB. A linear parse needs a few times the input size.
func TestParseIncomingAccountBlockJSONDeepDescendantsLinear(t *testing.T) {
	const (
		depth    = 4900
		leafData = 3 << 20
	)
	raw := deepDescendantPayload(depth, leafData)
	if len(raw) < 4<<20 || len(raw) > 5<<20 {
		t.Fatalf("payload is %d bytes, want 4–5 MiB", len(raw))
	}
	blk, elapsed, alloc := measureParse(t, raw, 3)
	gotDepth, leaf := descendantDepth(blk)
	if gotDepth != depth || len(leaf.Data) != leafData || leaf.Data[0] != 0x5a {
		t.Fatalf("parsed depth %d with %d leaf bytes, want %d and %d", gotDepth, len(leaf.Data), depth, leafData)
	}
	t.Logf("%d bytes, depth %d: %v, %.1f MiB allocated", len(raw), depth, elapsed, float64(alloc)/(1<<20))
	// About 3× the input (leaf string + base64 decode, block structs); the
	// quadratic parser allocated about 4,700× it.
	if limit := descAllocBudget(len(raw), depth+1); alloc > limit {
		t.Fatalf("allocated %d bytes, want <= %d: descendant parsing is no longer linear", alloc, limit)
	}
	// Typically 10–30 ms (about 0.3 s under -race); the quadratic parser took
	// 14 s without the race detector.
	limit := 250 * time.Millisecond
	if internalRaceDetectorEnabled {
		limit = 5 * time.Second
	}
	if elapsed > limit {
		t.Fatalf("took %v, want < %v", elapsed, limit)
	}
}

// descAllocBudget is a generous linear allocation bound: a few bytes per
// input byte plus a few KiB per parsed block (the block structs and one
// decode each; more under -race, where sync.Pool drops items). The quadratic
// parser exceeded it by orders of magnitude on every nested payload here.
func descAllocBudget(inputBytes, blocks int) uint64 {
	perBlock := 4 << 10
	if internalRaceDetectorEnabled {
		perBlock = 16 << 10
	}
	return uint64(4*inputBytes + perBlock*blocks)
}

// TestParseIncomingAccountBlockJSONDescendantCostScalesLinearly compares
// allocation at the maximum accepted nesting and at half of it, so a
// reintroduced per-level copy fails even when absolute numbers move.
func TestParseIncomingAccountBlockJSONDescendantCostScalesLinearly(t *testing.T) {
	// 1 root object + 2 containers per level must stay within jsonx.MaxDescendantDepth.
	const maxLevels = (jsonx.MaxDescendantDepth - 1) / 2
	half := deepDescendantPayload(maxLevels/2, 64<<10)
	full := deepDescendantPayload(maxLevels, 128<<10)
	_, halfTime, halfAlloc := measureParse(t, half, 3)
	blk, fullTime, fullAlloc := measureParse(t, full, 3)
	if d, _ := descendantDepth(blk); d != maxLevels {
		t.Fatalf("depth = %d, want %d", d, maxLevels)
	}
	t.Logf("depth %d (%d bytes): %v, %d B; depth %d (%d bytes): %v, %d B", maxLevels/2, len(half), halfTime, halfAlloc, maxLevels, len(full), fullTime, fullAlloc)
	// Doubling depth and size must not quadruple cost.
	if fullAlloc > 3*halfAlloc {
		t.Fatalf("allocation grew %.1f× when the input doubled", float64(fullAlloc)/float64(halfAlloc))
	}
	if limit := descAllocBudget(len(full), maxLevels+1); fullAlloc > limit {
		t.Fatalf("allocated %d bytes for %d input bytes, want <= %d", fullAlloc, len(full), limit)
	}

	// One more level is rejected by the depth check before any block is parsed.
	tooDeep := deepDescendantPayload(maxLevels+1, 0)
	_, _, err := parseIncomingAccountBlockJSON(tooDeep)
	if re, ok := err.(*RPCError); !ok || re.Code != ErrCodeInvalidParams || re.Message != "invalid argument 0: account block JSON invalid or exceeds max depth: jsonx: maximum JSON nesting depth exceeded" {
		t.Fatalf("depth %d: err = %#v, want the max-depth -32602", maxLevels+1, err)
	}
}

// TestParseIncomingAccountBlockJSONWideDescendantTree parses 4,000 siblings,
// each a 40-level chain ending in a 512-byte leaf (164,001 blocks, 8 MiB), and
// checks every chain.
func TestParseIncomingAccountBlockJSONWideDescendantTree(t *testing.T) {
	const (
		siblings = 4000
		levels   = 40
		blocks   = 1 + siblings*(levels+1)
	)
	var b bytes.Buffer
	b.WriteString(`{"version":1,"descendantBlocks":[`)
	leaf := base64.StdEncoding.EncodeToString(bytes.Repeat([]byte{1}, 512))
	for i := 0; i < siblings; i++ {
		if i > 0 {
			b.WriteByte(',')
		}
		for j := 0; j < levels; j++ {
			fmt.Fprintf(&b, `{"version":1,"height":%d,"descendantBlocks":[`, i)
		}
		b.WriteString(`{"version":2,"data":"` + leaf + `"}`)
		b.WriteString(strings.Repeat(`]}`, levels))
	}
	b.WriteString(`]}`)
	wide := b.Bytes()
	blk, elapsed, alloc := measureParse(t, wide, 1)
	if len(blk.DescendantBlocks) != siblings {
		t.Fatalf("%d children, want %d", len(blk.DescendantBlocks), siblings)
	}
	for i, chain := range blk.DescendantBlocks {
		d, leafBlk := descendantDepth(chain)
		if chain.Height != uint64(i) || d != levels || leafBlk.Version != 2 || len(leafBlk.Data) != 512 {
			t.Fatalf("chain %d: height %d, depth %d, leaf version %d with %d bytes", i, chain.Height, d, leafBlk.Version, len(leafBlk.Data))
		}
	}
	t.Logf("%d bytes, %d blocks: %v, %.1f MiB allocated", len(wide), blocks, elapsed, float64(alloc)/(1<<20))
	if limit := descAllocBudget(len(wide), blocks); alloc > limit {
		t.Fatalf("allocated %d bytes, want <= %d", alloc, limit)
	}
}

func BenchmarkParseIncomingAccountBlockJSONDeepDescendants(b *testing.B) {
	raw := deepDescendantPayload(4900, 3<<20)
	b.SetBytes(int64(len(raw)))
	b.ReportAllocs()
	for b.Loop() {
		if _, _, err := parseIncomingAccountBlockJSON(raw); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkParseIncomingAccountBlockJSONTypicalBlock(b *testing.B) {
	raw := []byte(descFixture.Replace(`{"version":1,"chainIdentifier":1,"blockType":2,"hash":"{{hash}}","previousHash":"{{hash}}","height":7,"momentumAcknowledged":{"hash":"{{hash}}","height":9},"address":"{{addr}}","toAddress":"{{addr2}}","amount":"100000000","tokenStandard":"{{zts}}","fromBlockHash":"{{hash}}","descendantBlocks":[],"data":"","fusedPlasma":21000,"difficulty":0,"nonce":"0000000000000000","basePlasma":21000,"usedPlasma":21000,"changesHash":"{{hash}}","publicKey":"AQID","signature":"AQID"}`))
	b.SetBytes(int64(len(raw)))
	b.ReportAllocs()
	for b.Loop() {
		if _, _, err := parseIncomingAccountBlockJSON(raw); err != nil {
			b.Fatal(err)
		}
	}
}

// legacyParseIncomingAccountBlockJSON is parseIncomingAccountBlockJSON as of
// 124b4ce, before LUP-198, kept verbatim as the parity oracle. It is
// quadratic in nesting depth; only call it on small inputs.
func legacyParseIncomingAccountBlockJSON(raw json.RawMessage) (*nom.AccountBlock, bool, error) {
	if isJSONNull(raw) {
		// P7-13: publishRawTransaction([null]) decodes nil *AccountBlock and
		// returns -32000 from the handler rather than -32602.
		return nil, false, &RPCError{Code: ErrCodeDefault, Message: "account block must not be null"}
	}
	if err := jsonx.CheckDepth(raw, jsonx.MaxDescendantDepth); err != nil {
		return nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: account block JSON invalid or exceeds max depth: %v", err)}
	}

	type wireHashHeight struct {
		Hash   types.Hash `json:"hash"`
		Height uint64     `json:"height"`
	}

	type wireBlock struct {
		Version              uint64                   `json:"version"`
		ChainIdentifier      uint64                   `json:"chainIdentifier"`
		BlockType            uint64                   `json:"blockType"`
		Hash                 types.Hash               `json:"hash"`
		PreviousHash         types.Hash               `json:"previousHash"`
		Height               uint64                   `json:"height"`
		MomentumAcknowledged *wireHashHeight          `json:"momentumAcknowledged"`
		Address              types.Address            `json:"address"`
		ToAddress            types.Address            `json:"toAddress"`
		Amount               incomingAmount           `json:"amount"`
		TokenStandard        types.ZenonTokenStandard `json:"tokenStandard"`
		FromBlockHash        types.Hash               `json:"fromBlockHash"`
		DescendantBlocks     []json.RawMessage        `json:"descendantBlocks"`
		Data                 B64Bytes                 `json:"data"`
		FusedPlasma          uint64                   `json:"fusedPlasma"`
		Difficulty           uint64                   `json:"difficulty"`
		Nonce                string                   `json:"nonce"`
		BasePlasma           uint64                   `json:"basePlasma"`
		UsedPlasma           uint64                   `json:"usedPlasma"`
		TotalPlasma          uint64                   `json:"totalPlasma"`
		ChangesHash          types.Hash               `json:"changesHash"`
		PublicKey            NullableB64Bytes         `json:"publicKey"`
		Signature            NullableB64Bytes         `json:"signature"`
	}

	parseOne := func(rawItem json.RawMessage) (*nom.AccountBlock, []json.RawMessage, bool, error) {
		var w wireBlock
		if err := json.Unmarshal(rawItem, &w); err != nil {
			var re *RPCError
			if errors.As(err, &re) {
				return nil, nil, false, re
			}
			return nil, nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 0: %s", sanitizeJSONErr(err))}
		}
		blk := &nom.AccountBlock{
			Version:         w.Version,
			ChainIdentifier: w.ChainIdentifier,
			BlockType:       w.BlockType,
			Hash:            w.Hash,
			PreviousHash:    w.PreviousHash,
			Height:          w.Height,
			Address:         w.Address,
			ToAddress:       w.ToAddress,
			Amount:          w.Amount.val,
			TokenStandard:   w.TokenStandard,
			FromBlockHash:   w.FromBlockHash,
			Data:            []byte(w.Data),
			FusedPlasma:     w.FusedPlasma,
			Difficulty:      w.Difficulty,
			BasePlasma:      w.BasePlasma,
			TotalPlasma:     w.UsedPlasma,
			ChangesHash:     w.ChangesHash,
			PublicKey:       []byte(w.PublicKey),
			Signature:       []byte(w.Signature),
		}
		if blk.TotalPlasma == 0 && w.TotalPlasma != 0 {
			blk.TotalPlasma = w.TotalPlasma
		}
		if w.MomentumAcknowledged != nil {
			blk.MomentumAcknowledged.Hash = w.MomentumAcknowledged.Hash
			blk.MomentumAcknowledged.Height = w.MomentumAcknowledged.Height
		}
		if w.Nonce != "" {
			// P7-36: tolerate non-hex nonce strings by zeroing so verifier runs cleanly.
			if parsedNonce, nErr := nom.ParseNonce(w.Nonce); nErr == nil {
				blk.Nonce = parsedNonce
			}
		}
		return blk, w.DescendantBlocks, w.Amount.negative, nil
	}

	root, rootDescs, rootNeg, err := parseOne(raw)
	if err != nil {
		return nil, false, err
	}

	type frame struct {
		parent *nom.AccountBlock
		descs  []json.RawMessage
		depth  int
	}
	stack := make([]frame, 0, 8)
	if len(rootDescs) > 0 {
		stack = append(stack, frame{parent: root, descs: rootDescs, depth: 1})
	}
	for len(stack) > 0 {
		top := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if top.depth > jsonx.MaxDescendantDepth {
			return nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: "invalid argument 0: descendantBlocks exceeds max depth 10000"}
		}
		top.parent.DescendantBlocks = make([]*nom.AccountBlock, 0, len(top.descs))
		for _, rawDesc := range top.descs {
			if isJSONNull(rawDesc) {
				return nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: "invalid argument 0: descendant block must not be null"}
			}
			child, grandDescs, _, err := parseOne(rawDesc)
			if err != nil {
				return nil, false, err
			}
			if child.Address == types.ZeroAddress && child.Hash == types.ZeroHash && child.BlockType == 0 && child.Height == 0 && child.Version == 0 {
				return nil, false, &RPCError{Code: ErrCodeInvalidParams, Message: "invalid argument 0: descendant block must not be empty"}
			}
			top.parent.DescendantBlocks = append(top.parent.DescendantBlocks, child)
			if len(grandDescs) > 0 {
				stack = append(stack, frame{parent: child, descs: grandDescs, depth: top.depth + 1})
			}
		}
	}
	return root, rootNeg, nil
}
