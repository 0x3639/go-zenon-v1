package zkverify

import (
	"runtime"
	"sync"
)

func packBitsExt(cols []ExtElem, base, count int) ExtElem {
	var acc ExtElem
	for i := count - 1; i >= 0; i-- {
		acc = acc.Add(acc).Add(cols[base+i])
	}
	return acc
}

func packBitsBase(cols []Elem, base, count int) Elem {
	var acc uint64
	for i := 0; i < count; i++ {
		acc += uint64(cols[base+i]) << uint(i)
	}
	return Elem(acc % uint64(KoalaBearPrime))
}

func xor2Ext(a, b ExtElem) ExtElem {
	if a.IsBase() && b.IsBase() {
		return ExtFromBase(xor2Base(a[0], b[0]))
	}
	twoAB := a.Mul(b)
	twoAB = twoAB.Add(twoAB)
	return a.Add(b).Sub(twoAB)
}

func xor2Base(a, b Elem) Elem {
	ab := a.Mul(b)
	return a.Add(b).Sub(ab.Add(ab))
}

func xor3Ext(a, b, c ExtElem) ExtElem {
	return xor2Ext(xor2Ext(a, b), c)
}

func xor3Base(a, b, c Elem) Elem {
	return xor2Base(xor2Base(a, b), c)
}

func chBitExt(e, f, g ExtElem) ExtElem {
	if e.IsBase() && f.IsBase() && g.IsBase() {
		return ExtFromBase(chBitBase(e[0], f[0], g[0]))
	}
	return e.Mul(f).Add(ExtOne().Sub(e).Mul(g))
}

func chBitBase(e, f, g Elem) Elem {
	return e.Mul(f).Add(Elem(1).Sub(e).Mul(g))
}

func majBitExt(a, b, c ExtElem) ExtElem {
	if a.IsBase() && b.IsBase() && c.IsBase() {
		return ExtFromBase(majBitBase(a[0], b[0], c[0]))
	}
	ab := a.Mul(b)
	ac := a.Mul(c)
	bc := b.Mul(c)
	abc := ab.Mul(c)
	return ab.Add(ac).Add(bc).Sub(abc.Add(abc))
}

func majBitBase(a, b, c Elem) Elem {
	ab := a.Mul(b)
	ac := a.Mul(c)
	bc := b.Mul(c)
	abc := ab.Mul(c)
	return ab.Add(ac).Add(bc).Sub(abc.Add(abc))
}

func chiBitExt(u, v, w ExtElem) ExtElem {
	if u.IsBase() && v.IsBase() && w.IsBase() {
		return ExtFromBase(chiBitBase(u[0], v[0], w[0]))
	}
	notVW := ExtOne().Sub(v).Mul(w)
	return xor2Ext(u, notVW)
}

func chiBitBase(u, v, w Elem) Elem {
	notVW := Elem(1).Sub(v).Mul(w)
	return xor2Base(u, notVW)
}

func sliceWidth(q uint16) int {
	if q == 2 {
		return 20
	}
	return 22
}

func conv38ExtAll(a, b []ExtElem, out *[32]ExtElem) {
	const c38 = Elem(38)
	for m := 0; m < 32; m++ {
		var lo, hi ExtElem
		for i := 0; i < 32; i++ {
			j1 := m - i
			if j1 >= 0 && j1 < 32 {
				lo = lo.Add(a[i].Mul(b[j1]))
			}
			j2 := m + 32 - i
			if j2 >= 0 && j2 < 32 {
				hi = hi.Add(a[i].Mul(b[j2]))
			}
		}
		out[m] = lo.Add(hi.ScaleBase(c38))
	}
}

func conv38BaseAll(a, b []Elem, out *[32]Elem) {
	const p = uint64(KoalaBearPrime)
	for m := 0; m < 32; m++ {
		var lo, hi uint64
		for i := 0; i < 32; i++ {
			ai := uint64(a[i])
			j1 := m - i
			if j1 >= 0 && j1 < 32 {
				lo += ai * uint64(b[j1])
			}
			j2 := m + 32 - i
			if j2 >= 0 && j2 < 32 {
				hi += ai * uint64(b[j2])
			}
			if (i & 3) == 3 {
				lo %= p
				hi %= p
			}
		}
		out[m] = Elem(((lo % p) + 38*(hi%p)) % p)
	}
}

func edWindowSelectors32Ext(curr []ExtElem, out *[32]ExtElem) {
	b0, b1, b2, b3, b4 := curr[pokosColWB+0], curr[pokosColWB+1], curr[pokosColWB+2], curr[pokosColWB+3], curr[pokosColWB+4]
	e01 := curr[pokosColWP+0]
	e23 := curr[pokosColWP+1]
	e24 := curr[pokosColWP+2]
	e34 := curr[pokosColWP+3]
	e234 := curr[pokosColWP+4]
	one := ExtOne()

	var lSel [4]ExtElem
	lSel[0] = one.Sub(b0).Sub(b1).Add(e01)
	lSel[1] = b0.Sub(e01)
	lSel[2] = b1.Sub(e01)
	lSel[3] = e01

	var hSel [8]ExtElem
	hSel[0] = one.Sub(b2).Sub(b3).Sub(b4).Add(e23).Add(e24).Add(e34).Sub(e234)
	hSel[1] = b2.Sub(e23).Sub(e24).Add(e234)
	hSel[2] = b3.Sub(e23).Sub(e34).Add(e234)
	hSel[3] = e23.Sub(e234)
	hSel[4] = b4.Sub(e24).Sub(e34).Add(e234)
	hSel[5] = e24.Sub(e234)
	hSel[6] = e34.Sub(e234)
	hSel[7] = e234

	for v := 0; v < 8; v++ {
		for u := 0; u < 4; u++ {
			out[u+4*v] = lSel[u].Mul(hSel[v])
		}
	}
}

func edWindowSelectors32Base(curr []Elem, out *[32]Elem) {
	b0, b1, b2, b3, b4 := curr[pokosColWB+0], curr[pokosColWB+1], curr[pokosColWB+2], curr[pokosColWB+3], curr[pokosColWB+4]
	e01 := curr[pokosColWP+0]
	e23 := curr[pokosColWP+1]
	e24 := curr[pokosColWP+2]
	e34 := curr[pokosColWP+3]
	e234 := curr[pokosColWP+4]
	one := Elem(1)

	var lSel [4]Elem
	lSel[0] = one.Sub(b0).Sub(b1).Add(e01)
	lSel[1] = b0.Sub(e01)
	lSel[2] = b1.Sub(e01)
	lSel[3] = e01

	var hSel [8]Elem
	hSel[0] = one.Sub(b2).Sub(b3).Sub(b4).Add(e23).Add(e24).Add(e34).Sub(e234)
	hSel[1] = b2.Sub(e23).Sub(e24).Add(e234)
	hSel[2] = b3.Sub(e23).Sub(e34).Add(e234)
	hSel[3] = e23.Sub(e234)
	hSel[4] = b4.Sub(e24).Sub(e34).Add(e234)
	hSel[5] = e24.Sub(e234)
	hSel[6] = e34.Sub(e234)
	hSel[7] = e234

	for v := 0; v < 8; v++ {
		for u := 0; u < 4; u++ {
			out[u+4*v] = lSel[u].Mul(hSel[v])
		}
	}
}

// evalPoKoSConstraintsExt evaluates the exact Horner-aggregated constraint polynomial C(z) over KoalaBear^8 (0 allocs).
func evalPoKoSConstraintsExt(
	prog *pokosCompiledProgram,
	curr []ExtElem,
	next []ExtElem,
	tmplSels []ExtElem,
	pre *pokosEvalPrecomp,
	alpha ExtElem,
	pi PoKoSPublicInputs,
) ExtElem {
	out, _ := evalPoKoSConstraintsCore(prog, curr, next, tmplSels, pre, alpha, pi, nil)
	return out
}

func evalPoKoSConstraintsCore(
	prog *pokosCompiledProgram,
	curr []ExtElem,
	next []ExtElem,
	tmplSels []ExtElem,
	pre *pokosEvalPrecomp,
	alpha ExtElem,
	pi PoKoSPublicInputs,
	baseBuf []Elem,
) (ExtElem, []Elem) {
	baseMode := baseBuf != nil
	var acc ExtElem
	emit := func(c ExtElem) {
		if baseMode {
			baseBuf = append(baseBuf, c[0])
			return
		}
		acc = acc.Mul(alpha).Add(c)
	}
	emitSel := func(sel, expr ExtElem) {
		if baseMode {
			baseBuf = append(baseBuf, sel[0].Mul(expr[0]))
			return
		}
		acc = acc.Mul(alpha).Add(sel.Mul(expr))
	}

	one := ExtOne()

	// 1. Global Stage-level boolean & zero-padding invariants.
	for c := 81; c <= 155; c++ {
		if baseMode {
			v := curr[c][0]
			baseBuf = append(baseBuf, pre.SelStage12[0].Mul(v.Mul(v.Sub(1))))
		} else {
			emitSel(pre.SelStage12, curr[c].Mul(curr[c].Sub(one)))
		}
	}
	for c := 156; c < pokosNumCols; c++ {
		emitSel(pre.SelStage12, curr[c])
	}
	for c := pokosColSBBase; c < pokosNumCols; c++ {
		if baseMode {
			v := curr[c][0]
			baseBuf = append(baseBuf, pre.SelStage3[0].Mul(v.Mul(v.Sub(1))))
		} else {
			emitSel(pre.SelStage3, curr[c].Mul(curr[c].Sub(one)))
		}
	}
	for c := 90; c <= 155; c++ {
		if baseMode {
			v := curr[c][0]
			baseBuf = append(baseBuf, pre.SelStage4[0].Mul(v.Mul(v.Sub(1))))
		} else {
			emitSel(pre.SelStage4, curr[c].Mul(curr[c].Sub(one)))
		}
	}
	for c := 159; c < pokosNumCols; c++ {
		emitSel(pre.SelStage4, curr[c])
	}

	// Shared precomputations reused across templates at this evaluation point.
	bPackedL0 := packBitsExt(curr, pokosColBBase, 22)
	bPackedL1 := packBitsExt(curr, pokosColBBase+22, 22)
	bPackedL2 := packBitsExt(curr, pokosColBBase+44, 20)

	var carry3 [3]ExtElem
	for k := 0; k < 3; k++ {
		carry3[k] = packBitsExt(curr, pokosColCBBase+3*k, 3)
	}
	const two22 = Elem(1 << 22)
	const two20 = Elem(1 << 20)

	var convR0R1, convR2Pdxy, convR0SP, convR1DP, convR2R3 [32]ExtElem
	if baseMode {
		const p64 = uint64(KoalaBearPrime)
		var currBase [130]Elem
		for i := 0; i < 128; i++ {
			currBase[i] = curr[i][0]
		}
		var wbwpCurr [pokosNumCols]Elem
		for i := pokosColWB; i < pokosColQ; i++ {
			wbwpCurr[i] = curr[i][0]
		}
		var sel32B [32]Elem
		edWindowSelectors32Base(wbwpCurr[:], &sel32B)

		var ptPdxyB, ptSPB, ptDPB [32]Elem
		for j := 0; j < 32; j++ {
			var s2, s3, s4 uint64
			for n := 0; n < 32; n++ {
				sn := uint64(sel32B[n])
				if sn == 0 {
					continue
				}
				var w2, w3, w4 uint64
				for w := 0; w < pokosEdWindows; w++ {
					ent := &prog.EdTable[w][n]
					if ent.Pdxy[j] != 0 {
						w2 += uint64(pre.WinOp2[w][0]) * uint64(ent.Pdxy[j])
					}
					if ent.SP[j] != 0 {
						w3 += uint64(pre.WinOp3[w][0]) * uint64(ent.SP[j])
					}
					if ent.DP[j] != 0 {
						w4 += uint64(pre.WinOp4[w][0]) * uint64(ent.DP[j])
					}
					if (w & 3) == 3 {
						w2 %= p64
						w3 %= p64
						w4 %= p64
					}
				}
				s2 = (s2 + sn*(w2%p64)) % p64
				s3 = (s3 + sn*(w3%p64)) % p64
				s4 = (s4 + sn*(w4%p64)) % p64
			}
			ptPdxyB[j] = Elem(s2)
			ptSPB[j] = Elem(s3)
			ptDPB[j] = Elem(s4)
		}
		var c1, c2, c3, c4, c5 [32]Elem
		conv38BaseAll(currBase[pokosColR0:pokosColR0+32], currBase[pokosColR1:pokosColR1+32], &c1)
		conv38BaseAll(currBase[pokosColR2:pokosColR2+32], ptPdxyB[:], &c2)
		conv38BaseAll(currBase[pokosColR0:pokosColR0+32], ptSPB[:], &c3)
		conv38BaseAll(currBase[pokosColR1:pokosColR1+32], ptDPB[:], &c4)
		conv38BaseAll(currBase[pokosColR2:pokosColR2+32], currBase[pokosColR3:pokosColR3+32], &c5)
		for m := 0; m < 32; m++ {
			convR0R1[m] = ExtFromBase(c1[m])
			convR2Pdxy[m] = ExtFromBase(c2[m])
			convR0SP[m] = ExtFromBase(c3[m])
			convR1DP[m] = ExtFromBase(c4[m])
			convR2R3[m] = ExtFromBase(c5[m])
		}
	} else {
		var sel32 [32]ExtElem
		edWindowSelectors32Ext(curr, &sel32)

		var ptPdxy, ptSP, ptDP [32]ExtElem
		for j := 0; j < 32; j++ {
			var s2, s3, s4 ExtElem
			for n := 0; n < 32; n++ {
				var w2, w3, w4 ExtElem
				for w := 0; w < pokosEdWindows; w++ {
					ent := &prog.EdTable[w][n]
					if ent.Pdxy[j] != 0 {
						w2 = w2.Add(pre.WinOp2[w].ScaleBase(ent.Pdxy[j]))
					}
					if ent.SP[j] != 0 {
						w3 = w3.Add(pre.WinOp3[w].ScaleBase(ent.SP[j]))
					}
					if ent.DP[j] != 0 {
						w4 = w4.Add(pre.WinOp4[w].ScaleBase(ent.DP[j]))
					}
				}
				s2 = s2.Add(sel32[n].Mul(w2))
				s3 = s3.Add(sel32[n].Mul(w3))
				s4 = s4.Add(sel32[n].Mul(w4))
			}
			ptPdxy[j] = s2
			ptSP[j] = s3
			ptDP[j] = s4
		}
		conv38ExtAll(curr[pokosColR0:pokosColR0+32], curr[pokosColR1:pokosColR1+32], &convR0R1)
		conv38ExtAll(curr[pokosColR2:pokosColR2+32], ptPdxy[:], &convR2Pdxy)
		conv38ExtAll(curr[pokosColR0:pokosColR0+32], ptSP[:], &convR0SP)
		conv38ExtAll(curr[pokosColR1:pokosColR1+32], ptDP[:], &convR1DP)
		conv38ExtAll(curr[pokosColR2:pokosColR2+32], curr[pokosColR3:pokosColR3+32], &convR2R3)
	}

	sbByte8 := packBitsExt(curr, pokosColSBBase, 8)
	sbCarry21 := packBitsExt(curr, pokosColSBBase+8, 21)

	emitCopyRange := func(sel ExtElem, lo, hi int, skipLo, skipHi int) {
		for c := lo; c < hi; c++ {
			if c >= skipLo && c < skipHi {
				continue
			}
			emitSel(sel, next[c].Sub(curr[c]))
		}
	}

	emitUnpackWord := func(sel ExtElem, w uint16) {
		base := int(w) * 3
		emitSel(sel, curr[base].Sub(bPackedL0))
		emitSel(sel, curr[base+1].Sub(bPackedL1))
		emitSel(sel, curr[base+2].Sub(bPackedL2))
	}

	emitAdd64 := func(sel ExtElem, sum0, sum1, sum2 ExtElem) {
		emitSel(sel, sum0.Sub(bPackedL0.Add(carry3[0].ScaleBase(two22))))
		emitSel(sel, sum1.Add(carry3[0]).Sub(bPackedL1.Add(carry3[1].ScaleBase(two22))))
		emitSel(sel, sum2.Add(carry3[1]).Sub(bPackedL2.Add(carry3[2].ScaleBase(two20))))
	}

	// 2. Per-template constraints in deterministic compiled order.
	for tIdx := range prog.Templates {
		tmpl := &prog.Templates[tIdx]
		sel := tmplSels[tIdx]

		switch tmpl.Kind {
		case opShaInit0:
			for i := 0; i < 8; i++ {
				l0, l1, l2 := splitWord22_22_20(sha512IV[i])
				emitSel(sel, curr[3*i].SubBase(l0))
				emitSel(sel, curr[3*i+1].SubBase(l1))
				emitSel(sel, curr[3*i+2].SubBase(l2))
			}
			l0, l1, l2 := splitWord22_22_20(0x8000000000000000)
			emitSel(sel, curr[36].SubBase(l0))
			emitSel(sel, curr[37].SubBase(l1))
			emitSel(sel, curr[38].SubBase(l2))
			for k := 13; k <= 22; k++ {
				emitSel(sel, curr[3*k])
				emitSel(sel, curr[3*k+1])
				emitSel(sel, curr[3*k+2])
			}
			emitSel(sel, curr[69].SubBase(256))
			emitSel(sel, curr[70])
			emitSel(sel, curr[71])
			for c := 72; c < 81; c++ {
				emitSel(sel, curr[c])
			}
			emitUnpackWord(sel, 8)
			emitCopyRange(sel, 0, 81, -1, -1)

		case opShaInit1, opShaInit2, opShaInit3:
			idx := uint16(tmpl.Kind - opShaInit0)
			emitUnpackWord(sel, 8+idx)
			emitCopyRange(sel, 0, 81, -1, -1)

		case opShaSched0:
			emitUnpackWord(sel, 9)
			for i := 0; i < 64; i++ {
				b1 := curr[pokosColBBase+((i+1)&63)]
				b8 := curr[pokosColBBase+((i+8)&63)]
				var b7 ExtElem
				if i+7 < 64 {
					b7 = curr[pokosColBBase+i+7]
				}
				emitSel(sel, next[pokosColBBase+i].Sub(xor3Ext(b1, b8, b7)))
			}
			emitCopyRange(sel, 0, 81, -1, -1)

		case opShaSched1:
			emitSel(sel, next[72].Sub(bPackedL0))
			emitSel(sel, next[73].Sub(bPackedL1))
			emitSel(sel, next[74].Sub(bPackedL2))
			emitCopyRange(sel, 0, 81, 72, 75)

		case opShaSched2:
			emitUnpackWord(sel, 22)
			for i := 0; i < 64; i++ {
				b19 := curr[pokosColBBase+((i+19)&63)]
				b61 := curr[pokosColBBase+((i+61)&63)]
				var b6 ExtElem
				if i+6 < 64 {
					b6 = curr[pokosColBBase+i+6]
				}
				emitSel(sel, next[pokosColBBase+i].Sub(xor3Ext(b19, b61, b6)))
			}
			emitCopyRange(sel, 0, 81, -1, -1)

		case opShaSched3:
			emitSel(sel, next[75].Sub(bPackedL0))
			emitSel(sel, next[76].Sub(bPackedL1))
			emitSel(sel, next[77].Sub(bPackedL2))
			emitCopyRange(sel, 0, 81, 75, 78)

		case opShaSched4:
			s0 := curr[75].Add(curr[51]).Add(curr[72]).Add(curr[24])
			s1 := curr[76].Add(curr[52]).Add(curr[73]).Add(curr[25])
			s2 := curr[77].Add(curr[53]).Add(curr[74]).Add(curr[26])
			emitAdd64(sel, s0, s1, s2)
			emitSel(sel, next[24].Sub(bPackedL0))
			emitSel(sel, next[25].Sub(bPackedL1))
			emitSel(sel, next[26].Sub(bPackedL2))
			emitCopyRange(sel, 0, 81, 24, 27)

		case opShaComp0:
			emitUnpackWord(sel, 4)
			for i := 0; i < 64; i++ {
				b14 := curr[pokosColBBase+((i+14)&63)]
				b18 := curr[pokosColBBase+((i+18)&63)]
				b41 := curr[pokosColBBase+((i+41)&63)]
				emitSel(sel, next[pokosColBBase+i].Sub(xor3Ext(b14, b18, b41)))
			}
			emitCopyRange(sel, 0, 81, -1, -1)

		case opShaComp1:
			emitSel(sel, next[72].Sub(bPackedL0))
			emitSel(sel, next[73].Sub(bPackedL1))
			emitSel(sel, next[74].Sub(bPackedL2))
			emitCopyRange(sel, 0, 81, 72, 75)

		case opShaComp2, opShaComp3, opShaComp4:
			q := uint16(tmpl.Kind - opShaComp2)
			w := sliceWidth(q)
			emitSel(sel, curr[wordCol(4, q)].Sub(packBitsExt(curr, pokosColBBase, w)))
			emitSel(sel, curr[wordCol(5, q)].Sub(packBitsExt(curr, pokosColBBase+22, w)))
			emitSel(sel, curr[wordCol(6, q)].Sub(packBitsExt(curr, pokosColBBase+44, w)))
			var outLimb ExtElem
			for i := w - 1; i >= 0; i-- {
				ch := chBitExt(curr[pokosColBBase+i], curr[pokosColBBase+22+i], curr[pokosColBBase+44+i])
				outLimb = outLimb.Add(outLimb).Add(ch)
			}
			dstCol := wordCol(25, q)
			emitSel(sel, next[dstCol].Sub(outLimb))
			emitCopyRange(sel, 0, 81, dstCol, dstCol+1)

		case opShaComp5:
			// Note: pre.ShaK512Limbs[q] ALREADY equals sum_t K512_q[t] * L_{r_t}(z), so multiply non-K terms by sel
			// and add pre.ShaK512Limbs[q] directly (keeping degree <= 2N instead of 3N!).
			lhs0 := sel.Mul(curr[21].Add(curr[72]).Add(curr[75]).Add(curr[24])).Add(pre.ShaK512Limbs[0])
			lhs1 := sel.Mul(curr[22].Add(curr[73]).Add(curr[76]).Add(curr[25]).Add(carry3[0])).Add(pre.ShaK512Limbs[1])
			lhs2 := sel.Mul(curr[23].Add(curr[74]).Add(curr[77]).Add(curr[26]).Add(carry3[1])).Add(pre.ShaK512Limbs[2])
			emit(lhs0.Sub(sel.Mul(bPackedL0.Add(carry3[0].ScaleBase(two22)))))
			emit(lhs1.Sub(sel.Mul(bPackedL1.Add(carry3[1].ScaleBase(two22)))))
			emit(lhs2.Sub(sel.Mul(bPackedL2.Add(carry3[2].ScaleBase(two20)))))
			emitSel(sel, next[72].Sub(bPackedL0))
			emitSel(sel, next[73].Sub(bPackedL1))
			emitSel(sel, next[74].Sub(bPackedL2))
			emitCopyRange(sel, 0, 81, 72, 75)

		case opShaComp6:
			emitUnpackWord(sel, 0)
			for i := 0; i < 64; i++ {
				b28 := curr[pokosColBBase+((i+28)&63)]
				b34 := curr[pokosColBBase+((i+34)&63)]
				b39 := curr[pokosColBBase+((i+39)&63)]
				emitSel(sel, next[pokosColBBase+i].Sub(xor3Ext(b28, b34, b39)))
			}
			emitCopyRange(sel, 0, 81, -1, -1)

		case opShaComp7:
			emitSel(sel, next[75].Sub(bPackedL0))
			emitSel(sel, next[76].Sub(bPackedL1))
			emitSel(sel, next[77].Sub(bPackedL2))
			emitCopyRange(sel, 0, 81, 75, 78)

		case opShaComp8, opShaComp9, opShaComp10:
			q := uint16(tmpl.Kind - opShaComp8)
			w := sliceWidth(q)
			emitSel(sel, curr[wordCol(0, q)].Sub(packBitsExt(curr, pokosColBBase, w)))
			emitSel(sel, curr[wordCol(1, q)].Sub(packBitsExt(curr, pokosColBBase+22, w)))
			emitSel(sel, curr[wordCol(2, q)].Sub(packBitsExt(curr, pokosColBBase+44, w)))
			var outLimb ExtElem
			for i := w - 1; i >= 0; i-- {
				mj := majBitExt(curr[pokosColBBase+i], curr[pokosColBBase+22+i], curr[pokosColBBase+44+i])
				outLimb = outLimb.Add(outLimb).Add(mj)
			}
			dstCol := wordCol(26, q)
			emitSel(sel, next[dstCol].Sub(outLimb))
			emitCopyRange(sel, 0, 81, dstCol, dstCol+1)

		case opShaComp11:
			emitAdd64(sel, curr[9].Add(curr[72]), curr[10].Add(curr[73]), curr[11].Add(curr[74]))
			emitSel(sel, next[9].Sub(bPackedL0))
			emitSel(sel, next[10].Sub(bPackedL1))
			emitSel(sel, next[11].Sub(bPackedL2))
			emitCopyRange(sel, 0, 81, 9, 12)

		case opShaComp12:
			emitAdd64(
				sel,
				curr[72].Add(curr[75]).Add(curr[78]),
				curr[73].Add(curr[76]).Add(curr[79]),
				curr[74].Add(curr[77]).Add(curr[80]),
			)
			// a' = a_new
			emitSel(sel, next[0].Sub(bPackedL0))
			emitSel(sel, next[1].Sub(bPackedL1))
			emitSel(sel, next[2].Sub(bPackedL2))
			// b', c', d' = a, b, c
			for c := 0; c < 9; c++ {
				emitSel(sel, next[3+c].Sub(curr[c]))
			}
			// e' = e_new (in curr W_3 = col[9..11])
			for q := 0; q < 3; q++ {
				emitSel(sel, next[12+q].Sub(curr[9+q]))
			}
			// f', g', h' = e, f, g (curr col[12..20] -> next col[15..23])
			for c := 12; c < 21; c++ {
				emitSel(sel, next[3+c].Sub(curr[c]))
			}
			// Rotate M_0..M_15 left by 1 word (col[24..71]).
			for c := 24; c < 69; c++ {
				emitSel(sel, next[c].Sub(curr[c+3]))
			}
			for q := 0; q < 3; q++ {
				emitSel(sel, next[69+q].Sub(curr[24+q]))
			}
			emitCopyRange(sel, 72, 81, -1, -1)

		case opShaFF0, opShaFF1, opShaFF2, opShaFF3:
			idx := int(tmpl.Kind - opShaFF0)
			iv0, iv1, iv2 := splitWord22_22_20(sha512IV[idx])
			emitAdd64(
				sel,
				curr[3*idx].AddBase(iv0),
				curr[3*idx+1].AddBase(iv1),
				curr[3*idx+2].AddBase(iv2),
			)
			emitSel(sel, next[3*idx].Sub(bPackedL0))
			emitSel(sel, next[3*idx+1].Sub(bPackedL1))
			emitSel(sel, next[3*idx+2].Sub(bPackedL2))
			emitCopyRange(sel, 0, 81, 3*idx, 3*idx+3)

		case opClamp0, opClamp1, opClamp2, opClamp3:
			idx := uint16(tmpl.Kind - opClamp0)
			emitUnpackWord(sel, idx)
			// Build 64 byte-swapped (+ clamped) bits from curr.B[0..63]:
			// BE byte j (0..7) has bit b (0..7) at B[(7-j)*8 + b], which becomes LE bit 8*j + b!
			var leBits [64]ExtElem
			for j := 0; j < 8; j++ {
				for b := 0; b < 8; b++ {
					leBits[8*j+b] = curr[pokosColBBase+(7-j)*8+b]
				}
			}
			if idx == 0 {
				leBits[0] = ExtZero()
				leBits[1] = ExtZero()
				leBits[2] = ExtZero()
			} else if idx == 3 {
				leBits[62] = one
				leBits[63] = ExtZero()
			}
			var l0, l1, l2 ExtElem
			for i := 21; i >= 0; i-- {
				l0 = l0.Add(l0).Add(leBits[i])
				l1 = l1.Add(l1).Add(leBits[22+i])
			}
			for i := 19; i >= 0; i-- {
				l2 = l2.Add(l2).Add(leBits[44+i])
			}
			dst := int(4+idx) * 3
			emitSel(sel, next[dst].Sub(l0))
			emitSel(sel, next[dst+1].Sub(l1))
			emitSel(sel, next[dst+2].Sub(l2))
			emitCopyRange(sel, 0, 81, dst, dst+3)

		case opScalarPack0:
			emitUnpackWord(sel, 4)
			emitSel(sel, next[24].Sub(packBitsExt(curr, pokosColBBase, 30)))
			emitSel(sel, next[27].Sub(packBitsExt(curr, pokosColBBase+30, 30)))
			emitSel(sel, next[51].Sub(packBitsExt(curr, pokosColBBase+60, 4)))
			for c := 0; c < 81; c++ {
				if c == 24 || c == 27 || c == 51 {
					continue
				}
				emitSel(sel, next[c].Sub(curr[c]))
			}

		case opScalarPack1:
			emitUnpackWord(sel, 5)
			emitSel(sel, next[30].Sub(curr[51].Add(packBitsExt(curr, pokosColBBase, 26).ScaleBase(16))))
			emitSel(sel, next[33].Sub(packBitsExt(curr, pokosColBBase+26, 30)))
			emitSel(sel, next[51].Sub(packBitsExt(curr, pokosColBBase+56, 8)))
			for c := 0; c < 81; c++ {
				if c == 30 || c == 33 || c == 51 {
					continue
				}
				emitSel(sel, next[c].Sub(curr[c]))
			}

		case opScalarPack2:
			emitUnpackWord(sel, 6)
			emitSel(sel, next[36].Sub(curr[51].Add(packBitsExt(curr, pokosColBBase, 22).ScaleBase(256))))
			emitSel(sel, next[39].Sub(packBitsExt(curr, pokosColBBase+22, 30)))
			emitSel(sel, next[51].Sub(packBitsExt(curr, pokosColBBase+52, 12)))
			for c := 0; c < 81; c++ {
				if c == 36 || c == 39 || c == 51 {
					continue
				}
				emitSel(sel, next[c].Sub(curr[c]))
			}

		case opScalarPack3:
			emitUnpackWord(sel, 7)
			emitSel(sel, curr[pokosColBBase+63])
			emitSel(sel, curr[pokosColBBase+62].Sub(one))
			// Initialize Stage 3: R0=0, R1=1, R2=0, R3=0, sc[0..8], wb=0, wp=0, q=0 (c_run unconstrained for bit 29 on WinShift).
			for c := 0; c < pokosColSC; c++ {
				if c == pokosColR1 {
					emitSel(sel, next[c].Sub(one))
				} else {
					emitSel(sel, next[c])
				}
			}
			for j := 0; j < 6; j++ {
				emitSel(sel, next[pokosColSC+j].Sub(curr[24+3*j]))
			}
			emitSel(sel, next[pokosColSC+6].Sub(curr[51].Add(packBitsExt(curr, pokosColBBase, 18).ScaleBase(4096))))
			emitSel(sel, next[pokosColSC+7].Sub(packBitsExt(curr, pokosColBBase+18, 30)))
			emitSel(sel, next[pokosColSC+8].Sub(packBitsExt(curr, pokosColBBase+48, 15)))
			for c := pokosColWB; c <= pokosColQ; c++ {
				emitSel(sel, next[c])
			}

		case opEdWinShiftInLimb, opEdWinShiftNextReg:
			// Boolean-check bit 29 stored in curr[pokosColCRun], and verify sc[0] == pack29(SB) + 2^29 * c_run.
			bit29 := curr[pokosColCRun]
			emitSel(sel, bit29.Mul(bit29.Sub(one)))
			sc0Packed := packBitsExt(curr, pokosColSBBase, 29).Add(bit29.ScaleBase(1 << 29))
			emitSel(sel, curr[pokosColSC].Sub(sc0Packed))

			b0, b1, b2, b3, b4 := curr[pokosColSBBase+0], curr[pokosColSBBase+1], curr[pokosColSBBase+2], curr[pokosColSBBase+3], curr[pokosColSBBase+4]
			for i := 0; i < 5; i++ {
				emitSel(sel, next[pokosColWB+i].Sub(curr[pokosColSBBase+i]))
			}
			emitSel(sel, next[pokosColWP+0].Sub(b0.Mul(b1)))
			emitSel(sel, next[pokosColWP+1].Sub(b2.Mul(b3)))
			emitSel(sel, next[pokosColWP+2].Sub(b2.Mul(b4)))
			emitSel(sel, next[pokosColWP+3].Sub(b3.Mul(b4)))
			emitSel(sel, next[pokosColWP+4].Sub(next[pokosColWP+1].Mul(b4)))
			emitSel(sel, next[pokosColCRun])

			if tmpl.Kind == opEdWinShiftInLimb {
				emitSel(sel, next[pokosColSC].Sub(packBitsExt(curr, pokosColSBBase+5, 24).Add(bit29.ScaleBase(1<<24))))
				emitCopyRange(sel, pokosColSC+1, pokosColSC+9, -1, -1)
			} else {
				for j := 0; j < 8; j++ {
					emitSel(sel, next[pokosColSC+j].Sub(curr[pokosColSC+j+1]))
				}
				emitSel(sel, next[pokosColSC+8])
			}
			// Preserve R0, R1, R2 across window shift (R3 and Q on next are freely loaded for Op 1!).
			emitCopyRange(sel, 0, 96, -1, -1)

		case opEdQUnpack:
			emitSel(sel, curr[pokosColQ].Sub(packBitsExt(curr, pokosColSBBase, 17)))
			emitSel(sel, curr[pokosColCRun])
			emitCopyRange(sel, 0, 149, -1, -1)

		case opEdModByte:
			mode := tmpl.Param0
			m := int(tmpl.Param1)
			emitSel(sel, curr[pokosColR3+m].Sub(sbByte8))
			if m == 31 {
				emitSel(sel, curr[pokosColSBBase+7])
				for b := 8; b < 29; b++ {
					emitSel(sel, curr[pokosColSBBase+b])
				}
			}

			// Note: With pokosShaveRows = 80 (deg(T_j) <= N - 81), for modes 2, 3, 4:
			// ptPdxy/ptSP/ptDP carry WinOp{2,3,4}[w] (deg <= (N-1) + 2(N-81) = 3N - 163),
			// convR2Pdxy/convR0SP/convR1DP have deg <= 4N - 244, and multiplying by sel (deg N-1) gives deg <= 5N - 245 < 5N.
			var posM, negM ExtElem
			switch mode {
			case edMod1Txy:
				posM = convR0R1[m]
			case edMod2Tau:
				posM = convR2Pdxy[m]
			case edMod3KarA:
				posM = convR0SP[m]
			case edMod4KarB:
				posM = convR1DP[m]
			case edMod5SolX:
				posM = curr[pokosColR0+m]
				negM = curr[pokosColR3+m].Add(convR2R3[m].Add(convR2R3[m]))
			case edMod6SolY:
				posM = curr[pokosColR1+m].Add(convR2R3[m].Add(convR2R3[m]))
				negM = curr[pokosColR3+m]
			}

			if m == 0 {
				const lhsBias = Elem(256 * pokosBiasC)
				const rhsBias = Elem(19 * pokosBiasQ)
				lhs := posM.Add(curr[pokosColQ].ScaleBase(19)).AddBase(lhsBias)
				rhs := negM.Add(curr[pokosColR3+0]).AddBase(rhsBias).Add(sbCarry21.ScaleBase(256))
				emitSel(sel, lhs.Sub(rhs))
				emitSel(sel, next[pokosColCRun].Sub(sbCarry21))
				emitCopyRange(sel, 0, 148, -1, -1)
			} else if m < 31 {
				const lhsBias = Elem(256 * pokosBiasC)
				const rhsBias = Elem(pokosBiasC)
				lhs := posM.Add(curr[pokosColCRun]).AddBase(lhsBias)
				rhs := negM.Add(curr[pokosColR3+m]).AddBase(rhsBias).Add(sbCarry21.ScaleBase(256))
				emitSel(sel, lhs.Sub(rhs))
				emitSel(sel, next[pokosColCRun].Sub(sbCarry21))
				emitCopyRange(sel, 0, 148, -1, -1)
			} else {
				const lhsBias = Elem(128 * pokosBiasQ)
				const rhsBias = Elem(pokosBiasC)
				lhs := posM.Add(curr[pokosColCRun]).AddBase(lhsBias)
				rhs := negM.Add(curr[pokosColR3+31]).AddBase(rhsBias).Add(curr[pokosColQ].ScaleBase(128))
				emitSel(sel, lhs.Sub(rhs))

				dstBase := pokosColR2
				if mode == edMod3KarA || mode == edMod5SolX {
					dstBase = pokosColR0
				} else if mode == edMod4KarB || mode == edMod6SolY {
					dstBase = pokosColR1
				}
				for j := 0; j < 32; j++ {
					emitSel(sel, next[dstBase+j].Sub(curr[pokosColR3+j]))
				}
				// Preserve the other two main registers in R0..R2.
				for c := 0; c < 96; c++ {
					if c >= dstBase && c < dstBase+32 {
						continue
					}
					emitSel(sel, next[c].Sub(curr[c]))
				}
				// Preserve sc, wb, wp across all 6 modes.
				emitCopyRange(sel, pokosColSC, pokosColQ, -1, -1)
				if mode == edMod2Tau || mode == edMod4KarB || mode == edMod6SolY {
					// R3 copied, Q zeroed; CRun zeroed on mode 2 & 4 (free bit29 on mode 6 -> WinShift, or overwritten by CanonXInit).
					emitCopyRange(sel, pokosColR3, pokosColR3+32, -1, -1)
					emitSel(sel, next[pokosColQ])
					if mode != edMod6SolY {
						emitSel(sel, next[pokosColCRun])
					}
				} else {
					// Modes 1, 3, 5 immediately transition into opEdQUnpack (which loads new R3 and Q; CRun == 0).
					emitSel(sel, next[pokosColCRun])
				}
			}

		case opEdPrep1:
			for m := 0; m < 32; m++ {
				emitSel(sel, next[pokosColR0+m].Sub(curr[pokosColR0+m].Add(curr[pokosColR1+m])))
				p2 := Elem(2 * ed25519PrimeBytes[m])
				emitSel(sel, next[pokosColR1+m].Sub(curr[pokosColR1+m].AddBase(p2).Sub(curr[pokosColR0+m])))
			}
			emitCopyRange(sel, pokosColR2, pokosColR3, -1, -1)
			emitCopyRange(sel, pokosColSC, pokosColQ, -1, -1)
			emitSel(sel, next[pokosColCRun])

		case opEdPrep2:
			for m := 0; m < 32; m++ {
				p2 := Elem(2 * ed25519PrimeBytes[m])
				emitSel(sel, next[pokosColR0+m].Sub(curr[pokosColR0+m].AddBase(p2).Sub(curr[pokosColR1+m])))
				emitSel(sel, next[pokosColR1+m].Sub(curr[pokosColR0+m].Add(curr[pokosColR1+m])))
			}
			emitCopyRange(sel, pokosColR2, pokosColR3, -1, -1)
			emitCopyRange(sel, pokosColSC, pokosColQ, -1, -1)
			emitSel(sel, next[pokosColCRun])

		case opEdCanonXInit, opEdCanonYInit:
			if tmpl.Kind == opEdCanonXInit {
				emitSel(sel, curr[pokosColCRun])
			}
			emitSel(sel, next[pokosColCRun].SubBase(19))
			emitCopyRange(sel, 0, 148, -1, -1)

		case opEdCanonXByte, opEdCanonYByte:
			m := int(tmpl.Param1)
			srcBase := pokosColR0
			if tmpl.Kind == opEdCanonYByte {
				srcBase = pokosColR1
			}
			carryBit := curr[pokosColSBBase+8]
			lhs := curr[srcBase+m].Add(curr[pokosColCRun])
			rhs := sbByte8.Add(carryBit.ScaleBase(256))
			emitSel(sel, lhs.Sub(rhs))
			if m < 31 {
				emitSel(sel, next[pokosColCRun].Sub(carryBit))
			} else {
				// Enforce U + 19 < 2^255: top byte V_31 < 128 (SB[7] == 0) AND carry out == 0 (SB[8] == 0)!
				emitSel(sel, curr[pokosColSBBase+7])
				emitSel(sel, carryBit)
				emitSel(sel, next[pokosColCRun])
			}
			emitCopyRange(sel, 0, 148, -1, -1)

		case opEdPackPubKeyA:
			emitSel(sel, curr[pokosColR0].Sub(sbByte8))
			signBit := curr[pokosColSBBase+0]
			for m := 0; m < 31; m++ {
				emitSel(sel, next[pokosColR0+m].Sub(curr[pokosColR1+m]))
			}
			emitSel(sel, next[pokosColR0+31].Sub(curr[pokosColR1+31].Add(signBit.ScaleBase(128))))
			for c := 32; c < 149; c++ {
				emitSel(sel, next[c])
			}

		case opCheckExpectedPK:
			if pi.HasExposedPK == 1 {
				for m := 0; m < 32; m++ {
					emitSel(sel, curr[pokosColR0+m].SubBase(Elem(pi.ExpectedPubKeyA[m])))
				}
			}
			for m := 0; m < 32; m++ {
				emitSel(sel, next[15+m].Sub(curr[pokosColR0+m]))
			}
			for c := 12; c < 15; c++ {
				emitSel(sel, next[c])
			}
			for c := 47; c < 90; c++ {
				emitSel(sel, next[c])
			}
			for c := 156; c < 159; c++ {
				emitSel(sel, next[c])
			}

		case opKeccakAbsorb0, opKeccakAbsorb1, opKeccakAbsorb2:
			idx := int(tmpl.Kind - opKeccakAbsorb0)
			emitUnpackWord(sel, uint16(idx))
			for j := 0; j < 8; j++ {
				emitSel(sel, curr[15+8*idx+j].Sub(packBitsExt(curr, pokosColBBase+8*j, 8)))
			}
			emitCopyRange(sel, 0, 90, -1, -1)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opKeccakAbsorb3:
			emitUnpackWord(sel, 3)
			for j := 0; j < 8; j++ {
				emitSel(sel, curr[15+24+j].Sub(packBitsExt(curr, pokosColBBase+8*j, 8)))
			}
			emitCopyRange(sel, 0, 12, -1, -1)
			// W_4 = 0x06, W_5..W_15 = 0, W_16 = 0x80000000_00000000, W_17..W_29 = 0, wordT = 0.
			emitSel(sel, next[12].SubBase(0x06))
			emitSel(sel, next[13])
			emitSel(sel, next[14])
			for c := 15; c < 48; c++ {
				emitSel(sel, next[c])
			}
			l0, l1, l2 := splitWord22_22_20(0x8000000000000000)
			emitSel(sel, next[48].SubBase(l0))
			emitSel(sel, next[49].SubBase(l1))
			emitSel(sel, next[50].SubBase(l2))
			for c := 51; c < 90; c++ {
				emitSel(sel, next[c])
			}
			for c := 156; c < 159; c++ {
				emitSel(sel, next[c])
			}

		case opKeccakThetaC1:
			x, q := tmpl.Param0, tmpl.Param1
			w := sliceWidth(q)
			emitSel(sel, curr[wordCol(x+0, q)].Sub(packBitsExt(curr, pokosColBBase, w)))
			emitSel(sel, curr[wordCol(x+5, q)].Sub(packBitsExt(curr, pokosColBBase+22, w)))
			emitSel(sel, curr[wordCol(x+10, q)].Sub(packBitsExt(curr, pokosColBBase+44, w)))
			var outLimb ExtElem
			for i := w - 1; i >= 0; i-- {
				xb := xor3Ext(curr[pokosColBBase+i], curr[pokosColBBase+22+i], curr[pokosColBBase+44+i])
				outLimb = outLimb.Add(outLimb).Add(xb)
			}
			dst := wordCol(25+x, q)
			emitSel(sel, next[dst].Sub(outLimb))
			emitCopyRange(sel, 0, 90, dst, dst+1)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opKeccakThetaC2:
			x, q := tmpl.Param0, tmpl.Param1
			w := sliceWidth(q)
			emitSel(sel, curr[wordCol(25+x, q)].Sub(packBitsExt(curr, pokosColBBase, w)))
			emitSel(sel, curr[wordCol(x+15, q)].Sub(packBitsExt(curr, pokosColBBase+22, w)))
			emitSel(sel, curr[wordCol(x+20, q)].Sub(packBitsExt(curr, pokosColBBase+44, w)))
			var outLimb ExtElem
			for i := w - 1; i >= 0; i-- {
				xb := xor3Ext(curr[pokosColBBase+i], curr[pokosColBBase+22+i], curr[pokosColBBase+44+i])
				outLimb = outLimb.Add(outLimb).Add(xb)
			}
			dst := wordCol(25+x, q)
			emitSel(sel, next[dst].Sub(outLimb))
			emitCopyRange(sel, 0, 90, dst, dst+1)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opKeccakThetaD0:
			cPrev, cNext, dstW := tmpl.Param0, tmpl.Param1, uint16(tmpl.Param2)
			emitUnpackWord(sel, cPrev)
			cNextBase := int(cNext) * 3
			emitSel(sel, curr[cNextBase].Sub(packBitsExt(next, pokosColBBase, 22)))
			emitSel(sel, curr[cNextBase+1].Sub(packBitsExt(next, pokosColBBase+22, 22)))
			emitSel(sel, curr[cNextBase+2].Sub(packBitsExt(next, pokosColBBase+44, 20)))

			var dBits [64]ExtElem
			for i := 0; i < 64; i++ {
				rotBit := next[pokosColBBase+((i+63)&63)]
				dBits[i] = xor2Ext(curr[pokosColBBase+i], rotBit)
			}
			var l0, l1, l2 ExtElem
			for i := 21; i >= 0; i-- {
				l0 = l0.Add(l0).Add(dBits[i])
				l1 = l1.Add(l1).Add(dBits[22+i])
			}
			for i := 19; i >= 0; i-- {
				l2 = l2.Add(l2).Add(dBits[44+i])
			}
			dstBase := int(dstW) * 3 // 156
			emitSel(sel, next[dstBase].Sub(l0))
			emitSel(sel, next[dstBase+1].Sub(l1))
			emitSel(sel, next[dstBase+2].Sub(l2))
			emitCopyRange(sel, 0, 90, -1, -1)

		case opKeccakThetaD1, opKeccakRho1:
			emitCopyRange(sel, 0, 90, -1, -1)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opKeccakRho0:
			lane, dWord := tmpl.Param0, tmpl.Param1
			emitUnpackWord(sel, dWord)
			laneBase := int(lane) * 3
			emitSel(sel, curr[laneBase].Sub(packBitsExt(next, pokosColBBase, 22)))
			emitSel(sel, curr[laneBase+1].Sub(packBitsExt(next, pokosColBBase+22, 22)))
			emitSel(sel, curr[laneBase+2].Sub(packBitsExt(next, pokosColBBase+44, 20)))

			rho := int(keccakRhoOffsets[lane])
			var rotBits [64]ExtElem
			for i := 0; i < 64; i++ {
				srcIdx := (i - rho + 64) & 63
				rotBits[i] = xor2Ext(curr[pokosColBBase+srcIdx], next[pokosColBBase+srcIdx])
			}
			var l0, l1, l2 ExtElem
			for i := 21; i >= 0; i-- {
				l0 = l0.Add(l0).Add(rotBits[i])
				l1 = l1.Add(l1).Add(rotBits[22+i])
			}
			for i := 19; i >= 0; i-- {
				l2 = l2.Add(l2).Add(rotBits[44+i])
			}
			emitSel(sel, next[laneBase].Sub(l0))
			emitSel(sel, next[laneBase+1].Sub(l1))
			emitSel(sel, next[laneBase+2].Sub(l2))
			emitCopyRange(sel, 0, 90, laneBase, laneBase+3)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opKeccakPi:
			for x := uint16(0); x < 5; x++ {
				for y := uint16(0); y < 5; y++ {
					srcBase := int(x+5*y) * 3
					dstBase := int(y+5*((2*x+3*y)%5)) * 3
					for q := 0; q < 3; q++ {
						emitSel(sel, next[dstBase+q].Sub(curr[srcBase+q]))
					}
				}
			}
			emitCopyRange(sel, 75, 90, -1, -1)
			for c := 156; c < 159; c++ {
				emitSel(sel, next[c])
			}

		case opKeccakSaveRow:
			y := tmpl.Param0
			s0 := int(0+5*y) * 3
			s1 := int(1+5*y) * 3
			for q := 0; q < 3; q++ {
				emitSel(sel, next[75+q].Sub(curr[s0+q]))
				emitSel(sel, next[78+q].Sub(curr[s1+q]))
			}
			emitCopyRange(sel, 0, 75, -1, -1)
			emitCopyRange(sel, 81, 90, -1, -1)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opKeccakChi:
			dstLane, q := tmpl.Param0, tmpl.Param1
			in0 := uint16((tmpl.Param2 >> 16) & 0xff)
			in1 := uint16((tmpl.Param2 >> 8) & 0xff)
			in2 := uint16(tmpl.Param2 & 0xff)
			w := sliceWidth(q)
			emitSel(sel, curr[wordCol(in0, q)].Sub(packBitsExt(curr, pokosColBBase, w)))
			emitSel(sel, curr[wordCol(in1, q)].Sub(packBitsExt(curr, pokosColBBase+22, w)))
			emitSel(sel, curr[wordCol(in2, q)].Sub(packBitsExt(curr, pokosColBBase+44, w)))
			var outLimb ExtElem
			for i := w - 1; i >= 0; i-- {
				cb := chiBitExt(curr[pokosColBBase+i], curr[pokosColBBase+22+i], curr[pokosColBBase+44+i])
				outLimb = outLimb.Add(outLimb).Add(cb)
			}
			dst := wordCol(dstLane, q)
			emitSel(sel, next[dst].Sub(outLimb))
			emitCopyRange(sel, 0, 90, dst, dst+1)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opKeccakChiIota:
			// Lane 0 XORs dynamic round constant RC[ir], whose non-zero bit positions lie exclusively
			// in {0, 1, 3, 7, 15, 31, 63}:
			//   q == 0 (bits 0..21)              : RC bits in {0, 1, 3, 7, 15}
			//   q == 1 (bits 22..43, local 0..21): RC bit at local bit 9  (bit 31 = 22 + 9)
			//   q == 2 (bits 44..63, local 0..19): RC bit at local bit 19 (bit 63 = 44 + 19)
			// Each active RC bit polynomial pre.KeccakIotaBits[b] flips chiBits[pos] via
			// chi XOR rc = chi + rc * (1 - 2 * chi).
			dstLane, q := tmpl.Param0, tmpl.Param1
			in0 := uint16((tmpl.Param2 >> 16) & 0xff)
			in1 := uint16((tmpl.Param2 >> 8) & 0xff)
			in2 := uint16(tmpl.Param2 & 0xff)
			w := sliceWidth(q)
			emitSel(sel, curr[wordCol(in0, q)].Sub(packBitsExt(curr, pokosColBBase, w)))
			emitSel(sel, curr[wordCol(in1, q)].Sub(packBitsExt(curr, pokosColBBase+22, w)))
			emitSel(sel, curr[wordCol(in2, q)].Sub(packBitsExt(curr, pokosColBBase+44, w)))

			var chiBits [22]ExtElem
			for i := 0; i < w; i++ {
				chiBits[i] = chiBitExt(curr[pokosColBBase+i], curr[pokosColBBase+22+i], curr[pokosColBBase+44+i])
			}
			// Apply sel * chiLimb + sum_{b in activeRCBits(q)} rcBitPoly_b * (1 - 2*chiBits[b]) * 2^b.
			// Identity: when rcBit == 0, chi + 0*(1 - 2*chi) = chi; when rcBit == 1, chi + 1 - 2*chi = 1 - chi = chi XOR 1.
			// Degree: rcBitPoly (deg <= N-1) * chiBits[b] (deg <= 3*(N-81)) = deg <= 4N - 244 < 5N - 245.
			var plainOut ExtElem
			for i := w - 1; i >= 0; i-- {
				plainOut = plainOut.Add(plainOut).Add(chiBits[i])
			}
			dst := wordCol(dstLane, q)
			diff := sel.Mul(next[dst].Sub(plainOut)).Sub(evalKeccakIotaDeltaExt(prog, pre, q, chiBits[:]))
			emit(diff)
			emitCopyRange(sel, 0, 90, dst, dst+1)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opFinalAddr0, opFinalAddr1:
			idx := int(tmpl.Kind - opFinalAddr0)
			emitUnpackWord(sel, uint16(idx))
			for j := 0; j < 8; j++ {
				targetByte := Elem(pi.TargetAddress[1+8*idx+j])
				emitSel(sel, packBitsExt(curr, pokosColBBase+8*j, 8).SubBase(targetByte))
			}
			emitCopyRange(sel, 0, 90, -1, -1)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opFinalAddr2:
			emitUnpackWord(sel, 2)
			for j := 0; j < 3; j++ {
				targetByte := Elem(pi.TargetAddress[1+16+j])
				emitSel(sel, packBitsExt(curr, pokosColBBase+8*j, 8).SubBase(targetByte))
			}
			emitCopyRange(sel, 0, 90, -1, -1)
			emitCopyRange(sel, 156, 159, -1, -1)

		case opFinalHalt:
			// Terminal active row; no outgoing transition into blinding tail.
		}
	}

	return acc, baseBuf
}

func evalKeccakIotaDeltaExt(prog *pokosCompiledProgram, pre *pokosEvalPrecomp, q uint16, chiBits []ExtElem) ExtElem {
	_ = prog
	one := ExtOne()
	addTerm := func(acc ExtElem, rcBit, chiBit ExtElem, localShift uint) ExtElem {
		// rcBit * (1 - 2*chiBit) * 2^localShift
		oneMinus2Chi := one.Sub(chiBit.Add(chiBit))
		return acc.Add(rcBit.Mul(oneMinus2Chi).ScaleBase(Elem(uint32(1) << localShift)))
	}
	var delta ExtElem
	switch q {
	case 0:
		delta = addTerm(delta, pre.KeccakIotaBits[0], chiBits[0], 0)
		delta = addTerm(delta, pre.KeccakIotaBits[1], chiBits[1], 1)
		delta = addTerm(delta, pre.KeccakIotaBits[2], chiBits[3], 3)
		delta = addTerm(delta, pre.KeccakIotaBits[3], chiBits[7], 7)
		delta = addTerm(delta, pre.KeccakIotaBits[4], chiBits[15], 15)
	case 1:
		delta = addTerm(delta, pre.KeccakIotaBits[5], chiBits[31-22], 31-22)
	case 2:
		delta = addTerm(delta, pre.KeccakIotaBits[6], chiBits[63-44], 63-44)
	}
	return delta
}

// evalPoKoSAIRCoset evaluates C(x_u) across the quotient LDE coset D_quot in parallel across all CPU cores,
// reusing the exact same evalPoKoSConstraintsExt polynomial evaluator as VerifyWHIRStarkV1.
func evalPoKoSAIRCoset(
	quotSize int,
	stride int,
	stepNext int,
	traceLDENat [][]Elem,
	alpha ExtElem,
	rawPublicInputs []byte,
	out []ExtElem,
) bool {
	pi, ok := DecodePoKoSPublicInputs(rawPublicInputs)
	if !ok || len(traceLDENat) != pokosNumCols || len(out) != quotSize {
		return false
	}
	if quotSize%pokosTraceLen != 0 {
		return false
	}
	lFactor := quotSize / pokosTraceLen
	logL := 0
	for (1 << uint(logL)) < lFactor {
		logL++
	}
	if (1 << uint(logL)) != lFactor {
		return false
	}

	prog := getPoKoSProgram()
	numTmpls := len(prog.Templates)

	// Build LDEs for all fixed/dynamic selector polynomials in parallel over F_p.
	// Total base-field selector vectors:
	//   numTmpls + 3 (Stage12, Stage3, Stage4) + 3 (ShaK512) + 7 (KeccakIotaBits) + 3*51 (WinOp2/3/4)
	const offStage12 = 0
	const offStage3 = 1
	const offStage4 = 2
	const offShaK = 3
	const offIota = 6
	const offWin2 = 13
	const offWin3 = offWin2 + pokosEdWindows
	const offWin4 = offWin3 + pokosEdWindows
	const offTmpls = offWin4 + pokosEdWindows
	totalPolys := offTmpls + numTmpls

	hVecs := make([][]Elem, totalPolys)
	for i := 0; i < totalPolys; i++ {
		hVecs[i] = make([]Elem, pokosTraceLen)
	}
	for _, r := range prog.Stage12Rows {
		hVecs[offStage12][r] = 1
	}
	for _, r := range prog.Stage3Rows {
		hVecs[offStage3][r] = 1
	}
	for _, r := range prog.Stage4Rows {
		hVecs[offStage4][r] = 1
	}
	for t := 0; t < 80; t++ {
		r := prog.ShaK512Rows[t]
		l0, l1, l2 := splitWord22_22_20(sha512K[t])
		hVecs[offShaK+0][r] = l0
		hVecs[offShaK+1][r] = l1
		hVecs[offShaK+2][r] = l2
	}
	rcBitSpecs := [7]struct {
		q   int
		bit uint
	}{
		{0, 0}, {0, 1}, {0, 3}, {0, 7}, {0, 15},
		{1, 31},
		{2, 63},
	}
	for bIdx, spec := range rcBitSpecs {
		for ir := 0; ir < 24; ir++ {
			r := prog.KeccakIotaRows[ir][spec.q]
			hVecs[offIota+bIdx][r] = Elem((keccakRoundConstants[ir] >> spec.bit) & 1)
		}
	}
	for w := 0; w < pokosEdWindows; w++ {
		for m := 0; m < 32; m++ {
			hVecs[offWin2+w][prog.EdOp2ByteRows[m][w]] = 1
			hVecs[offWin3+w][prog.EdOp3ByteRows[m][w]] = 1
			hVecs[offWin4+w][prog.EdOp4ByteRows[m][w]] = 1
		}
	}
	for t := 0; t < numTmpls; t++ {
		for _, r := range prog.Templates[t].Rows {
			hVecs[offTmpls+t][r] = 1
		}
	}

	ldePolys := make([][]Elem, totalPolys)
	numWorkers := runtime.NumCPU()
	if numWorkers < 1 {
		numWorkers = 1
	}
	polyCh := make(chan int, totalPolys)
	for i := 0; i < totalPolys; i++ {
		ldePolys[i] = make([]Elem, quotSize)
		polyCh <- i
	}
	close(polyCh)

	var ldeWG sync.WaitGroup
	ldeWG.Add(numWorkers)
	for wid := 0; wid < numWorkers; wid++ {
		go func() {
			defer ldeWG.Done()
			for idx := range polyCh {
				INTTBase(hVecs[idx])
				CosetLDEBase(hVecs[idx], KoalaBearCosetShift, logL, ldePolys[idx])
				hVecs[idx] = nil
			}
		}()
	}
	ldeWG.Wait()

	// Probe exact constraint count once at u = 0 and precompute reverse powers alpha^{K-1-i}.
	var probeCurr, probeNext [pokosNumCols]ExtElem
	var probeSels = make([]ExtElem, numTmpls)
	var probePre pokosEvalPrecomp
	_, probeBuf := evalPoKoSConstraintsCore(prog, probeCurr[:], probeNext[:], probeSels, &probePre, alpha, pi, make([]Elem, 0, 40000))
	numConstraints := len(probeBuf)
	alphaRevPows := make([]ExtElem, numConstraints)
	if numConstraints > 0 {
		cur := ExtOne()
		for i := numConstraints - 1; i >= 0; i-- {
			alphaRevPows[i] = cur
			cur = cur.Mul(alpha)
		}
	}

	// Evaluate C(x_u) across u = 0 .. quotSize-1 in parallel using pure base-field constraint recording + 4x-batched dot product!
	const p64 = uint64(KoalaBearPrime)
	chunk := (quotSize + numWorkers - 1) / numWorkers
	var evalWG sync.WaitGroup
	for wid := 0; wid < numWorkers; wid++ {
		lo := wid * chunk
		if lo >= quotSize {
			break
		}
		hi := lo + chunk
		if hi > quotSize {
			hi = quotSize
		}
		evalWG.Add(1)
		go func(start, end int) {
			defer evalWG.Done()
			curr := make([]ExtElem, pokosNumCols)
			next := make([]ExtElem, pokosNumCols)
			tmplSels := make([]ExtElem, numTmpls)
			baseBuf := make([]Elem, 0, numConstraints)
			var pre pokosEvalPrecomp

			for u := start; u < end; u++ {
				uNext := u + stepNext
				if uNext >= quotSize {
					uNext -= quotSize
				}
				idxC := u * stride
				idxN := uNext * stride
				for c := 0; c < pokosNumCols; c++ {
					curr[c] = ExtElem{traceLDENat[c][idxC]}
					next[c] = ExtElem{traceLDENat[c][idxN]}
				}
				pre.SelStage12 = ExtElem{ldePolys[offStage12][u]}
				pre.SelStage3 = ExtElem{ldePolys[offStage3][u]}
				pre.SelStage4 = ExtElem{ldePolys[offStage4][u]}
				for q := 0; q < 3; q++ {
					pre.ShaK512Limbs[q] = ExtElem{ldePolys[offShaK+q][u]}
				}
				for b := 0; b < 7; b++ {
					pre.KeccakIotaBits[b] = ExtElem{ldePolys[offIota+b][u]}
				}
				for w := 0; w < pokosEdWindows; w++ {
					pre.WinOp2[w] = ExtElem{ldePolys[offWin2+w][u]}
					pre.WinOp3[w] = ExtElem{ldePolys[offWin3+w][u]}
					pre.WinOp4[w] = ExtElem{ldePolys[offWin4+w][u]}
				}
				for t := 0; t < numTmpls; t++ {
					tmplSels[t] = ExtElem{ldePolys[offTmpls+t][u]}
				}
				_, vals := evalPoKoSConstraintsCore(prog, curr, next, tmplSels, &pre, alpha, pi, baseBuf[:0])
				var limbs [8]uint64
				unreduced := 0
				for i, cv := range vals {
					if cv == 0 {
						continue
					}
					c64 := uint64(cv)
					ap := &alphaRevPows[i]
					limbs[0] += c64 * uint64(ap[0])
					limbs[1] += c64 * uint64(ap[1])
					limbs[2] += c64 * uint64(ap[2])
					limbs[3] += c64 * uint64(ap[3])
					limbs[4] += c64 * uint64(ap[4])
					limbs[5] += c64 * uint64(ap[5])
					limbs[6] += c64 * uint64(ap[6])
					limbs[7] += c64 * uint64(ap[7])
					unreduced++
					if unreduced == 4 {
						for d := 0; d < 8; d++ {
							limbs[d] %= p64
						}
						unreduced = 0
					}
				}
				out[u] = ExtElem{
					Elem(limbs[0] % p64), Elem(limbs[1] % p64), Elem(limbs[2] % p64), Elem(limbs[3] % p64),
					Elem(limbs[4] % p64), Elem(limbs[5] % p64), Elem(limbs[6] % p64), Elem(limbs[7] % p64),
				}
			}
		}(lo, hi)
	}
	evalWG.Wait()
	return true
}
