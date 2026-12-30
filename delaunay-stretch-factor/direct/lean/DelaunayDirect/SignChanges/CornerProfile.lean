import DelaunayDirect.SignChanges.CornerOpt

namespace DelaunayDirect.SignChanges.Corner.Band

open ExitInterval ProfileGrid ProfileRoot ProfileSlope ProfileRanges

theorem raw_box (l h : ℤ) : raw l h = (Band.mk l h).box := rfl

theorem box_inj (a b : Band) : a.box = b.box ↔ a = b := by
  cases a
  cases b
  simp only [box, raw, ExitInterval.mk.injEq, ProfileSearch.grid_strictMono.injective.eq_iff,
    Band.mk.injEq]

theorem box_half (a : Band) : (a.divide 2).box = a.box.half := (half_raw _ _).symm

def cost : Band := ⟨28033123865177, 28033123865213⟩
def phase (i j : ℕ) : Band := ⟨14631618052676 + step * i, 14631618052679 + step * j⟩

theorem box_cost : cost.box = cBox := cBox_raw.symm

theorem phase_trig {i j : ℕ} (h : i ≤ j) : pair (phase i j).trig = trigOn i j := by
  rw [pair_trig, trigOn, hull_raw h, ExitInterval.trig, box, mid_raw, units_grid]
  rfl

def rates (A B W : Band) : Option (Band × Band) :=
  if B.l ≤ 2 ^ 44 ∨ W.l ≤ 0 then none else
  match optimize A B W with
  | none => none
  | some x =>
    let m := pt x.mid
    let z := one.sub x.square
    let q := one.sub m.square
    let d := (x.mul z).square
    if (m.add m).divisor ∧ q.divisor ∧ (d.add d).divisor ∧ (x.add x).divisor ∧ z.divisor then
      let v := (one.add x.square).divPos (x.add x)
      let first := ((one.add m.square).mul W).divPos (m.add m)
      let last := (m.square.mul (B.sub m)).divPos q
      let corr := ((x.sub m).mul (numerator A B W x)).divPos (d.add d)
      let p := ((first.sub ((A.mul m).divide 2)).add last).sub corr
      let r := ((v.mul p).add ((B.mul x).divide 2)).add (((A.sub one).mul x.square).divPos z)
      some (p, r)
    else none

theorem rates_eq {A B W D Q : Band} (h : rates A B W = some (D, Q)) :
    let X := ProfileSearch.opt A.box B.box W.box
    centered A.box B.box W.box X = D.box ∧ curvatureBox A.box B.box X D.box = Q.box := by
  unfold rates at h
  split at h
  · cases h
  split at h
  · cases h
  next x hx =>
    dsimp only at h
    split at h
    next hd =>
      obtain ⟨hm, hq, hd, hx', hz⟩ := hd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [(optimize_eq hx).2, box_divPos _ hm, box_divPos _ hq, box_divPos _ hd,
        box_divPos _ hx', box_divPos _ hz, box_add, box_sub, box_half, box_mul,
        box_square, box_mid, box_numerator, box_one]
      exact ⟨rfl, rfl⟩
    next => cases h

def sample (i j : ℕ) (W : Band) :=
  let sc := (phase i j).trig
  rates (one.add (cost.mul sc.2)) (cost.mul sc.1) W

theorem sample_eq {i j : ℕ} (hij : i ≤ j) {W D Q : Band}
    (h : sample i j W = some (D, Q)) (R : ExitInterval) :
    let g := profile R (trigOn i j) W.box
    g.p = D.box ∧ g.q = Q.box := by
  unfold sample at h
  have e := rates_eq h
  rw [← phase_trig hij]
  simp only [box_add, box_one, box_mul, box_cost] at e
  obtain ⟨hp, hq⟩ := e
  rw [← hp] at hq
  exact ⟨hp, hq⟩

theorem initial_raw :
    knotValue 0 = (Band.mk 1291263406639 1291263406890).box := by
  rw [knotValue, initialValue, ← trigOn_zero, ← phase_trig le_rfl, ← box_cost]
  simp only [pair, ← box_mul, ← box_one, ← box_sub, box_inj]
  decide +kernel

def spread : Band := ⟨-472446403, 472446403⟩

theorem stepValue_box (W : Band) : stepValue W.box = (W.add spread).box := by
  rw [stepValue, rat_raw _ (by decide), rat_raw _ (by decide)]
  simp only [raw_box, ← box_pt, ← box_join, ← box_mul, ← box_add, box_inj]
  exact congrArg (Band.add W) (by decide +kernel)

def cellValue (W P D Q : Band) :=
  let t : Band := ⟨0, step⟩
  let p := D.cut (P.add (t.mul Q))
  (W.add spread).cut (W.add (t.mul p))

def advance (W P Q : Band) :=
  let t := pt step
  W.add (t.mul (P.add ((t.mul Q).divide 2)))

theorem cell_eq {i : ℕ} {W P R D Q : Band} (hw : knotValue i = W.box)
    (ha : sample i i W = some (P, R)) (hg : sample i (i + 1) (W.add spread) = some (D, Q)) :
    (anchorAt i).p = P.box ∧ (cellAt i).v = (cellValue W P D Q).box ∧
    (cellAt i).q = Q.box ∧ knotValue (i + 1) = (advance W P Q).box := by
  have hp : (anchor i W.box).p = P.box := (sample_eq le_rfl ha (ProfileGrid.coord i)).1
  have hv : (wholeStep i W.box).v = (W.add spread).box := stepValue_box W
  have he := sample_eq (Nat.le_succ i) hg (segment i)
  rw [← stepValue_box] at he
  change (wholeStep i W.box).p = D.box ∧ (wholeStep i W.box).q = Q.box at he
  simp only [anchorAt, cellAt, knotValue, nextValue, cell, cellSlope, hw, hp, he.1, he.2, hv,
    cellValue, advance, box_cut, box_add, box_mul, box_half, box_pt, taylorBox, meanValueBox,
    true_and, and_true]
  rfl

end DelaunayDirect.SignChanges.Corner.Band
