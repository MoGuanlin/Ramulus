import DelaunayDirect.SignChanges.CornerProfile

namespace DelaunayDirect.SignChanges.Corner

open ExitInterval ProfileGrid Band

noncomputable section

theorem exit_trig_raw (J₀ : ExitInterval) :
    let x := exitRanges cA (fFor cA) J₀
    x.s = raw 13002123166183 13003308192315 ∧
    x.c = raw (-11850308198041) (-11849007838321) ∧
    x.v = raw 13000938055582 13002123226474 ∧
    x.w = raw 11850308109912 11851608336790 := by
  change physicalS cA = _ ∧ cA.cs = _ ∧ (fFor cA).sn = _ ∧ (fFor cA).cs = _
  rw [fFor_cA_raw, ← box_angle]
  simp only [raw_box, ← box_sine, ← box_sn, ← box_cs, box_inj]
  decide +kernel

theorem k_and_l_raw (J₀ : ExitInterval) :
    let x := exitRanges cA (fFor cA) J₀
    x.k = raw 17514240320137 17518532515654 ∧ x.l = raw 0 848811297 := by
  obtain ⟨hs, hc, hv, hw⟩ := exit_trig_raw J₀
  have hj := (j_and_jp_raw J₀).1
  let x := exitRanges cA (fFor cA) J₀
  have hk : x.k = ((x.s.roundedMul x.w).roundedMul x.j).sub (x.c.roundedMul x.v) := rfl
  have hl : x.l = (x.s.roundedMul x.v).roundedMul ((point 1).sub x.j) := rfl
  dsimp only
  rw [hk, hl, hs, hc, hv, hw, hj]
  simp only [raw_box, ← box_one, ← box_sub, ← box_mul, box_inj]
  decide +kernel

theorem kp_and_lp_raw (J₀ : ExitInterval) :
    let x := exitRanges cA (fFor cA) J₀
    State.kp x = raw 7734218826180 7739200057938 ∧
    State.lp x = raw (-8488633698918) (-8485188338753) := by
  obtain ⟨hs, hc, hv, hw⟩ := exit_trig_raw J₀
  obtain ⟨hj, hjp⟩ := j_and_jp_raw J₀
  simp only [State.kp, State.lp, hs, hc, hv, hw, hj, hjp, raw_box, ← box_one, ← box_add,
    ← box_sub, ← box_mul, ← box_square, box_inj]
  decide +kernel

theorem cy_meets_T : ¬ tBox.hi < cy.lo := by
  rw [cy_raw, tBox_raw]
  norm_num [raw, grid]

theorem gInput_cy : gInput cy = cy := by
  rw [gInput, ite_eq_right cy_meets_T, cy_raw, tBox_raw]
  norm_num [hull, raw, grid]

theorem clipMiddle_cy : clipMiddle cy = cy := by
  rw [clipMiddle, cy_raw, tBox_raw, fBox_raw]
  norm_num [inter, hull, raw, grid]

theorem Bmid_cy : Bmid cy = queryJet cy := by
  simp only [Bmid, clipMiddle_cy, ite_eq_left separation.2.le]

theorem gDisplacement_cy : gDisplacement cy = raw 0 3518437213 := by
  rw [gDisplacement, cy_raw, tBox_raw]
  norm_num [point, hull, ExitInterval.sub, raw, grid]

theorem cy_trig_raw :
    cBox.roundedMul cy.trig.s = raw 20718864909484 20722641745883 ∧
    cBox.roundedMul cy.trig.c = raw 18879305114467 18883449826048 := by
  change cBox.roundedMul cy.sn = _ ∧ cBox.roundedMul cy.cs = _
  simp only [cy_raw, cBox_raw, raw_box, ← box_sn, ← box_cs, ← box_mul, box_inj]
  decide +kernel

theorem cy_indices :
    firstIndex cy = 0 ∧ lastIndex cy = 1 ∧
    firstIndex (point cy.lo) = 0 ∧ lastIndex (point cy.lo) = 0 ∧
    firstIndex (point cy.hi) = 1 ∧ lastIndex (point cy.hi) = 1 := by
  simp only [cy_raw, firstIndex, lastIndex, tBox_raw, stepIndex, ExitInterval.sub,
    point, raw, ← grid_sub, units_grid]
  decide

theorem queryBlocks_cy : queryBlocks cy = (cellAt 0).combine (cellAt 1) := by
  rw [queryBlocks, cy_indices.1, cy_indices.2.1]
  exact ProfileRanges.Prof.combine_self ((cellAt 0).combine (cellAt 1))

theorem endpoints_cy :
    endpoint cy.lo = evalAt 0 (knotValue 0) (raw 0 0) ∧
    endpoint cy.hi = evalAt 1 (knotValue 1) (raw 1370953562 1370953565) := by
  obtain ⟨_, _, hl, hl', hu, hu'⟩ := cy_indices
  have dl : stepDelta 0 (point cy.lo) = raw 0 0 := by
    rw [stepDelta, coord_raw, cy_raw]
    norm_num [step, point, ExitInterval.sub, raw, grid]
  have du : stepDelta 1 (point cy.hi) = raw 1370953562 1370953565 := by
    rw [stepDelta, coord_raw, cy_raw]
    norm_num [step, point, ExitInterval.sub, raw, grid]
  simp only [endpoint, hl, hl', hu, hu', ProfileRanges.Prof.combine_self, ev, dl, du, and_self]

theorem queryJet_cy :
    let a := anchorAt 0
    let b := anchorAt 1
    let L := cellAt 0
    let U := cellAt 1
    let p := a.p.hull (meanValueBox b.p (raw 1370953562 1370953565) U.q)
    queryJet cy = ⟨(L.v.hull U.v).inter (meanValueBox a.v (raw 0 3518437213) p),
      p, L.q.hull U.q⟩ := by
  have hw : cy.widthUnits = 3518437213 := by
    simp only [cy_raw, widthUnits, raw, units_grid]; rfl
  have hz (I X : ExitInterval) : meanValueBox I (raw 0 0) X = I := by
    simp [meanValueBox, roundedMul, ExitInterval.mul, hull, point, outward, down,
      raw, grid, ExitInterval.add]
  simp only [queryJet, query, queryBlocks_cy, endpoints_cy.1, endpoints_cy.2, hw,
    ProfileRanges.Prof.combine, evalAt, taylorBox, hz, anchorAt, cellAt]

theorem queryJet_cy_raw :
    queryJet cy = ⟨raw 1290510568278 1291263406890, raw (-3764191800147) (-3761785005747),
      raw 12018458128166 12042205618472⟩ := by
  obtain ⟨hp, hv, hq, hw⟩ := cell_eq initial_raw
    (P := ⟨-3764191800147, -3764191799642⟩) (R := ⟨12037635340818, 12037635342904⟩)
    (D := ⟨-3764732509847, -3761657876866⟩) (Q := ⟨12026284724701, 12042205618472⟩)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨hp', hv', hq', _⟩ := cell_eq hw
    (P := ⟨-3762722840798, -3762722840155⟩) (R := ⟨12029797519556, 12029797521949⟩)
    (D := ⟨-3763263606223, -3760189966405⟩) (Q := ⟨12018458128166, 12034366298979⟩)
    (by decide +kernel) (by decide +kernel)
  have ha : (anchorAt 0).v = (Band.mk 1291263406639 1291263406890).box := initial_raw
  simp only [queryJet_cy, ha, hp, hv, hq, hp', hv', hq', meanValueBox, Jet.mk.injEq,
    raw_box, ← box_join, ← box_add, ← box_mul, ← box_cut, box_inj]
  decide +kernel

theorem gJet_cy_raw :
    gJet cy = ⟨raw (-753213354) 4144336839, raw 16954673109337 16960856740136,
      raw 30897763242633 30925655444520⟩ := by
  simp only [gJet, Bmid_cy, queryJet_cy_raw, cy_trig_raw.1, cy_trig_raw.2, Jet.mk.injEq,
    raw_box, ← box_one, ← box_add, ← box_sub, box_inj]
  decide +kernel

theorem gj_cy_raw :
    gj cy .middle = ⟨raw 0 3392171352, raw 16954673109337 16960856740136,
      raw 30897763242633 30925655444520⟩ := by
  simp only [gj, Gmid, gInput_cy, gJet_cy_raw, ite_eq_right cy_meets_T,
    gDisplacement_cy, Jet.mk.injEq, raw_box, ← box_mul, ← box_cut, box_inj]
  decide +kernel

theorem H₀_raw (J₀ : ExitInterval) :
    let x := exitRanges cA (fFor cA) J₀
    let z := gj cy .middle
    State.H₀ x z = raw (-1636700156) 6755938572 ∧
    State.Dy x z = raw 33756119744404 33779692818760 ∧
    State.DA x z = raw 16355397128190 16370990213042 := by
  obtain ⟨hk, hl⟩ := k_and_l_raw J₀
  obtain ⟨hkp, hlp⟩ := kp_and_lp_raw J₀
  simp only [State.H₀, State.Dy, State.DA, hk, hl, hkp, hlp, gj_cy_raw,
    twice, raw_box, ← box_mul, ← box_sub, ← box_add, box_inj]
  decide +kernel

theorem h_checked :
    HCheck (exitRanges cA (fFor cA) (fFor tBox)) (gj cy .middle) := by
  obtain ⟨_, hy, ha⟩ := H₀_raw (fFor tBox)
  rw [HCheck, CornerHTest, hy, ha]
  simp only [raw, units_grid]
  decide

end

end DelaunayDirect.SignChanges.Corner
