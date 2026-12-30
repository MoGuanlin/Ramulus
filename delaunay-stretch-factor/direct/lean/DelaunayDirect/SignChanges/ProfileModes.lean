import DelaunayDirect.SignChanges.ProfileGmid

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x v p : ℝ}

local notation "C" => M.C_circ
local notation "T" => r0_of M.a0
local notation "R" => P.R_zero
local notation "F" => (π - T)
local notation "V" => P.V_ext

theorem profileB_upper : EqOn (profileB P) (fun _ => 0) (Icc F π) := by
  intro x hx
  have hr := (root_bounds P).1.trans_le hx.1
  rw [profileB, ite_eq_right ((start_lt_root P).trans hr).not_gt, ite_eq_right hr.not_ge,
    ite_eq_right hx.1.not_gt]

theorem profileG_upper : EqOn (profileG P) (fun y => 1 - C * cos y) (Icc F π) := by
  intro x hx
  rw [profileG, G_of, profileB_upper P hx, add_zero]

theorem dProfileG_upper (hx : x ∈ Icc F π) :
    HasDerivWithinAt (profileG P) (C * sin x) (Icc F π) x := by
  have hd := ((Real.hasDerivAt_cos x).const_mul C).const_sub 1
  rw [mul_neg, neg_neg] at hd
  exact hd.hasDerivWithinAt.congr_of_mem (profileG_upper P) hx

variable (M) in
theorem F_lt_pi : F < π :=
  sub_lt_self _ (lt_trans (by norm_num) M.hr0_bounds.1)

theorem dProfileG_right_F :
    HasDerivWithinAt (profileG P) (C * sin F) (Ici F) F :=
  (dProfileG_upper P (left_mem_Icc.mpr (F_lt_pi M).le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE (F_lt_pi M))

theorem dUpperGSlope (hx : x ∈ Icc F π) :
    HasDerivWithinAt (derivWithin (profileG P) (Icc F π)) (C * cos x) (Icc F π) x := by
  refine ((Real.hasDerivAt_sin x).const_mul C).hasDerivWithinAt.congr_of_mem ?_ hx
  exact fun y hy => (dProfileG_upper P hy).derivWithin (uniqueDiffOn_Icc (F_lt_pi M) y hy)

theorem modeSlope_G_upper (hx : x ∈ Icc F π) :
    let d := derivWithin (profileG P) (Icc F π)
    ModeSlope C T R F V .upper x (profileG P x) (d x) (some (derivWithin d (Icc F π) x)) := by
  have hu := uniqueDiffOn_Icc (F_lt_pi M) x hx
  dsimp only
  rw [(dUpperGSlope P hx).derivWithin hu, (dProfileG_upper P hx).derivWithin hu,
    profileG_upper P hx]
  exact .upper hx

theorem slope_jump_F :
    derivWithin (profileG P) (Iic F) F < derivWithin (profileG P) (Ici F) F := by
  rw [(dProfileG_left_F P).derivWithin (uniqueDiffWithinAt_Iic F),
    (dProfileG_right_F P).derivWithin (uniqueDiffWithinAt_Ici F)]
  have hd := sub_pos.mpr (root_bounds P).1
  have hv : 0 < V R := lt_trans (by norm_num) P.hVR_bounds.1
  exact sub_lt_self _ (mul_pos (mul_pos (by norm_num) (div_pos hv (pow_pos hd 2))) hd)

theorem not_differentiableAt_F : ¬DifferentiableAt ℝ (profileG P) F := by
  intro h
  exact (slope_jump_F P).ne ((h.derivWithin (uniqueDiffWithinAt_Iic F)).trans
    (h.derivWithin (uniqueDiffWithinAt_Ici F)).symm)

theorem modeSlope_G_clip_iff :
    ModeSlope C T R F V .clip F (profileG P F) p none ↔
      p ∈ Icc (derivWithin (profileG P) (Iic F) F) (derivWithin (profileG P) (Ici F) F) := by
  rw [profileG_F, (dProfileG_left_F P).derivWithin (uniqueDiffWithinAt_Iic F),
    (dProfileG_right_F P).derivWithin (uniqueDiffWithinAt_Ici F)]
  constructor
  · intro h
    cases h with
    | clip hp => exact hp
  · exact ModeSlope.clip

def modeBox : ExitMode → ExitInterval
  | .middle => tBox.hull fBox
  | .upper => fBox.hull piBox
  | .clip => fBox

theorem modeBox_onGrid (m : ExitMode) : (modeBox m).OnGrid := by
  have hf : fBox.OnGrid := ⟨_, _, fBox_raw⟩
  cases m with
  | middle => exact OnGrid.hull ⟨_, _, tBox_raw⟩ hf
  | upper => exact hf.hull ⟨_, _, piBox_raw⟩
  | clip => exact hf

variable (M) in
theorem modeBox_covers (m : ExitMode) :
    m.yRange T F ⊆ (modeBox m).carrier := by
  have hf := mem_fBox M.ha0_root
  cases m with
  | middle => exact Icc_subset_uIcc.trans (hull_covers (mem_tBox M.ha0_root) hf)
  | upper => exact Icc_subset_uIcc.trans (hull_covers hf mem_piBox)
  | clip => exact Icc_subset_Icc hf.1 hf.2

variable {X : ExitInterval}

theorem upper_mid_bound (hb : (fBox.hull piBox).Covers X) (ho : X.lo ≤ X.hi) :
    |X.mid| ≤ 8 := by
  refine (abs_le_mag (hb.subset (mid_spec ho).1)).trans ?_
  rw [fBox_raw, piBox_raw]
  norm_num [mag, ExitInterval.hull, raw, grid]

def upperJet (X : ExitInterval) : Jet :=
  let c := cBox.roundedMul X.cs
  ⟨(point 1).sub c, cBox.roundedMul X.sn, c⟩

def gj (X : ExitInterval) : ExitMode → Jet
  | .middle => Gmid X
  | .upper => upperJet X
  | .clip => ⟨(upperJet fBox).v, (Gmid fBox).p.hull (upperJet fBox).p, point 0⟩

structure Jet.Encloses (j : Jet) (v p : ℝ) (gg : Option ℝ) : Prop where
  value : v ∈ j.v.carrier
  slope : p ∈ j.p.carrier
  curvature : ∀ q, gg = some q → q ∈ j.q.carrier

theorem Jet.encloses_some {j : Jet} {q : ℝ} : j.Encloses v p (some q) ↔ j.Contains v p q := by
  refine ⟨fun h => ⟨h.value, h.slope, h.curvature q rfl⟩, fun h => ⟨h.value, h.slope, ?_⟩⟩
  intro q' he
  exact Option.some.inj he ▸ h.curvature

variable (M) in
theorem mem_upperJet (hg : X.OnGrid) (hm : |X.mid| ≤ 8)
    (hx : x ∈ X.carrier) :
    (upperJet X).Contains (1 - C * cos x) (C * sin x) (C * cos x) := by
  have ht := hg.trig_contains hm hx
  have hc := mem_roundedMul (mem_cBox M) ht.2
  exact ⟨mem_sub (mem_point 1) hc, mem_roundedMul (mem_cBox M) ht.1, hc⟩

theorem mem_gj_clip (hs : Steps) (hq : CurvatureChecks) (X : ExitInterval)
    (hp : p ∈ Icc (derivWithin (profileG P) (Iic F) F) (derivWithin (profileG P) (Ici F) F)) :
    (gj X .clip).Encloses (profileG P F) p none := by
  have hf := mem_fBox M.ha0_root
  have hm := upper_mid_bound (X := fBox) ⟨min_le_left _ _, le_max_left _ _⟩ (hf.1.trans hf.2)
  have hu := mem_upperJet M ⟨_, _, fBox_raw⟩ hm hf
  have hl := mem_Gmid_F P hs hq
  rw [(dProfileG_left_F P).derivWithin (uniqueDiffWithinAt_Iic F),
    (dProfileG_right_F P).derivWithin (uniqueDiffWithinAt_Ici F)] at hp
  rw [profileG_F]
  exact ⟨hu.value, hull_covers hl.slope hu.slope (Icc_subset_uIcc hp), fun _ h => nomatch h⟩

variable {m : ExitMode} {gg : Option ℝ}

theorem modeSlope_none_iff (h : ModeSlope C T R F V m x v p gg) : gg = none ↔ m = .clip := by
  cases h <;> simp

theorem modeSlope_value (h : ModeSlope C T R F V m x v p gg) : v = profileG P x := by
  cases m with
  | middle => exact (middle_value_slope P h).1
  | upper =>
    cases h with
    | upper hd => exact (profileG_upper P hd).symm
  | clip =>
    cases h
    exact (profileG_F P).symm

theorem mem_gj_upper (hg : X.OnGrid) (hb : (modeBox .upper).Covers X) (hx : x ∈ X.carrier)
    (h : ModeSlope C T R F V .upper x v p gg) : (gj X .upper).Encloses v p gg := by
  cases h
  exact Jet.encloses_some.mpr (mem_upperJet M hg (upper_mid_bound hb (hx.1.trans hx.2)) hx)

theorem mem_gj (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (hb : (modeBox m).Covers X) (hx : x ∈ X.carrier) (h : ModeSlope C T R F V m x v p gg) :
    (gj X m).Encloses v p gg := by
  cases m with
  | middle =>
    obtain ⟨q, rfl⟩ : ∃ q, gg = some q := by cases h <;> exact ⟨_, rfl⟩
    exact Jet.encloses_some.mpr (mem_Gmid_mode P hs hq hg hb hx h)
  | upper => exact mem_gj_upper P hg hb hx h
  | clip =>
    cases h with
    | clip hp =>
      rw [← profileG_F P]
      apply mem_gj_clip P hs hq
      rw [← modeSlope_G_clip_iff, profileG_F]
      exact .clip hp

theorem mem_gj_initial (hs : Steps) (hq : CurvatureChecks)
    (h : ModeSlope C T R F V m x v p gg) : (gj (modeBox m) m).Encloses v p gg :=
  mem_gj P hs hq (modeBox_onGrid m) ⟨le_rfl, le_rfl⟩
    (modeBox_covers M m (h.y_mem ⟨(start_lt_root P).le, (root_bounds P).1.le⟩)) h

end

end DelaunayDirect.SignChanges.ProfileGrid
