import DelaunayDirect.SignChanges.ProfileMiddle

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x : ℝ}

local notation "C" => M.C_circ
local notation "T" => r0_of M.a0
local notation "R" => P.R_zero
local notation "F" => (π - T)
local notation "V" => P.V_ext

def profileG := G_of C (profileB P)
def middleGSlope (x : ℝ) := C * sin x + middleSlope P x

theorem profileG_T : profileG P T = 0 := by
  rw [profileG, G_of, profileB_profile P (left_mem_Icc.mpr (start_lt_root P).le), P.hV_ext_reg.1]
  ring

theorem profileG_F : profileG P F = 1 - C * cos F := by
  rw [profileG, G_of, profileB_F, add_zero]

theorem dProfileG (hx : x ∈ Icc T F) :
    HasDerivWithinAt (profileG P) (middleGSlope P x) (Icc T F) x := by
  have h := ((Real.hasDerivAt_cos x).const_mul C).const_sub 1
  exact (h.hasDerivWithinAt.add (dProfileB P hx)).congr_deriv (by rw [mul_neg, neg_neg]; rfl)

theorem dProfileG_right_T :
    HasDerivWithinAt (profileG P) (C * sin T + deriv V T) (Ici T) T := by
  have ht := (start_lt_root P).trans (root_bounds P).1
  have h := dProfileG P (left_mem_Icc.mpr ht.le)
  rw [middleGSlope, middleSlope, ite_eq_left (start_lt_root P).le] at h
  exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht)

theorem dProfileG_left_F :
    HasDerivWithinAt (profileG P) (C * sin F - 2 * quadScale P * (F - R)) (Iic F) F := by
  have ht := (start_lt_root P).trans (root_bounds P).1
  have h := dProfileG P (right_mem_Icc.mpr ht.le)
  rw [middleGSlope, middleSlope_quadratic P (right_mem_Icc.mpr (root_bounds P).1.le)] at h
  simpa only [neg_mul, ← sub_eq_add_neg] using h.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ht)

theorem dMiddleGSlope_profile (hx : x ∈ Icc T R) :
    HasDerivWithinAt (middleGSlope P) (C * cos x + deriv (deriv V) x) (Icc T R) x :=
  ((Real.hasDerivAt_sin x).const_mul C).hasDerivWithinAt.add (dMiddleSlope_profile P hx)

theorem dMiddleGSlope_quadratic (hx : x ∈ Icc R F) :
    HasDerivWithinAt (middleGSlope P) (C * cos x - 2 * quadScale P) (Icc R F) x := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact ((Real.hasDerivAt_sin x).const_mul C).hasDerivWithinAt.add (dMiddleSlope_quadratic P hx)

theorem continuousOn_middleGSlope : ContinuousOn (middleGSlope P) (Icc T F) := by
  rw [← Icc_union_Icc_eq_Icc (start_lt_root P).le (root_bounds P).1.le]
  exact ContinuousOn.union_of_isClosed (fun _ h => (dMiddleGSlope_profile P h).continuousWithinAt)
    (fun _ h => (dMiddleGSlope_quadratic P h).continuousWithinAt) isClosed_Icc isClosed_Icc

theorem modeSlope_G_profile (hx : x ∈ Icc T R) :
    ModeSlope C T R F V .middle x (profileG P x) (middleGSlope P x)
      (some (derivWithin (middleGSlope P) (Icc T R) x)) := by
  rw [(dMiddleGSlope_profile P hx).derivWithin (uniqueDiffOn_Icc (start_lt_root P) x hx),
    profileG, G_of, profileB_profile P hx, middleGSlope, middleSlope, ite_eq_left hx.2]
  exact .profile hx

theorem modeSlope_G_quadratic (hx : x ∈ Icc R F) :
    ModeSlope C T R F V .middle x (profileG P x) (middleGSlope P x)
      (some (derivWithin (middleGSlope P) (Icc R F) x)) := by
  rw [(dMiddleGSlope_quadratic P hx).derivWithin (uniqueDiffOn_Icc (root_bounds P).1 x hx),
    profileG, G_of, profileB_quadratic P hx, middleGSlope, middleSlope_quadratic P hx]
  simp only [neg_mul, ← sub_eq_add_neg]
  exact .quadratic hx

theorem exists_middle_curvature (hx : x ∈ Icc T F) :
    ∃ q, ModeSlope C T R F V .middle x (profileG P x) (middleGSlope P x) (some q) := by
  rcases le_total x R with hl | hu
  · exact ⟨_, modeSlope_G_profile P ⟨hx.1, hl⟩⟩
  · exact ⟨_, modeSlope_G_quadratic P ⟨hu, hx.2⟩⟩

def gInput (X : ExitInterval) :=
  if tBox.hi < X.lo then X else X.hull tBox

def gJet (Y : ExitInterval) : Jet :=
  let z := Bmid Y
  let sc := Y.trig
  let c := cBox.roundedMul sc.c
  ⟨((point 1).sub c).add z.v, (cBox.roundedMul sc.s).add z.p, c.add z.q⟩

def gDisplacement (Y : ExitInterval) := (point 0).hull ((point Y.hi).sub tBox)

def Gmid (X : ExitInterval) : Jet :=
  let Y := gInput X
  let z := gJet Y
  { z with v := if tBox.hi < Y.lo then z.v else z.v.inter ((gDisplacement Y).roundedMul z.p) }

variable {X Y : ExitInterval}

theorem gInput_onGrid (hg : X.OnGrid) : (gInput X).OnGrid := by
  unfold gInput
  split
  · exact hg
  · exact hg.hull ⟨_, _, tBox_raw⟩

theorem mem_gInput (hx : x ∈ X.carrier) : x ∈ (gInput X).carrier := by
  unfold gInput
  split
  · exact hx
  · exact ⟨(min_le_left _ _).trans hx.1, hx.2.trans (le_max_left _ _)⟩

theorem gInput_above : tBox.hi < (gInput X).lo ↔ tBox.hi < X.lo := by
  unfold gInput
  split
  · exact Iff.rfl
  next hn => exact ⟨fun h => h.trans_le (min_le_left _ _), fun h => (hn h).elim⟩

theorem gInput_start (h : ¬tBox.hi < (gInput X).lo) : T ∈ (gInput X).carrier := by
  rw [gInput, ite_eq_right (mt gInput_above.mpr h)]
  have ht := mem_tBox M.ha0_root
  exact ⟨(min_le_right _ _).trans ht.1, ht.2.trans (le_max_right _ _)⟩

theorem gInput_mid_bound (hb : (tBox.hull fBox).Covers X) (ho : X.lo ≤ X.hi) :
    |(gInput X).mid| ≤ 8 := by
  have hm : (tBox.hull fBox).mag ≤ 8 := by
    rw [tBox_raw, fBox_raw]
    norm_num [mag, ExitInterval.hull, raw, grid]
  have hs : (tBox.hull fBox).Covers (gInput X) := by
    unfold gInput
    split
    · exact hb
    · exact ⟨le_min hb.1 (min_le_left _ _), max_le hb.2 (le_max_left _ _)⟩
  have hx := mem_gInput (X := X) (left_mem_Icc.mpr ho)
  exact (abs_le_mag (hs.subset (mid_spec (hx.1.trans hx.2)).1)).trans hm

variable {v p q : ℝ}

theorem middle_value_slope {gg : Option ℝ} (h : ModeSlope C T R F V .middle x v p gg) :
    v = profileG P x ∧ p = middleGSlope P x := by
  cases h with
  | profile hx =>
    simp [profileG, G_of, profileB_profile P hx, middleGSlope, middleSlope, hx.2]
  | quadratic hx =>
    rw [profileG, G_of, profileB_quadratic P hx, middleGSlope, middleSlope_quadratic P hx]
    simp only [neg_mul, ← sub_eq_add_neg]
    exact ⟨rfl, rfl⟩

theorem mem_gJet_of_Bmid (ht : Y.trig.Contains x) (hb : (Bmid Y).Contains v p q) :
    (gJet Y).Contains (1 - C * cos x + v) (C * sin x + p) (C * cos x + q) := by
  have hc := mem_roundedMul (mem_cBox M) ht.2
  exact ⟨mem_add (mem_sub (mem_point 1) hc) hb.value,
    mem_add (mem_roundedMul (mem_cBox M) ht.1) hb.slope, mem_add hc hb.curvature⟩

theorem mem_gJet (hs : Steps) (hq : CurvatureChecks) (hg : Y.OnGrid) (hm : |Y.mid| ≤ 8)
    (hx : x ∈ Y.carrier) (h : ModeSlope C T R F V .middle x v p (some q)) :
    (gJet Y).Contains v p q := by
  have ht := hg.trig_contains hm hx
  cases h with
  | profile hd =>
    exact mem_gJet_of_Bmid (M := M) ht (mem_Bmid_profile P hs hq hg hx hd)
  | quadratic hd =>
    simpa only [quadScale, neg_mul, ← sub_eq_add_neg] using
      mem_gJet_of_Bmid (M := M) ht (mem_Bmid_quadratic P hs hq hx hd)

theorem mem_gDisplacement (hx : x ∈ Y.carrier) (ht : T ≤ x) :
    x - T ∈ (gDisplacement Y).carrier :=
  hull_covers (mem_point 0) (mem_sub (mem_point Y.hi) (mem_tBox M.ha0_root))
    (mem_uIcc_of_le (sub_nonneg.mpr ht) (sub_le_sub_right hx.2 T))

theorem mem_gIncrement (hs : Steps) (hq : CurvatureChecks) (hg : Y.OnGrid) (hm : |Y.mid| ≤ 8)
    (ht : T ∈ Y.carrier) (hx : x ∈ Y.carrier) (hd : x ∈ Icc T F) :
    profileG P x ∈ ((gDisplacement Y).roundedMul (gJet Y).p).carrier := by
  have sub : uIcc T x ⊆ Icc T F := uIcc_subset_Icc (left_mem_Icc.mpr (hd.1.trans hd.2)) hd
  obtain ⟨z, hz, he⟩ := interval_increment (d := middleGSlope P) (fun _ => dProfileG P) sub
  obtain ⟨q, hq'⟩ := exists_middle_curvature P (sub hz)
  have hp := (mem_gJet P hs hq hg hm (uIcc_subset_Icc ht hx hz) hq').slope
  rw [profileG_T, sub_zero, mul_comm] at he
  rw [he]
  exact mem_roundedMul (mem_gDisplacement hx hd.1) hp

theorem mem_Gmid_mode (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (hb : (tBox.hull fBox).Covers X) (hx : x ∈ X.carrier)
    (h : ModeSlope C T R F V .middle x v p (some q)) :
    (Gmid X).Contains v p q := by
  have hy := mem_gInput hx
  have hgrid := gInput_onGrid hg
  have hm := gInput_mid_bound hb (hx.1.trans hx.2)
  have hz := mem_gJet P hs hq hgrid hm hy h
  refine ⟨?_, hz.slope, hz.curvature⟩
  simp only [Gmid]
  split
  · exact hz.value
  next hn =>
    refine mem_inter hz.value ?_
    rw [(middle_value_slope P h).1]
    exact mem_gIncrement P hs hq hgrid hm (gInput_start hn) hy
      (h.y_mem ⟨(start_lt_root P).le, (root_bounds P).1.le⟩)

theorem mem_Gmid (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (hb : (tBox.hull fBox).Covers X) (hx : x ∈ X.carrier) (hd : x ∈ Icc T F) :
    let d := derivWithin (profileG P) (Icc T F)
    profileG P x ∈ (Gmid X).v.carrier ∧ d x ∈ (Gmid X).p.carrier ∧
    (x ≤ R → derivWithin d (Icc T R) x ∈ (Gmid X).q.carrier) ∧
    (R ≤ x → derivWithin d (Icc R F) x ∈ (Gmid X).q.carrier) := by
  have ht := start_lt_root P
  have hf := (root_bounds P).1
  have he : EqOn (derivWithin (profileG P) (Icc T F)) (middleGSlope P) (Icc T F) :=
    fun y hy => (dProfileG P hy).derivWithin (uniqueDiffOn_Icc (ht.trans hf) y hy)
  obtain ⟨q, hq'⟩ := exists_middle_curvature P hd
  have hz := mem_Gmid_mode P hs hq hg hb hx hq'
  dsimp only
  rw [he hd]
  refine ⟨hz.value, hz.slope, fun hl => ?_, fun hu => ?_⟩
  · rw [derivWithin_congr (he.mono (Icc_subset_Icc le_rfl hf.le)) (he hd)]
    exact (mem_Gmid_mode P hs hq hg hb hx (modeSlope_G_profile P ⟨hd.1, hl⟩)).curvature
  · rw [derivWithin_congr (he.mono (Icc_subset_Icc ht.le le_rfl)) (he hd)]
    exact (mem_Gmid_mode P hs hq hg hb hx (modeSlope_G_quadratic P ⟨hu, hd.2⟩)).curvature

theorem mem_Gmid_T (hs : Steps) (hq : CurvatureChecks) :
    (Gmid tBox).Contains 0 (C * sin T + deriv V T) (C * cos T + deriv (deriv V) T) := by
  have ht := left_mem_Icc.mpr (start_lt_root P).le
  have h := mem_Gmid_mode P hs hq ⟨_, _, tBox_raw⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    (mem_tBox M.ha0_root) (modeSlope_G_profile P ht)
  rwa [profileG_T, middleGSlope, middleSlope, ite_eq_left ht.2,
    (dMiddleGSlope_profile P ht).derivWithin (uniqueDiffOn_Icc (start_lt_root P) _ ht)] at h

theorem mem_Gmid_R (hs : Steps) (hq : CurvatureChecks) (hg : X.OnGrid)
    (hb : (tBox.hull fBox).Covers X) (hx : R ∈ X.carrier) :
    (Gmid X).Contains (G_of C V R) (C * sin R) (C * cos R + deriv (deriv V) R) ∧
    (Gmid X).Contains (G_of C V R) (C * sin R) (C * cos R - 2 * quadScale P) := by
  have hl := mem_Gmid_mode P hs hq hg hb hx (.profile (right_mem_Icc.mpr (start_lt_root P).le))
  have hu := mem_Gmid_mode P hs hq hg hb hx (.quadratic (left_mem_Icc.mpr (root_bounds P).1.le))
  rw [P.hR_deriv, add_zero] at hl
  exact ⟨hl, hl.value, hl.slope, hu.curvature⟩

theorem mem_Gmid_F (hs : Steps) (hq : CurvatureChecks) :
    (Gmid fBox).Contains (1 - C * cos F) (C * sin F - 2 * quadScale P * (F - R))
      (C * cos F - 2 * quadScale P) := by
  have hf := right_mem_Icc.mpr (root_bounds P).1.le
  have h := mem_Gmid_mode P hs hq ⟨_, _, fBox_raw⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (mem_fBox M.ha0_root) (modeSlope_G_quadratic P hf)
  rw [profileG_F, middleGSlope, middleSlope_quadratic P hf,
    (dMiddleGSlope_quadratic P hf).derivWithin (uniqueDiffOn_Icc (root_bounds P).1 _ hf)] at h
  simpa only [neg_mul, ← sub_eq_add_neg] using h

end

end DelaunayDirect.SignChanges.ProfileGrid
