import DelaunayDirect.SignChanges.ScalarTests
import DelaunayDirect.SignChanges.ProfileRounding
import DelaunayDirect.SignChanges.ProfileTaylor

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval ProfileRanges

noncomputable section

def CurvatureChecks : Prop := ∀ i < cells,
  let g := wholeStep i (knotValue i)
  CurvatureTest g.q.lo g.q.hi

def ClockOn (i : ℕ) : Prop := (segment i).hi < (rat 105 100).lo

def clockBox (g : Prof) := (point 1).add (g.b.cs.roundedMul g.bp)

def ClockChecks : Prop := ∀ i < cells, ClockOn i →
  let g := wholeStep i (knotValue i)
  ClockTest g.bp.hi (clockBox g).lo

def WidthChecks : Prop := ∀ i < cells, WidthTest (knotValue (i + 1)).widthUnits

theorem clockOn_iff (i : ℕ) : ClockOn i ↔ i < 1788 := by
  rw [ClockOn, segment, hull_raw (Nat.le_succ i), rat_raw _ (by decide)]
  dsimp only [raw]
  rw [ProfileSearch.grid_strictMono.lt_iff_lt]
  norm_num [step]
  omega

theorem clockTest_iff (d v : ℝ) : ClockTest d v ↔ d < 0 ∧ (rat 1 5).hi < v := by
  rw [ClockTest, rat_raw 1 (by decide)]
  norm_num [raw, grid]

theorem knotValue_onGrid (i : ℕ) : (knotValue i).OnGrid := by
  induction i with
  | zero =>
    have h : (point 1).OnGrid := ⟨2 ^ 44, 2 ^ 44, by norm_num [point, raw, grid]⟩
    exact (OnGrid.outward _).sub h
  | succ i ih => exact ih.add (OnGrid.outward _)

theorem widthTest_iff (i : ℕ) :
    WidthTest (knotValue i).widthUnits ↔
      (knotValue i).hi - (knotValue i).lo ≤ grid 17592185 := by
  rw [WidthTest, ← (knotValue_onGrid i).width_eq, ProfileSearch.grid_strictMono.le_iff_le]
  norm_num
  omega

variable {M : MatchingRootBounds} (P : ProfileBounds M) {i : ℕ} {x : ℝ}

local notation "T" => r0_of M.a0
local notation "S" => domExt M.a0
local notation "r" => knot M.a0 i
local notation "s" => knot M.a0 (i + 1)

theorem knot_error (hs : Steps) (hw : WidthChecks) (hi : i < cells)
    (hx : x ∈ (knotValue (i + 1)).carrier) : |x - P.V_ext s| < 1 / 1000000 := by
  have hv := mem_knotValue P hs (Nat.succ_le_of_lt hi)
  have hd := (widthTest_iff _).mp (hw i hi)
  rw [abs_eq_max_neg, neg_sub]
  exact lt_of_le_of_lt (max_le ((sub_le_sub hx.2 hv.1).trans hd)
    ((sub_le_sub hv.2 hx.1).trans hd)) (by norm_num [grid])

theorem curvature_on_step (hs : Steps) (hq : CurvatureChecks) (hi : i < cells)
    (hx : x ∈ Icc r s) : derivWithin (derivWithin P.V_ext S) S x ∈ Ioo 0 1 := by
  have h := (mem_cellAt P hs hi hx).curvature
  exact ⟨(hq i hi).1.trans_le h.1, h.2.trans_lt (hq i hi).2⟩

theorem mem_clockBox {R W : ExitInterval} {sc : SinCos} (hx : x ∈ S)
    (hsc : sc.Contains x) (hw : P.V_ext x ∈ W.carrier) (h : Checks R sc W) (hon : AngleOn R) :
    1 + cos (P.beta_ext x) * derivWithin P.beta_ext S x ∈ (clockBox (profile R sc W)).carrier := by
  have hg := mem_profile P hx hsc hw h
  have hb := hg.beta hon
  have hp : tan (P.beta_ext x / 2) ∈ (paramBox sc W).carrier :=
    ProfileSearch.mem_opt P hx hsc hw h.coeff h.value h.signs
  have hd : 0 < 2 + (paramBox sc W).lo :=
    add_pos two_pos (lt_of_lt_of_le (by norm_num) h.signs.bounds.1)
  have he := ProfileAngle.mem_residual hp hd
  refine mem_add (mem_point 1) (mem_roundedMul ?_ (hg.betaRate hon))
  simp only [profile, hon, ↓reduceIte] at hb ⊢
  exact (OnGrid.angle _).mem_cs
    (ProfileAngle.mid_bound (he.1.trans he.2) (h.residual hon) (hb.1.trans hb.2)) hb

theorem clock_on_step (hs : Steps) (hc : ClockChecks) (hi : i < cells) (hon : ClockOn i)
    (hx : x ∈ Icc r s) :
    derivWithin P.beta_ext S x < 0 ∧ 1 / 5 < 1 + cos (P.beta_ext x) * derivWithin P.beta_ext S x := by
  have ha := angleOn_of_clock M.ha0_root hon
  have hd := (mem_cellAt P hs hi hx).betaRate ha
  have hv := mem_clockBox P (step_subset M.ha0_root hi hx)
    (trigOn_contains M.ha0_root (Nat.le_succ i) hi hx)
    (mem_stepValue P hi hx (mem_knotValue P hs hi.le)) (hs i hi).onStep
    ((angleOn_segment i).mpr ha)
  obtain ⟨hd', hv'⟩ := (clockTest_iff _ _).mp (hc i hi hon)
  have ht : (1 : ℝ) / 5 ≤ (rat 1 5).hi := by simpa using (mem_rat 1 5).2
  exact ⟨hd.2.trans_lt hd', ht.trans_lt (hv'.trans_le hv.1)⟩

theorem curvature_on_grid (hs : Steps) (hq : CurvatureChecks)
    (hx : x ∈ Icc T (knot M.a0 cells)) :
    derivWithin (derivWithin P.V_ext S) S x ∈ Ioo 0 1 := by
  obtain ⟨j, hj, h⟩ := exists_step (by decide : 0 < cells) hx
  exact curvature_on_step P hs hq hj h

theorem clock_end {a : ℝ} (ha : IsCosineRoot a) :
    (rat 104 100).hi < knot a 1788 ∧ knot a 1788 < (rat 105 100).lo ∧
      (rat 105 100).hi < knot a 1789 := by
  have hb := mem_coord ha 1788
  have he := mem_coord ha 1789
  rw [coord_raw] at hb he
  rw [rat_raw 104 (by decide), rat_raw 105 (by decide)]
  exact ⟨lt_of_lt_of_le (by norm_num [raw, grid, step]) hb.1,
    lt_of_le_of_lt hb.2 (by norm_num [raw, grid, step]),
    lt_of_lt_of_le (by norm_num [raw, grid, step]) he.1⟩

theorem clock_on_prefix (hs : Steps) (hc : ClockChecks) (hx : x ∈ Icc T (knot M.a0 1788)) :
    derivWithin P.beta_ext S x < 0 ∧ 1 / 5 < 1 + cos (P.beta_ext x) * derivWithin P.beta_ext S x := by
  obtain ⟨j, hj, h⟩ := exists_step (by decide : 0 < 1788) hx
  exact clock_on_step P hs hc (hj.trans (by decide)) ((clockOn_iff j).mpr hj) h

theorem slope_strictMonoOn (hs : Steps) (hq : CurvatureChecks) :
    StrictMonoOn (derivWithin P.V_ext S) (Icc T (knot M.a0 cells)) := by
  intro u hu v hv huv
  have sub : Icc T (knot M.a0 cells) ⊆ S := Icc_subset_Icc le_rfl (last_lt M.ha0_root).le
  have h := uIcc_subset_Icc hu hv
  obtain ⟨z, hz, he⟩ := interval_increment (d := derivWithin (derivWithin P.V_ext S) S)
    (fun t ht => (diffSlope P t ht).hasDerivWithinAt) (h.trans sub)
  exact sub_pos.mp (he.symm ▸ mul_pos (curvature_on_grid P hs hq (h hz)).1 (sub_pos.mpr huv))

local notation "J" => Icc T (knot M.a0 1788)

theorem clock_monotonicity (hs : Steps) (hc : ClockChecks) :
    StrictAntiOn P.beta_ext J ∧ StrictMonoOn (fun t => t + sin (P.beta_ext t)) J := by
  have sub : J ⊆ S := Icc_subset_Icc le_rfl
    (((knot_strictMono M.a0).monotone (by decide : 1788 ≤ cells)).trans (last_lt M.ha0_root).le)
  have hd (t) (ht : t ∈ S) := (diffBeta P t ht).hasDerivWithinAt
  constructor
  · intro u hu v hv huv
    have h := uIcc_subset_Icc hu hv
    obtain ⟨z, hz, he⟩ := interval_increment (d := derivWithin P.beta_ext S) hd (h.trans sub)
    have hneg := (clock_on_prefix P hs hc (h hz)).1
    exact sub_neg.mp (he.symm ▸ mul_neg_of_neg_of_pos hneg (sub_pos.mpr huv))
  · intro u hu v hv huv
    have h := uIcc_subset_Icc hu hv
    obtain ⟨z, hz, he⟩ := interval_increment (g := fun t => t + sin (P.beta_ext t))
      (d := fun t => 1 + cos (P.beta_ext t) * derivWithin P.beta_ext S t)
      (fun t ht => (hasDerivAt_id' t).hasDerivWithinAt.add (hd t ht).sin) (h.trans sub)
    have hpos := lt_trans (by norm_num : (0 : ℝ) < 1 / 5) (clock_on_prefix P hs hc (h hz)).2
    exact sub_pos.mp (he.symm ▸ mul_pos hpos (sub_pos.mpr huv))

theorem initial_monotonicity (hs : Steps) (hc : ClockChecks) :
    StrictAntiOn P.beta_ext (Icc T (rat 104 100).hi) ∧
      StrictMonoOn (fun t => t + sin (P.beta_ext t)) (Icc T (rat 104 100).hi) := by
  have sub : Icc T (rat 104 100).hi ⊆ J := Icc_subset_Icc le_rfl (clock_end M.ha0_root).1.le
  obtain ⟨hb, hx⟩ := clock_monotonicity P hs hc
  exact ⟨hb.mono sub, hx.mono sub⟩

end

end DelaunayDirect.SignChanges.ProfileGrid
