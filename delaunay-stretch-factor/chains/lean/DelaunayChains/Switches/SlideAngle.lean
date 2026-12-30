import DelaunayChains.Switches.SlideSlope

namespace DelaunayChains.Switches

open ODEModel Real Set

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S) {u v g x y : ℝ}

@[mk_iff slopeCondition_iff]
structure SlopeCondition (u g : ℝ) : Prop where
  mem : g ∈ Icc B.b_zero (31 / 100)
  left : B.b_zero < g → leftSlope S g ≤ u
  right : g < 31 / 100 → u ≤ rightSlope S g

private theorem branch_min_slopes {a b m A : ℝ} {F : ℝ → ℝ}
    (hA : 0 < A) (hg : g ∈ Icc a b) (hm : IsMinOn F (Icc a b) g)
    (hd : HasDerivWithinAt F (A * (m - u)) (Icc a b) g) :
    (a < g → m ≤ u) ∧ (g < b → u ≤ m) := by
  have h (z : ℝ) (hz : z ∈ Icc a b) : 0 ≤ (z - g) * (A * (m - u)) := by
    have ht := sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc a b).segment_subset hg hz)
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      using! hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd ht
  have hab := hg.1.trans hg.2
  constructor
  · intro ha
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
      (nonpos_of_mul_nonneg_right (h a (left_mem_Icc.mpr hab)) (sub_neg.mpr ha)) hA)
  · intro hb
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_right (h b (right_mem_Icc.mpr hab)) (sub_pos.mpr hb)) hA)

theorem slopeCondition_of_min (hg : g ∈ Icc B.b_zero (31 / 100))
    (hm : IsMinOn (dualObjective S u) (Icc B.b_zero (31 / 100)) g) :
    SlopeCondition B u g := by
  have ha := A_pos S (dual_domain B hg)
  have hl (h : g ≤ hinge) := branch_min_slopes ha ⟨hg.1, h⟩
    (hm.of_subset (Icc_subset_Icc_right hinge_lt_right.le)) (objective_deriv_left B u ⟨hg.1, h⟩)
  have hr (h : hinge ≤ g) := branch_min_slopes ha ⟨h, hg.2⟩
    (hm.of_subset (Icc_subset_Icc_left (b_lt_hinge B).le)) (objective_deriv_right u ⟨h, hg.2⟩)
  refine ⟨hg, fun hb => ?_, fun ht => ?_⟩
  · unfold leftSlope
    split
    next h => exact (hl h).1 hb
    next h => exact (hr (le_of_not_ge h)).1 (lt_of_not_ge h)
  · unfold rightSlope
    split
    next h => exact (hl h.le).2 h
    next h => exact (hr (le_of_not_gt h)).2 ht

theorem SlopeCondition.angle_le {B : BoxBounds S} (hx : SlopeCondition B u x)
    (hy : SlopeCondition B v y) (huv : u ≤ v) : x ≤ y := by
  by_contra! h
  have hgap := slope_separation S (dual_domain B hy.mem) (dual_domain B hx.mem) h
  exact hgap.not_ge ((hx.left (hy.mem.1.trans_lt h)).trans
    (huv.trans (hy.right (h.trans_le hx.mem.2))))

def dualAngle (u : ℝ) : ℝ := (dual_min B u).choose

theorem dualAngle_mem (u : ℝ) : dualAngle B u ∈ Icc B.b_zero (31 / 100) :=
  (dual_min B u).choose_spec.1

theorem R_eq_objective (u : ℝ) : S.R_dual B.b_zero u = dualObjective S u (dualAngle B u) :=
  (dual_min B u).choose_spec.2.1

theorem dualAngle_condition (u : ℝ) : SlopeCondition B u (dualAngle B u) := by
  refine slopeCondition_of_min B (dualAngle_mem B u) (isMinOn_iff.mpr fun x hx => ?_)
  rw [← R_eq_objective]
  exact dual_le B u hx

theorem dualAngle_eq_iff : dualAngle B u = g ↔ SlopeCondition B u g := by
  refine ⟨fun h => h ▸ dualAngle_condition B u, fun h => ?_⟩
  have ha := dualAngle_condition B u
  exact le_antisymm (ha.angle_le h le_rfl) (h.angle_le ha le_rfl)

theorem dualAngle_unique (hg : g ∈ Icc B.b_zero (31 / 100))
    (he : S.R_dual B.b_zero u = dualObjective S u g) : dualAngle B u = g := by
  refine (dualAngle_eq_iff B).mpr (slopeCondition_of_min B hg
    (isMinOn_iff.mpr fun x hx => ?_))
  rw [← he]
  exact dual_le B u hx

theorem dualAngle_monotone : Monotone (dualAngle B) :=
  fun _ _ huv => (dualAngle_condition B _).angle_le (dualAngle_condition B _) huv

theorem dualAngle_leftSlope (hg : g ∈ Icc B.b_zero (31 / 100)) :
    dualAngle B (leftSlope S g) = g :=
  (dualAngle_eq_iff B).mpr ⟨hg, fun _ => le_rfl, fun _ => leftSlope_le_rightSlope S g⟩

theorem dualAngle_continuous : Continuous (dualAngle B) := by
  let G : ℝ → Icc B.b_zero (31 / 100) := fun u => ⟨dualAngle B u, dualAngle_mem B u⟩
  have hm : Monotone G := fun _ _ h => dualAngle_monotone B h
  have hs : Function.Surjective G :=
    fun g => ⟨leftSlope S g, Subtype.ext (dualAngle_leftSlope B g.property)⟩
  exact (hm.continuous_of_surjective hs).subtypeVal

theorem firstSlope_mem : profileSlope S (1 / 50) B.b_zero ∈ Ioo (0 : ℝ) 1 :=
  S.hslope_at_b B.b_zero B.hb_mem

theorem one_lt_lastSlope (S : ShootingBounds) : 1 < profileSlope S 0 (31 / 100) := by
  simpa only [profileSlope, sub_zero] using S.hslope_at_right

theorem dualAngle_eq_b_iff : dualAngle B u = B.b_zero ↔ u ≤ profileSlope S (1 / 50) B.b_zero := by
  have h := (b_lt_hinge B).trans hinge_lt_right
  simp [dualAngle_eq_iff, slopeCondition_iff, h.le, h, rightSlope, b_lt_hinge B]

theorem dualAngle_eq_hinge_iff : dualAngle B u = hinge ↔
    u ∈ Icc (profileSlope S (1 / 50) hinge) (profileSlope S 0 hinge) := by
  have hb := b_lt_hinge B
  have ht := hinge_lt_right
  simp [dualAngle_eq_iff, slopeCondition_iff, hb, hb.le, ht, ht.le, leftSlope, rightSlope]

theorem dualAngle_eq_right_iff : dualAngle B u = 31 / 100 ↔ profileSlope S 0 (31 / 100) ≤ u := by
  have h := (b_lt_hinge B).trans hinge_lt_right
  simp [dualAngle_eq_iff, slopeCondition_iff, h.le, h, leftSlope, hinge_lt_right.not_ge]

theorem dualAngle_eq_interior_iff (hg : g ∈ Ioo B.b_zero (31 / 100)) (hne : g ≠ hinge) :
    dualAngle B u = g ↔ leftSlope S g = u := by
  have he : g < hinge ↔ g ≤ hinge := ⟨LT.lt.le, fun h => h.lt_of_ne hne⟩
  rw [dualAngle_eq_iff]
  simp [slopeCondition_iff, hg.1, hg.2, hg.1.le, hg.2.le, rightSlope, leftSlope, he,
    le_antisymm_iff]

theorem dualAngle_mul_A_le_P0 (hu : u ≤ profileSlope S 0 (31 / 100)) :
    u * A_coef S.C (dualAngle B u) ≤ P0_fun S.C (dualAngle B u) (S.T (dualAngle B u)) := by
  have h := dualAngle_condition B u
  have hg := dual_domain B h.mem
  have hle : u ≤ profileSlope S 0 (dualAngle B u) := by
    rcases h.mem.2.eq_or_lt with he | ht
    · rwa [he]
    refine (h.right ht).trans ?_
    unfold rightSlope
    split
    · exact (profileSlope_gap S hg).le
    · exact le_rfl
  rwa [profileSlope, sub_zero, le_div_iff₀ (A_pos S hg)] at hle

end

end DelaunayChains.Switches
