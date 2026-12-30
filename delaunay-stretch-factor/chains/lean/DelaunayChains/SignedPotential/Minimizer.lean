import DelaunayChains.SignedPotential.ProfileAlgebra
import Mathlib.Topology.Order.MonotoneContinuity

namespace DelaunayChains.SignedPotential

open ODEModel Set
open scoped Classical

noncomputable section

variable (S : ShootingBounds) {x y u v : ℝ}

def heightRange : Set ℝ := Icc 0 (correctedSlope S (31 / 100))

theorem unit_subset_heightRange : Icc (0 : ℝ) 1 ⊆ heightRange S :=
  Icc_subset_Icc_right (correctedSlope_right S).le

def leftSlope (x : ℝ) : ℝ :=
  if x ≤ hinge then profileSlope S (1 / 50) x else profileSlope S 0 x

theorem leftSlope_eq (h : x ≠ hinge) : leftSlope S x = correctedSlope S x := by
  simp only [leftSlope, correctedSlope, le_iff_lt_or_eq, or_iff_left h]

theorem leftSlope_le (x : ℝ) : leftSlope S x ≤ correctedSlope S x := by
  by_cases h : x = hinge
  · subst x
    simpa [leftSlope, correctedSlope] using (profileSlope_gap S hinge_mem).le
  exact (leftSlope_eq S h).le

theorem correctedSlope_lt_leftSlope (hx : x ∈ J_shoot) (hy : y ∈ J_shoot) (hxy : x < y) :
    correctedSlope S x < leftSlope S y := by
  by_cases h : y = hinge
  · subst y
    rw [correctedSlope, ite_eq_left hxy, leftSlope, ite_eq_left le_rfl]
    exact strictMonoOn_profileSlope S (Or.inr rfl) hx hy hxy
  rw [leftSlope_eq S h]
  exact strictMonoOn_correctedSlope S hx hy hxy

def objective (u x : ℝ) : ℝ := V_of S.C S.T k_corr x - u * B_coef S.C x

theorem hasDerivWithinAt_objective_left (u : ℝ) (hx : x ∈ J_left) :
    HasDerivWithinAt (objective S u)
      (A_coef S.C x * (profileSlope S (1 / 50) x - u)) J_left x := by
  apply ((hasDerivWithinAt_V_left S hx).fun_sub
    ((hasDerivAt_B S.C x).hasDerivWithinAt.const_mul u)).congr_deriv
  rw [profileSlope, mul_sub, mul_div_cancel₀ _ (A_pos S (left_subset hx)).ne', mul_comm u]

theorem hasDerivWithinAt_objective_right (u : ℝ) (hx : x ∈ J_right) :
    HasDerivWithinAt (objective S u)
      (A_coef S.C x * (profileSlope S 0 x - u)) J_right x := by
  apply ((hasDerivWithinAt_V_right S hx).fun_sub
    ((hasDerivAt_B S.C x).hasDerivWithinAt.const_mul u)).congr_deriv
  rw [profileSlope, sub_zero, mul_sub, mul_div_cancel₀ _ (A_pos S (right_subset hx)).ne',
    mul_comm u]

private theorem compare_on_branch (u : ℝ) (hx : x ∈ J_shoot) (hy : y ∈ J_shoot)
    (hxy : x < y) (hk : hinge ∉ Ioo x y) :
    (u ≤ correctedSlope S x → objective S u x < objective S u y) ∧
    (leftSlope S y ≤ u → objective S u y < objective S u x) := by
  have hs : Icc x y ⊆ J_shoot := Icc_subset_Icc hx.1 hy.2
  have hc : ContinuousOn (objective S u) (Icc x y) :=
    ((continuousOn_V S).mono hs).sub (continuousOn_const.mul
      (fun z _ => (hasDerivAt_B S.C z).continuousAt.continuousWithinAt))
  have hd : ∀ z ∈ Ioo x y, HasDerivAt (objective S u)
      (A_coef S.C z * (correctedSlope S z - u)) z := by
    intro z hz
    have hl := hx.1.trans_lt hz.1
    have hr := hz.2.trans_le hy.2
    rcases lt_or_gt_of_ne (show z ≠ hinge from fun e => hk (e ▸ hz)) with h | h
    · rw [correctedSlope, ite_eq_left h]
      exact (hasDerivWithinAt_objective_left S u ⟨hl.le, h.le⟩).hasDerivAt (Icc_mem_nhds hl h)
    · rw [correctedSlope, ite_eq_right h.not_gt]
      exact (hasDerivWithinAt_objective_right S u ⟨h.le, hr.le⟩).hasDerivAt (Icc_mem_nhds h hr)
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope _ _ hxy hc hd
  have hj := hs (Ioo_subset_Icc_self hz)
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
  constructor
  · intro hu
    have h := hu.trans_lt (strictMonoOn_correctedSlope S hx hj hz.1)
    exact sub_pos.mp (he ▸ mul_pos (mul_pos (A_pos S hj) (sub_pos.mpr h)) (sub_pos.mpr hxy))
  · intro hu
    have h := (correctedSlope_lt_leftSlope S hj hy hz.2).trans_le hu
    exact sub_neg.mp (he ▸ mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (A_pos S hj) (sub_neg.mpr h)) (sub_pos.mpr hxy))

theorem objective_compare (u : ℝ) (hx : x ∈ J_shoot) (hy : y ∈ J_shoot) (hxy : x < y) :
    (u ≤ correctedSlope S x → objective S u x < objective S u y) ∧
    (leftSlope S y ≤ u → objective S u y < objective S u x) := by
  by_cases h : hinge ∈ Ioo x y
  · have hl := compare_on_branch S u hx hinge_mem h.1 right_notMem_Ioo
    have hr := compare_on_branch S u hinge_mem hy h.2 left_notMem_Ioo
    constructor
    · intro hu
      exact (hl.1 hu).trans (hr.1 (hu.trans (strictMonoOn_correctedSlope S hx hinge_mem h.1).le))
    · intro hu
      have hk := (leftSlope_le S hinge).trans (correctedSlope_lt_leftSlope S hinge_mem hy h.2).le
      exact (hr.2 hu).trans (hl.2 (hk.trans hu))
  exact compare_on_branch S u hx hy hxy h

variable {S} (B : BoxBounds S)

theorem angle_subset : Icc B.b_zero (31 / 100) ⊆ J_shoot :=
  Icc_subset_Icc_left (b_zero_mem B).1

structure IsContact (u x : ℝ) : Prop where
  mem : x ∈ Icc B.b_zero (31 / 100)
  lower : x = B.b_zero ∨ leftSlope S x ≤ u
  upper : u ≤ correctedSlope S x

theorem exists_contact (hu : u ∈ heightRange S) : ∃ x, IsContact B u x := by
  have hb := b_zero_lt_hinge B
  rcases le_total u (correctedSlope S B.b_zero) with h | h
  · exact ⟨B.b_zero, ⟨⟨le_rfl, (b_zero_mem B).2⟩, .inl rfl, h⟩⟩
  rw [correctedSlope, ite_eq_left hb] at h
  rcases le_total u (profileSlope S (1 / 50) hinge) with hl | hl
  · have hs : Icc B.b_zero hinge ⊆ J_shoot := Icc_subset_Icc (b_zero_mem B).1 hinge_mem.2
    obtain ⟨g, hg, rfl⟩ := intermediate_value_Icc hb.le
      ((continuousOn_profileSlope S (1 / 50)).mono hs) ⟨h, hl⟩
    have he : leftSlope S g = profileSlope S (1 / 50) g := ite_eq_left hg.2
    exact ⟨g, ⟨⟨hg.1, (hs hg).2⟩, .inr he.le, he.ge.trans (leftSlope_le S g)⟩⟩
  rcases le_total u (profileSlope S 0 hinge) with hr | hr
  · exact ⟨hinge, ⟨⟨hb.le, hinge_mem.2⟩, .inr (by simpa [leftSlope] using hl),
      by simpa [correctedSlope] using hr⟩⟩
  have ht := hu.2
  rw [correctedSlope, ite_eq_right hinge_mem.2.not_gt] at ht
  obtain ⟨g, hg, rfl⟩ := intermediate_value_Icc hinge_mem.2
    ((continuousOn_profileSlope S 0).mono right_subset) ⟨hr, ht⟩
  have he : correctedSlope S g = profileSlope S 0 g := ite_eq_right hg.1.not_gt
  exact ⟨g, ⟨⟨hb.le.trans hg.1, hg.2⟩, .inr ((leftSlope_le S g).trans he.le), he.ge⟩⟩

def minAngle (u : ℝ) : ℝ :=
  if hu : u ∈ heightRange S then (exists_contact B hu).choose else B.b_zero

theorem minAngle_contact (hu : u ∈ heightRange S) : IsContact B u (minAngle B u) := by
  rw [minAngle, dite_eq_left hu]
  exact (exists_contact B hu).choose_spec

theorem minAngle_mem (hu : u ∈ heightRange S) : minAngle B u ∈ Icc B.b_zero (31 / 100) :=
  (minAngle_contact B hu).mem

theorem IsContact.le_of_le {B : BoxBounds S} (hx : IsContact B u x)
    (hy : IsContact B v y) (h : u ≤ v) : x ≤ y := by
  by_contra! hxy
  have hs := correctedSlope_lt_leftSlope S (angle_subset B hy.mem) (angle_subset B hx.mem) hxy
  exact hs.not_ge (((hx.lower.resolve_left (hy.mem.1.trans_lt hxy).ne').trans h).trans hy.upper)

theorem monotoneOn_minAngle : MonotoneOn (minAngle B) (heightRange S) :=
  fun _ hu _ hv => (minAngle_contact B hu).le_of_le (minAngle_contact B hv)

theorem minAngle_eq_iff (hu : u ∈ heightRange S) : minAngle B u = x ↔ IsContact B u x := by
  have h := minAngle_contact B hu
  exact ⟨fun e => e ▸ h, fun hx => le_antisymm (h.le_of_le hx le_rfl) (hx.le_of_le h le_rfl)⟩

theorem minAngle_eq_b_iff (hu : u ∈ heightRange S) :
    minAngle B u = B.b_zero ↔ u ≤ correctedSlope S B.b_zero :=
  (minAngle_eq_iff B hu).trans
    ⟨fun h => h.upper, fun h => ⟨⟨le_rfl, (b_zero_mem B).2⟩, .inl rfl, h⟩⟩

theorem minAngle_eq_hinge_iff (hu : u ∈ heightRange S) :
    minAngle B u = hinge ↔
      u ∈ Icc (profileSlope S (1 / 50) hinge) (profileSlope S 0 hinge) := by
  have hb := b_zero_lt_hinge B
  rw [minAngle_eq_iff B hu]
  constructor
  · intro h
    simpa [leftSlope, correctedSlope] using And.intro (h.lower.resolve_left hb.ne') h.upper
  · intro h
    exact ⟨⟨hb.le, hinge_mem.2⟩, .inr (by simpa [leftSlope] using h.1),
      by simpa [correctedSlope] using h.2⟩

theorem correctedSlope_minAngle (hu : u ∈ heightRange S)
    (hb : minAngle B u ≠ B.b_zero) (hk : minAngle B u ≠ hinge) :
    correctedSlope S (minAngle B u) = u := by
  have h := minAngle_contact B hu
  exact le_antisymm ((leftSlope_eq S hk).ge.trans (h.lower.resolve_left hb)) h.upper

theorem minAngle_eq_of_slope (hx : x ∈ Icc B.b_zero (31 / 100))
    (hu : u ∈ Icc (leftSlope S x) (correctedSlope S x)) :
    u ∈ heightRange S ∧ minAngle B u = x := by
  have hj := angle_subset B hx
  have hlo : 0 < leftSlope S x := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, leftSlope_eq S (b_zero_lt_hinge B).ne]
      exact (correctedSlope_b_zero B).1
    exact (correctedSlope_b_zero B).1.trans (correctedSlope_lt_leftSlope S (b_zero_mem B) hj h)
  have hm : u ∈ heightRange S := ⟨hlo.le.trans hu.1, hu.2.trans
    ((strictMonoOn_correctedSlope S).monotoneOn hj (right_mem_Icc.mpr (by norm_num)) hx.2)⟩
  exact ⟨hm, (minAngle_eq_iff B hm).mpr ⟨hx, .inr hu.1, hu.2⟩⟩

theorem minAngle_left (hx : x ∈ Icc B.b_zero hinge) :
    minAngle B (profileSlope S (1 / 50) x) = x := by
  have he : leftSlope S x = profileSlope S (1 / 50) x := ite_eq_left hx.2
  exact (minAngle_eq_of_slope B ⟨hx.1, hx.2.trans hinge_mem.2⟩
    ⟨he.le, he.ge.trans (leftSlope_le S x)⟩).2

theorem minAngle_right (hx : x ∈ J_right) : minAngle B (profileSlope S 0 x) = x := by
  have he : correctedSlope S x = profileSlope S 0 x := ite_eq_right hx.1.not_gt
  exact (minAngle_eq_of_slope B ⟨(b_zero_lt_hinge B).le.trans hx.1, hx.2⟩
    ⟨(leftSlope_le S x).trans he.le, he.ge⟩).2

theorem minAngle_last : minAngle B (correctedSlope S (31 / 100)) = 31 / 100 :=
  (minAngle_eq_of_slope B (right_mem_Icc.mpr (b_zero_mem B).2) ⟨leftSlope_le S _, le_rfl⟩).2

theorem continuousOn_minAngle : ContinuousOn (minAngle B) (heightRange S) := by
  let : OrdConnected (heightRange S) := ordConnected_Icc
  let g : heightRange S → Icc B.b_zero (31 / 100) := fun u =>
    ⟨minAngle B u, minAngle_mem B u.property⟩
  have hm : Monotone g := fun u v h => monotoneOn_minAngle B u.property v.property h
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨hu, he⟩ := minAngle_eq_of_slope B x.property ⟨leftSlope_le S x, le_rfl⟩
    exact ⟨⟨_, hu⟩, Subtype.ext he⟩
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtypeVal.comp (hm.continuous_of_surjective hs))

theorem minAngle_mul_A_le_P0 (hu : u ∈ heightRange S) :
    u * A_coef S.C (minAngle B u) ≤ P0_fun S.C (minAngle B u) (S.T (minAngle B u)) := by
  have hj := angle_subset B (minAngle_mem B hu)
  have hs : correctedSlope S (minAngle B u) ≤ profileSlope S 0 (minAngle B u) := by
    unfold correctedSlope
    split
    · exact (profileSlope_gap S hj).le
    · exact le_rfl
  have h := (minAngle_contact B hu).upper.trans hs
  rw [profileSlope, sub_zero, le_div_iff₀ (A_pos S hj)] at h
  exact h

theorem objective_minAngle_lt (hu : u ∈ heightRange S) (hx : x ∈ Icc B.b_zero (31 / 100))
    (hne : x ≠ minAngle B u) : objective S u (minAngle B u) < objective S u x := by
  have h := minAngle_contact B hu
  have hg := angle_subset B h.mem
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (objective_compare S u (angle_subset B hx) hg hlt).2
      (h.lower.resolve_left (hx.1.trans_lt hlt).ne')
  exact (objective_compare S u hg (angle_subset B hx) hlt).1 h.upper

theorem isMinOn_objective (hu : u ∈ heightRange S) :
    IsMinOn (objective S u) (Icc B.b_zero (31 / 100)) (minAngle B u) := by
  refine isMinOn_iff.mpr fun x hx => ?_
  rcases eq_or_ne x (minAngle B u) with rfl | h
  · exact le_rfl
  exact (objective_minAngle_lt B hu hx h).le

theorem existsUnique_minAngle (hu : u ∈ heightRange S) :
    ∃! x, x ∈ Icc B.b_zero (31 / 100) ∧
      IsMinOn (objective S u) (Icc B.b_zero (31 / 100)) x := by
  have hg := minAngle_mem B hu
  refine ⟨_, ⟨hg, isMinOn_objective B hu⟩, fun x hx => ?_⟩
  exact of_not_not fun h => (objective_minAngle_lt B hu hx.1 h).not_ge (isMinOn_iff.mp hx.2 _ hg)

theorem R_dual_eq (hu : u ∈ heightRange S) :
    S.R_dual B.b_zero u = V_of S.C S.T k_corr (minAngle B u) - u * B_coef S.C (minAngle B u) := by
  unfold ShootingBounds.R_dual
  apply IsLeast.csInf_eq
  refine ⟨⟨_, minAngle_mem B hu, ?_⟩, ?_⟩
  · unfold B_coef
    ring
  · rintro _ ⟨x, hx, rfl⟩
    rw [mul_comm S.C u, mul_assoc]
    exact isMinOn_iff.mp (isMinOn_objective B hu) _ hx

theorem R_dual_le (hu : u ∈ heightRange S) (hx : x ∈ Icc B.b_zero (31 / 100)) :
    S.R_dual B.b_zero u ≤ V_of S.C S.T k_corr x - u * B_coef S.C x := by
  rw [R_dual_eq B hu]
  exact isMinOn_iff.mp (isMinOn_objective B hu) _ hx

end

end DelaunayChains.SignedPotential
