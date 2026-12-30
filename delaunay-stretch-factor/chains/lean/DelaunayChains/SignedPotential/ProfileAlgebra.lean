import DelaunayChains.SignedPotential.ProfileCalculus
import DelaunayChains.NumericInterface
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Monotone.Union

namespace DelaunayChains.SignedPotential

open ODEModel Set
open scoped Topology

noncomputable section

def hinge : ℝ := -82 / 100
def J_left : Set ℝ := Icc (-88 / 100) hinge
def J_right : Set ℝ := Icc hinge (31 / 100)

theorem hinge_mem : hinge ∈ J_shoot := by norm_num [J_shoot, hinge]

theorem left_subset : J_left ⊆ J_shoot := Icc_subset_Icc le_rfl hinge_mem.2
theorem right_subset : J_right ⊆ J_shoot := Icc_subset_Icc hinge_mem.1 le_rfl
theorem branches_cover : J_left ∪ J_right = J_shoot :=
  Icc_union_Icc_eq_Icc hinge_mem.1 hinge_mem.2

theorem k_corr_eq_left {x : ℝ} (hx : x ≤ hinge) : k_corr x = (hinge - x) / 50 := by
  unfold k_corr
  unfold hinge at *
  rw [max_eq_right (by linarith)]
  ring

private theorem strictMonoOn_Icc_of_pos {a b : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hp : ∀ x ∈ Icc a b, 0 < f' x) : StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => hp x (interior_subset hx))

variable (S : ShootingBounds) {x : ℝ}

theorem A_pos (hx : x ∈ J_shoot) : 0 < A_coef S.C x :=
  zero_lt_one.trans (S.hshape_A_gt_one x hx)

theorem strictAntiOn_T : StrictAntiOn S.T J_shoot := by
  have hd := fun x hx => (S.hroot.2.1 x hx).2.2.2
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => S.hshape_Tderiv_neg x (interior_subset hx))

theorem strictMonoOn_B : StrictMonoOn (B_coef S.C) J_shoot :=
  strictMonoOn_Icc_of_pos (fun x _ => (hasDerivAt_B S.C x).hasDerivWithinAt)
    (fun _ hx => A_pos S hx)

theorem hasDerivWithinAt_V_left (hx : x ∈ J_left) :
    HasDerivWithinAt (V_of S.C S.T k_corr) (P0_fun S.C x (S.T x) - 1 / 50) J_left x := by
  have hv := (hasDerivWithinAt_V0 S.hroot.2.1 (left_subset hx)).mono left_subset
  have hk := ((hasDerivWithinAt_id x J_left).const_sub hinge).div_const 50
  refine ((hv.fun_add hk).congr_deriv (by ring)).congr_of_mem ?_ hx
  intro z hz
  exact congrArg (V0_fun S.C z (S.T z) + ·) (k_corr_eq_left hz.2)

theorem hasDerivWithinAt_V_right (hx : x ∈ J_right) :
    HasDerivWithinAt (V_of S.C S.T k_corr) (P0_fun S.C x (S.T x)) J_right x := by
  have hv := (hasDerivWithinAt_V0 S.hroot.2.1 (right_subset hx)).mono right_subset
  refine hv.congr_of_mem ?_ hx
  intro z hz
  rw [V_of, k_corr_eq_zero hz.1, add_zero]

theorem continuousOn_V : ContinuousOn (V_of S.C S.T k_corr) J_shoot := by
  rw [← branches_cover]
  exact ContinuousOn.union_of_isClosed
    (fun _ hx => (hasDerivWithinAt_V_left S hx).continuousWithinAt)
    (fun _ hx => (hasDerivWithinAt_V_right S hx).continuousWithinAt) isClosed_Icc isClosed_Icc

theorem strictMonoOn_V : StrictMonoOn (V_of S.C S.T k_corr) J_shoot := by
  have hl : StrictMonoOn (V_of S.C S.T k_corr) J_left :=
    strictMonoOn_Icc_of_pos (fun _ hx => hasDerivWithinAt_V_left S hx)
      (fun x hx => sub_pos.mpr (S.hshape_P0_pos x (left_subset hx)))
  have hr : StrictMonoOn (V_of S.C S.T k_corr) J_right :=
    strictMonoOn_Icc_of_pos (fun _ hx => hasDerivWithinAt_V_right S hx)
      (fun x hx => lt_trans (by norm_num) (S.hshape_P0_pos x (right_subset hx)))
  rw [← branches_cover]
  exact hl.union hr (isGreatest_Icc hinge_mem.1) (isLeast_Icc hinge_mem.2)

theorem strictMonoOn_W : StrictMonoOn (W_of S.C S.T k_corr) J_shoot :=
  fun _ hx _ hy hxy => add_lt_add (add_lt_add_left (strictMonoOn_V S hx hy hxy) 1)
    (strictMonoOn_B S hx hy hxy)

theorem Z_gt (hx : x ∈ J_shoot) : 1 / 250 < Z_of S.C S.T k_corr x := by
  have hk : 0 ≤ k_corr x := div_nonneg (le_max_left _ _) (by norm_num)
  unfold Z_of V_of
  linarith only [hk, S.hshape_Z0_pos x hx]

def profileSlope (r x : ℝ) : ℝ := (P0_fun S.C x (S.T x) - r) / A_coef S.C x

theorem hasDerivWithinAt_profileSlope (r : ℝ) (hx : x ∈ J_shoot) :
    HasDerivWithinAt (profileSlope S r)
      ((V0pp_fun S.C x (S.T x) + B_coef S.C x * (P0_fun S.C x (S.T x) - r) / A_coef S.C x)
        / A_coef S.C x) J_shoot x := by
  have hA := (A_pos S hx).ne'
  have hp := (hasDerivWithinAt_P0 S.hroot.2.1 hx).sub_const r
  apply (hp.fun_div (hasDerivAt_A S.C x).hasDerivWithinAt hA).congr_deriv
  field_simp
  ring

theorem continuousOn_profileSlope (r : ℝ) : ContinuousOn (profileSlope S r) J_shoot :=
  fun _ hx => (hasDerivWithinAt_profileSlope S r hx).continuousWithinAt

theorem strictMonoOn_profileSlope {r : ℝ} (hr : r = 0 ∨ r = 1 / 50) :
    StrictMonoOn (profileSlope S r) J_shoot := by
  refine strictMonoOn_Icc_of_pos (fun _ hx => hasDerivWithinAt_profileSlope S r hx) ?_
  intro x hx
  apply div_pos _ (A_pos S hx)
  rcases hr with rfl | rfl
  · simpa only [sub_zero] using S.hshape_slope_mono_0 x hx
  · exact S.hshape_slope_mono_corr x hx

theorem profileSlope_gap (hx : x ∈ J_shoot) :
    profileSlope S (1 / 50) x < profileSlope S 0 x := by
  apply div_lt_div_of_pos_right _ (A_pos S hx)
  linarith

theorem derivWithin_V_hinge_gap :
    derivWithin (V_of S.C S.T k_corr) J_left hinge / A_coef S.C hinge <
    derivWithin (V_of S.C S.T k_corr) J_right hinge / A_coef S.C hinge := by
  have hl : hinge ∈ J_left := ⟨hinge_mem.1, le_rfl⟩
  have hr : hinge ∈ J_right := ⟨le_rfl, hinge_mem.2⟩
  have ul : UniqueDiffOn ℝ J_left := uniqueDiffOn_Icc (by norm_num [hinge])
  have ur : UniqueDiffOn ℝ J_right := uniqueDiffOn_Icc (by norm_num [hinge])
  rw [(hasDerivWithinAt_V_left S hl).derivWithin (ul _ hl),
      (hasDerivWithinAt_V_right S hr).derivWithin (ur _ hr)]
  simpa only [profileSlope, sub_zero] using profileSlope_gap S hinge_mem

def correctedSlope (x : ℝ) : ℝ :=
  if x < hinge then profileSlope S (1 / 50) x else profileSlope S 0 x

theorem strictMonoOn_correctedSlope : StrictMonoOn (correctedSlope S) J_shoot := by
  intro x hx y hy hxy
  have hl := strictMonoOn_profileSlope S (r := 1 / 50) (Or.inr rfl) hx hy hxy
  have hr := strictMonoOn_profileSlope S (r := 0) (Or.inl rfl) hx hy hxy
  unfold correctedSlope
  by_cases hy' : y < hinge
  · rw [ite_eq_left hy', ite_eq_left (hxy.trans hy')]
    exact hl
  rw [ite_eq_right hy']
  split
  · exact hl.trans (profileSlope_gap S hy)
  · exact hr

theorem derivWithin_V_div_A (hx : x ∈ J_shoot) (hne : x ≠ hinge) :
    derivWithin (V_of S.C S.T k_corr) J_shoot x / A_coef S.C x = correctedSlope S x := by
  have hu : UniqueDiffOn ℝ J_shoot := uniqueDiffOn_Icc (by norm_num)
  rcases lt_or_gt_of_ne hne with h | h
  · have hs : J_left ∈ 𝓝[J_shoot] x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
        with z hz hz'
      exact ⟨hz.1, le_of_lt hz'⟩
    have hd := (hasDerivWithinAt_V_left S ⟨hx.1, h.le⟩).mono_of_mem_nhdsWithin hs
    rw [hd.derivWithin (hu x hx), correctedSlope, ite_eq_left h, profileSlope]
  · have hs : J_right ∈ 𝓝[J_shoot] x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
        with z hz hz'
      exact ⟨le_of_lt hz', hz.2⟩
    have hd := (hasDerivWithinAt_V_right S ⟨h.le, hx.2⟩).mono_of_mem_nhdsWithin hs
    rw [hd.derivWithin (hu x hx), correctedSlope, ite_eq_right h.not_gt, profileSlope, sub_zero]

theorem strictMonoOn_derivWithin_V_div_A :
    StrictMonoOn (fun x => derivWithin (V_of S.C S.T k_corr) J_shoot x / A_coef S.C x)
      (J_shoot \ {hinge}) :=
  ((strictMonoOn_correctedSlope S).mono sdiff_subset).congr
    (fun _ hx => (derivWithin_V_div_A S hx.1 hx.2).symm)

theorem bracket_subset :
    Icc (-8793242643 / 10 ^ 10) (-8793242639 / 10 ^ 10) ⊆ J_shoot :=
  Icc_subset_Icc (by norm_num) (by norm_num)

theorem exists_V_zero_in_bracket :
    ∃ b ∈ Ioo (-8793242643 / 10 ^ 10) (-8793242639 / 10 ^ 10), V_of S.C S.T k_corr b = 0 :=
  intermediate_value_Ioo (by norm_num) ((continuousOn_V S).mono bracket_subset)
    ⟨S.hV_neg_lo, S.hV_pos_hi⟩

theorem existsUnique_V_zero : ∃! b, b ∈ J_shoot ∧ V_of S.C S.T k_corr b = 0 := by
  obtain ⟨b, hb, hz⟩ := exists_V_zero_in_bracket S
  have hj := bracket_subset (Ioo_subset_Icc_self hb)
  exact ⟨b, ⟨hj, hz⟩, fun _ hx => (strictMonoOn_V S).injOn hx.1 hj (hx.2.trans hz.symm)⟩

variable {S} (B : BoxBounds S)

theorem b_zero_mem : B.b_zero ∈ J_shoot := bracket_subset B.hb_mem

theorem V_zero_iff (hx : x ∈ J_shoot) : V_of S.C S.T k_corr x = 0 ↔ x = B.b_zero := by
  rw [← B.hb_zero]
  exact (strictMonoOn_V S).injOn.eq_iff hx (b_zero_mem B)

theorem b_zero_in_bracket :
    B.b_zero ∈ Ioo (-8793242643 / 10 ^ 10) (-8793242639 / 10 ^ 10) := by
  obtain ⟨b, hb, hz⟩ := exists_V_zero_in_bracket S
  rwa [← (V_zero_iff B (bracket_subset (Ioo_subset_Icc_self hb))).mp hz]

theorem b_zero_lt_hinge : B.b_zero < hinge :=
  (b_zero_in_bracket B).2.trans (by norm_num [hinge])

theorem W_b_zero_neg : W_of S.C S.T k_corr B.b_zero < 0 := by
  rw [W_of, B.hb_zero, zero_add]
  exact S.hB_at_b_lt_neg1 _ B.hb_mem

theorem correctedSlope_b_zero : correctedSlope S B.b_zero ∈ Ioo (0 : ℝ) 1 := by
  rw [correctedSlope, ite_eq_left (b_zero_lt_hinge B)]
  exact S.hslope_at_b _ B.hb_mem

theorem correctedSlope_right (S : ShootingBounds) : 1 < correctedSlope S (31 / 100) := by
  rw [correctedSlope, ite_eq_right (by norm_num [hinge]), profileSlope, sub_zero]
  exact S.hslope_at_right

end

end DelaunayChains.SignedPotential
