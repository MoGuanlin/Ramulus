module

public import DelaunayStretch.Criticality.WedgeLength
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.Wedge
open Filter Real Set
open scoped InnerProductSpace Topology

variable {a b w : ℝ}

def cscFactor (w : ℝ) : ℝ := w / sin w

theorem cscFactor_pos (hw : w ∈ Ioo 0 π) : 0 < cscFactor w :=
  div_pos hw.1 (sin_pos_of_mem_Ioo hw)

theorem hasDerivAt_cscFactor (hw : w ∈ Ioo 0 π) :
    HasDerivAt cscFactor ((sin w - w * cos w) / sin w ^ 2) w :=
  ((hasDerivAt_id' w).fun_div (hasDerivAt_sin w)
    (sin_pos_of_mem_Ioo hw).ne').congr_deriv (by rw [one_mul])

theorem hasDerivAt_deriv_cscFactor (hw : w ∈ Ioo 0 π) :
    HasDerivAt (deriv cscFactor)
      ((w * (1 + cos w ^ 2) - 2 * sin w * cos w) / sin w ^ 3) w := by
  have hs := (sin_pos_of_mem_Ioo hw).ne'
  have hn := (hasDerivAt_sin w).fun_sub ((hasDerivAt_id' w).fun_mul (hasDerivAt_cos w))
  have hd := hn.fun_div ((hasDerivAt_sin w).fun_pow 2) (pow_ne_zero _ hs)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht using (hasDerivAt_cscFactor ht).deriv
  · norm_num
    field_simp
    rw [sin_sq]
    ring

theorem mul_cos_lt_sin (hw : w ∈ Ioo 0 π) : w * cos w < sin w := by
  have hm : StrictMonoOn (fun t => sin t - t * cos t) (Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) ?_
    rw [interior_Icc]
    intro t ht
    have hd := (hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_cos t))
    rw [hd.deriv]
    linarith only [mul_pos ht.1 (sin_pos_of_mem_Ioo ht)]
  simpa using hm (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hw) hw.1

theorem deriv_cscFactor_pos (hw : w ∈ Ioo 0 π) : 0 < deriv cscFactor w := by
  rw [(hasDerivAt_cscFactor hw).deriv]
  exact div_pos (sub_pos.mpr (mul_cos_lt_sin hw)) (sq_pos_of_pos (sin_pos_of_mem_Ioo hw))

theorem deriv2_cscFactor_pos (hw : w ∈ Ioo 0 π) : 0 < deriv (deriv cscFactor) w := by
  have hm : StrictMonoOn (fun t => t * (1 + cos t ^ 2) - 2 * sin t * cos t) (Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) ?_
    rw [interior_Icc]
    intro t ht
    have hs := sin_pos_of_mem_Ioo ht
    have hd := ((hasDerivAt_id' t).fun_mul (((hasDerivAt_cos t).fun_pow 2).const_add 1)).fun_sub
      (((hasDerivAt_sin t).const_mul 2).fun_mul (hasDerivAt_cos t))
    rw [hd.deriv]
    have h : 0 < sin t * (3 * sin t - 2 * t * cos t) :=
      mul_pos hs (by linarith only [hs, mul_cos_lt_sin ht])
    norm_num
    linarith only [h, sin_sq_add_cos_sq t]
  rw [(hasDerivAt_deriv_cscFactor hw).deriv]
  refine div_pos ?_ (pow_pos (sin_pos_of_mem_Ioo hw) 3)
  simpa only [sin_zero, zero_mul, mul_zero, sub_zero] using
    hm (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hw) hw.1

def secFactor (w : ℝ) : ℝ := w / cos (w / 2)

theorem cos_half_pos (hw : w ∈ Ioo 0 π) : 0 < cos (w / 2) :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (half_pos pi_pos)).trans (half_pos hw.1),
    div_lt_div_of_pos_right hw.2 zero_lt_two⟩

theorem sin_half_pos (hw : w ∈ Ioo 0 π) : 0 < sin (w / 2) :=
  sin_pos_of_pos_of_lt_pi (half_pos hw.1) ((half_lt_self hw.1).trans hw.2)

theorem secFactor_pos (hw : w ∈ Ioo 0 π) : 0 < secFactor w :=
  div_pos hw.1 (cos_half_pos hw)

theorem hasDerivAt_secFactor (hw : w ∈ Ioo 0 π) :
    HasDerivAt secFactor ((cos (w / 2) + w / 2 * sin (w / 2)) / cos (w / 2) ^ 2) w := by
  have h := hasDerivAt_id' w
  exact (h.fun_div (h.div_const 2).cos (cos_half_pos hw).ne').congr_deriv (by ring)

theorem hasDerivAt_deriv_secFactor (hw : w ∈ Ioo 0 π) :
    HasDerivAt (deriv secFactor)
      (w / (4 * cos (w / 2)) + deriv secFactor w * sin (w / 2) / cos (w / 2)) w := by
  have hc := (cos_half_pos hw).ne'
  have h := (hasDerivAt_id' w).div_const 2
  have hn := h.cos.fun_add (h.fun_mul h.sin)
  have hd := hn.fun_div (h.cos.fun_pow 2) (pow_ne_zero _ hc)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht using (hasDerivAt_secFactor ht).deriv
  · rw [(hasDerivAt_secFactor hw).deriv]
    norm_num
    field_simp
    ring

theorem deriv_secFactor_pos (hw : w ∈ Ioo 0 π) : 0 < deriv secFactor w := by
  have hc := cos_half_pos hw
  rw [(hasDerivAt_secFactor hw).deriv]
  exact div_pos (add_pos hc (mul_pos (half_pos hw.1) (sin_half_pos hw))) (sq_pos_of_pos hc)

theorem deriv2_secFactor_pos (hw : w ∈ Ioo 0 π) : 0 < deriv (deriv secFactor) w := by
  have hc := cos_half_pos hw
  rw [(hasDerivAt_deriv_secFactor hw).deriv]
  exact add_pos (div_pos hw.1 (by positivity))
    (div_pos (mul_pos (deriv_secFactor_pos hw) (sin_half_pos hw)) hc)

def lengthVector (a b w : ℝ) : Pt :=
  !₂[|a - b| * cscFactor w, √(a * b) * secFactor w]

theorem f_eq_norm (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    f a b w = ‖lengthVector a b w‖ := by
  have hs := (sin_pos_of_mem_Ioo hw).ne'
  have hc := (cos_half_pos hw).ne'
  have hhalf : sin w = 2 * sin (w / 2) * cos (w / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [← sq_eq_sq₀ (f_pos ha hb hw).le (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, f, mul_pow, sq_sqrt (chordSq_pos ha hb hw).le, chordSq_eq]
  change _ = (|a - b| * (w / sin w)) ^ 2 + (√(a * b) * (w / cos (w / 2))) ^ 2
  rw [mul_pow, sq_abs, mul_pow, sq_sqrt (mul_pos ha hb).le]
  field_simp
  rw [hhalf]
  ring

private theorem hasDerivAt_pair {u v : ℝ → ℝ} {u' v' : ℝ}
    (hu : HasDerivAt u u' w) (hv : HasDerivAt v v' w) :
    HasDerivAt (fun t => (!₂[u t, v t] : Pt)) !₂[u', v'] w := by
  have h : HasDerivAt (fun t => ![u t, v t]) ![u', v'] w :=
    hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨hu, hv⟩)
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin 2 => ℝ) 2 _).comp_hasDerivAt w h

theorem hasDerivAt_lengthVector (a b : ℝ) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (lengthVector a b)
      !₂[|a - b| * deriv cscFactor w, √(a * b) * deriv secFactor w] w :=
  hasDerivAt_pair ((hasDerivAt_cscFactor hw).differentiableAt.hasDerivAt.const_mul _)
    ((hasDerivAt_secFactor hw).differentiableAt.hasDerivAt.const_mul _)

theorem hasDerivAt_deriv_lengthVector (a b : ℝ) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (deriv (lengthVector a b))
      !₂[|a - b| * deriv (deriv cscFactor) w, √(a * b) * deriv (deriv secFactor) w] w := by
  have h := hasDerivAt_pair
    ((hasDerivAt_deriv_cscFactor hw).differentiableAt.hasDerivAt.const_mul |a - b|)
    ((hasDerivAt_deriv_secFactor hw).differentiableAt.hasDerivAt.const_mul √(a * b))
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht using (hasDerivAt_lengthVector a b ht).deriv

private theorem inner_lengthVector_pos (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < ⟪lengthVector a b w, (!₂[|a - b| * u, √(a * b) * v] : Pt)⟫_ℝ := by
  have h₁ := cscFactor_pos hw
  have h₂ := secFactor_pos hw
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  change 0 < |a - b| * cscFactor w * (|a - b| * u) + √(a * b) * secFactor w * (√(a * b) * v)
  positivity

theorem hasDerivAt_f (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    HasDerivAt (f a b)
      (⟪lengthVector a b w, deriv (lengthVector a b) w⟫_ℝ / f a b w) w := by
  have hp := f_pos ha hb hw
  rw [f_eq_norm ha hb hw] at hp ⊢
  have hv := (hasDerivAt_lengthVector a b hw).differentiableAt.hasDerivAt
  have hn := hv.norm_sq.sqrt (pow_ne_zero 2 hp.ne')
  simp only [sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hn
  apply hn.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht using f_eq_norm ha hb ht

theorem deriv_f_pos (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    0 < deriv (f a b) w := by
  rw [(hasDerivAt_f ha hb hw).deriv, (hasDerivAt_lengthVector a b hw).deriv]
  exact div_pos (inner_lengthVector_pos ha hb hw (deriv_cscFactor_pos hw)
    (deriv_secFactor_pos hw)) (f_pos ha hb hw)

theorem hasDerivAt_deriv_f (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    let V := lengthVector a b
    HasDerivAt (deriv (f a b))
      ((⟪V w, deriv (deriv V) w⟫_ℝ + ‖deriv V w‖ ^ 2 - deriv (f a b) w ^ 2) / f a b w) w := by
  have hp := (f_pos ha hb hw).ne'
  have hv := (hasDerivAt_lengthVector a b hw).differentiableAt.hasDerivAt
  have hv' := (hasDerivAt_deriv_lengthVector a b hw).differentiableAt.hasDerivAt
  have hf := (hasDerivAt_f ha hb hw).differentiableAt.hasDerivAt
  have hd := (hv.inner ℝ hv').fun_div hf hp
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hw.1 hw.2] with t ht using (hasDerivAt_f ha hb ht).deriv
  · rw [real_inner_self_eq_norm_sq, (hasDerivAt_f ha hb hw).deriv]
    field_simp

theorem abs_deriv_f_le (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    |deriv (f a b) w| ≤ ‖deriv (lengthVector a b) w‖ := by
  have hp := f_pos ha hb hw
  rw [(hasDerivAt_f ha hb hw).deriv, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    f_eq_norm ha hb hw, mul_comm]
  exact abs_real_inner_le_norm _ _

theorem deriv2_f_ge (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    ⟪lengthVector a b w, deriv (deriv (lengthVector a b)) w⟫_ℝ / f a b w ≤
      deriv (deriv (f a b)) w := by
  have hs : deriv (f a b) w ^ 2 ≤ ‖deriv (lengthVector a b) w‖ ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    exact abs_deriv_f_le ha hb hw
  rw [(hasDerivAt_deriv_f ha hb hw).deriv]
  exact div_le_div_of_nonneg_right (by linarith only [hs]) (f_pos ha hb hw).le

theorem deriv2_f_pos (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    0 < deriv (deriv (f a b)) w := by
  refine lt_of_lt_of_le (div_pos ?_ (f_pos ha hb hw)) (deriv2_f_ge ha hb hw)
  rw [(hasDerivAt_deriv_lengthVector a b hw).deriv]
  exact inner_lengthVector_pos ha hb hw (deriv2_cscFactor_pos hw) (deriv2_secFactor_pos hw)

theorem strictMonoOn_f (ha : 0 < a) (hb : 0 < b) : StrictMonoOn (f a b) (Ioo 0 π) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hw => (hasDerivAt_f ha hb hw).continuousAt.continuousWithinAt)
    (fun _ hw => deriv_f_pos ha hb (interior_subset hw))

end DelaunayStretch.Wedge

namespace DelaunayStretch.DiskChain

theorem IsWedge.derivatives_pos {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)}
    (hw : C.IsWedge i) :
    let F := Wedge.f (C.g i.castSucc) (C.g i.succ)
    0 < deriv F (C.meanRailAngle i) ∧ 0 < deriv (deriv F) (C.meanRailAngle i) := by
  obtain ⟨ha, hb⟩ := hw.chords_pos
  exact ⟨Wedge.deriv_f_pos ha hb hw.angle_mem, Wedge.deriv2_f_pos ha hb hw.angle_mem⟩

end DelaunayStretch.DiskChain
