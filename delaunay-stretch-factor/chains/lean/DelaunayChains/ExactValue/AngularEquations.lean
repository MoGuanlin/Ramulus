import DelaunayChains.ODEModel
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace DelaunayChains.ExactValue

open ODEModel Set Filter
open scoped Topology

theorem switch_target {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin r ∧ r - Real.sin r ∈ Ioo 0 (r + Real.sin r) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, Real.two_le_pi])
  exact ⟨hs, sub_pos.mpr (Real.sin_lt hr.1), by linarith⟩

theorem switch_dist {r s u v : ℝ} (hr : r < 1) (hs : s < 1)
    (hu : IsSwitchAngle r u) (hv : IsSwitchAngle s v) :
    dist u v ≤ dist (r - Real.sin r) (s - Real.sin s) := by
  rw [Real.dist_eq, Real.dist_eq, ← hu.2.2, ← hv.2.2]
  have hπ := Real.two_le_pi
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    refine le_trans ?_ (neg_le_abs _)
    linarith [Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hu.1]) (by linarith [hv.2.1]) h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_abs_self _)
    linarith [Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hv.1]) (by linarith [hu.2.1]) h]

theorem hasDerivAt_switch {w : ℝ → ℝ} (hw : ∀ r, 0 < r → r < Real.pi → IsSwitchAngle r (w r))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt w ((1 - Real.cos r) / (1 + Real.cos (w r))) r := by
  have hπ := Real.two_le_pi
  have spec : ∀ s ∈ Ioo (0 : ℝ) 1, IsSwitchAngle s (w s) :=
    fun s hs => hw s hs.1 (by linarith [hs.2])
  have h := spec r hr
  have hcos : 0 < Real.cos (w r) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [h.1], by linarith [h.2.1, hr.2]⟩
  have hright := (hasDerivAt_id' r).fun_sub (Real.hasDerivAt_sin r)
  have hcont : ContinuousAt w r := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_iff_dist_tendsto_zero.mp hright.continuousAt.tendsto)
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact switch_dist hs.2 hr.2 (spec s hs) h
  refine HasDerivAt.of_comp_left hcont
    ((hasDerivAt_id' (w r)).fun_add (Real.hasDerivAt_sin _)) hright (by positivity) ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
  exact (spec s hs).2.2

theorem angular_partials {c s r z' v' : ℝ} {p k w : ℝ → ℝ}
    (hw : ∀ r, 0 < r → r < Real.pi → IsSwitchAngle r (w r)) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hz : HasDerivAt (Z_of c p k) z' s) (hv : HasDerivAt (W_of c p k) v' (j_arg w s r)) :
    let dw := (1 - Real.cos r) / (1 + Real.cos (w r))
    let dρ := (Real.cos (w r) * dw - rho_ratio w r * Real.cos r) / Real.sin r
    HasDerivAt (fun u => Phi_of c p k w u r) (z' + rho_ratio w r * v') s ∧
    HasDerivAt (fun u => Phi_of c p k w s u)
      (-dρ * W_of c p k (j_arg w s r) + rho_ratio w r * (1 - dw) * v') r := by
  intro dw dρ
  have hdw := hasDerivAt_switch hw hr
  have hsin := (switch_target hr).1
  have hρ : HasDerivAt (rho_ratio w) dρ r := by
    apply (hdw.sin.fun_div (Real.hasDerivAt_sin r) hsin.ne').congr_deriv
    unfold dρ dw rho_ratio
    field_simp
  have hjs := ((hasDerivAt_id' s).fun_neg.sub_const r).add_const (w r)
  have hjr := ((hasDerivAt_id' r).const_sub (-s)).fun_add hdw
  constructor
  · apply (hz.fun_sub ((hv.comp s hjs).const_mul (rho_ratio w r))).congr_deriv
    ring
  · apply ((hρ.fun_mul (hv.comp r hjr)).const_sub (Z_of c p k s)).congr_deriv
    change -(dρ * W_of c p k (j_arg w s r) + rho_ratio w r * (v' * (-1 + dw))) = _
    ring

end DelaunayChains.ExactValue
