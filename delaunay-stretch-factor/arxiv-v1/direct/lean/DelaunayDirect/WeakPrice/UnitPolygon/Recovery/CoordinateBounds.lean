module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.FactorBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set
open scoped Topology

variable {h t : ℝ}

theorem abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

namespace ParamDerivBounds

variable {u v : ℝ → ℝ} {U₀ U₁ U₂ V₀ V₁ V₂ : ℝ}

theorem mono (hu : ParamDerivBounds u h U₁ U₂) (h₁ : U₁ ≤ V₁) (h₂ : U₂ ≤ V₂) :
    ParamDerivBounds u h V₁ V₂ :=
  ⟨hu.contDiffAt, hu.first.trans h₁, hu.second.trans h₂⟩

theorem const_sub (hv : ParamDerivBounds v h V₁ V₂) (a : ℝ) :
    ParamDerivBounds (fun r => a - v r) h V₁ V₂ := by
  refine ⟨contDiffAt_const.sub hv.contDiffAt, ?_, ?_⟩
  · rw [deriv_const_sub, abs_neg]; exact hv.first
  · rw [iteratedDeriv_const_sub (by decide), iteratedDeriv_neg, abs_neg]; exact hv.second

theorem mul (hu : ParamDerivBounds u h U₁ U₂) (hv : ParamDerivBounds v h V₁ V₂)
    (hu₀ : |u h| ≤ U₀) (hv₀ : |v h| ≤ V₀) :
    ParamDerivBounds (fun r => u r * v r) h (U₁ * V₀ + U₀ * V₁)
      (U₀ * V₂ + 2 * (U₁ * V₁) + U₂ * V₀) := by
  refine ⟨hu.contDiffAt.mul hv.contDiffAt, ?_, ?_⟩
  · rw [deriv_fun_mul (hu.contDiffAt.differentiableAt (by norm_num))
      (hv.contDiffAt.differentiableAt (by norm_num))]
    exact (abs_add_le _ _).trans (add_le_add (abs_mul_bound hu.first hv₀)
      (abs_mul_bound hu₀ hv.first))
  · rw [iteratedDeriv_two_mul hu.contDiffAt hv.contDiffAt]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_mul_bound hu₀ hv.second) ?_)) (abs_mul_bound hu.second hv₀))
    exact abs_mul_bound abs_two.le (abs_mul_bound hu.first hv.first)

theorem inv_of_half_le (hv : ParamDerivBounds v h 2 4) (hl : 1 / 2 ≤ v h) :
    |(v h)⁻¹| ≤ 2 ∧ ParamDerivBounds (fun r => (v r)⁻¹) h 8 80 := by
  have hp : 0 < v h := by linarith only [hl]
  have hi : |(v h)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp), ← one_div, div_le_iff₀ hp]
    linarith only [hl]
  refine ⟨hi, of_mul_affine (a := 1) (c := 0) hv hp ?_ ?_ ?_⟩
  · filter_upwards [hv.contDiffAt.continuousAt.eventually_ne hp.ne'] with r hr
    simp only [inv_mul_cancel₀ hr, mul_zero, add_zero]
  · rw [abs_zero]; linarith only [hl, hi]
  · linarith only [hl, hi]

theorem log_of_half_le (hv : ParamDerivBounds v h 2 2) (hl : 1 / 2 ≤ v h) :
    ParamDerivBounds (fun r => log (v r)) h 4 20 := by
  have hp : 0 < v h := by linarith only [hl]
  obtain ⟨hi, hinv⟩ := (hv.mono le_rfl (show (2 : ℝ) ≤ 4 by norm_num)).inv_of_half_le hl
  have he : deriv (fun r => log (v r)) =ᶠ[𝓝 h] fun r => deriv v r * (v r)⁻¹ := by
    filter_upwards [hv.contDiffAt.eventually (by norm_num),
      hv.contDiffAt.continuousAt.eventually_ne hp.ne'] with r hr hn
    rw [deriv.log (hr.differentiableAt (by norm_num)) hn, div_eq_mul_inv]
  refine ⟨hv.contDiffAt.log hp.ne', ?_, ?_⟩
  · rw [he.eq_of_nhds]
    exact (abs_mul_bound hv.first hi).trans (by norm_num)
  · have hd := (hv.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one
    have h₂ := hv.second
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h₂
    rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq,
      deriv_fun_mul hd (hinv.contDiffAt.differentiableAt (by norm_num))]
    exact (abs_add_le _ _).trans ((add_le_add (abs_mul_bound h₂ hi)
      (abs_mul_bound hv.first hinv.first)).trans (by norm_num))

end ParamDerivBounds

variable {b : ℕ} {p : Center} {σ k z y : ℝ}

theorem reciprocal_bounds_on_enlargedBox (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize σ)) :
    (|(Aminus h t)⁻¹| ≤ 2 ∧ ParamDerivBounds (fun r => (Aminus r t)⁻¹) h 8 80) ∧
    (|(1 + (2 * t - 1) * uₕ h t)⁻¹| ≤ 2 ∧
      ParamDerivBounds (fun r => (1 + (2 * t - 1) * uₕ r t)⁻¹) h 8 80) := by
  obtain ⟨_, _, ⟨ha, hA⟩, _, hd, hD⟩ := factor_bounds_on_enlargedBox hb hp hx hh
  exact ⟨(hA.mono le_rfl (show (2 : ℝ) ≤ 4 by norm_num)).inv_of_half_le ha,
    hD.inv_of_half_le hd⟩

theorem tMinus_num_bounds (hh : h ∈ Icc 0 (1 / 10)) (ht : t ∈ Ioo 0 1) :
    |t - (1 - t) * uₕ h t| ≤ 2 ∧
      ParamDerivBounds (fun r => t - (1 - t) * uₕ r t) h 2 4 := by
  have hc : |1 - t| ≤ 1 := by
    rw [abs_of_pos (sub_pos.mpr ht.2)]
    exact sub_le_self _ ht.1.le
  refine ⟨(abs_sub _ _).trans ?_,
    ((uₕ_deriv_bounds hh ht).const_mul_of_abs_le_one hc).const_sub t⟩
  rw [abs_of_pos ht.1]
  linarith only [ht.2, abs_mul_bound hc (abs_uₕ_le hh.1 ht), hh.2]

theorem affine_num_bounds {a v : ℝ} (ha : |a| ≤ 1) (hv : |v| ≤ Y b)
    (hh : 0 ≤ h) (hY : h * Y b < 1 / 10) :
    |a - v * h| ≤ 2 ∧ ParamDerivBounds (fun r => a - v * r) h (Y b) 0 := by
  refine ⟨(abs_sub _ _).trans ?_, ParamDerivBounds.const_sub ?_ a⟩
  · linarith only [ha, abs_mul_bound hv (abs_of_nonneg hh).le, hY]
  refine ⟨by fun_prop, ?_, ?_⟩
  · rwa [deriv_const_mul_id]
  · rw [iteratedDeriv_const_mul_field _ (fun r : ℝ => r)]
    simp [iteratedDeriv_fun_id]

theorem tMinus_bounds_on_enlargedBox (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize σ)) :
    tMinus h t ∈ Ioo 0 1 ∧ ParamDerivBounds (fun r => tMinus r t) h (10 ^ 3) (10 ^ 3) := by
  obtain ⟨hs, ht, hlt⟩ := inverse_margins hb hp hx hh
  obtain ⟨hn, hN⟩ := tMinus_num_bounds hs ht
  obtain ⟨hi, hI⟩ := (reciprocal_bounds_on_enlargedBox hb hp hx hh).2
  refine ⟨(tMinus_bounds hh.1 ht hlt).1, ?_⟩
  simp only [tMinus, div_eq_mul_inv]
  exact (hN.mul hI hn hi).mono (by norm_num) (by norm_num)

theorem ℐ_coordinate_bounds (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b)
    {x : State} (hx : x ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize x.1)) :
    let C := 10 ^ 3 * (1 + Y b)
    ParamDerivBounds (fun r => (ℐ y r x).1) h C C ∧
    ParamDerivBounds (fun r => (ℐ y r x).2.1) h C C ∧
    ParamDerivBounds (fun r => (ℐ y r x).2.2.1) h C C ∧
    ParamDerivBounds (fun r => (ℐ y r x).2.2.2) h C C := by
  obtain ⟨σ, t, k, z⟩ := x
  obtain ⟨⟨_, hY⟩, _, ⟨ha, hA⟩, _⟩ := factor_bounds_on_enlargedBox hb hp hx hh
  obtain ⟨hi, hI⟩ := (reciprocal_bounds_on_enlargedBox hb hp hx hh).1
  obtain ⟨_, _, hk, hz⟩ := enlargedBox_subset_valueBox hb hp hx
  have ht := (tMinus_bounds_on_enlargedBox hb hp hx hh).2
  let C := 10 ^ 3 * (1 + Y b)
  have hC : 10 ^ 3 ≤ C := by unfold C; linarith only [one_le_Y b]
  have hq {a v : ℝ} (ha' : |a| ≤ 1) (hv : |v| ≤ Y b) :
      ParamDerivBounds (fun r => (a - v * r) / Aminus r t) h C C := by
    obtain ⟨hn, hN⟩ := affine_num_bounds ha' hv hh.1 hY
    simp only [div_eq_mul_inv]
    apply (hN.mul hI hn hi).mono <;> unfold C <;> linarith only [one_le_Y b]
  refine ⟨((hA.log_of_half_le ha).const_add σ).mono (le_trans (by norm_num) hC)
    (le_trans (by norm_num) hC), ht.mono hC hC, ?_, hq ((abs_of_nonneg hz.1).trans_le hz.2) hy⟩
  simpa only [ℐ, one_mul] using hq (abs_le.mpr hk) (abs_one.trans_le (one_le_Y b))

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
