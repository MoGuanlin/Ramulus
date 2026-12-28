module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.InverseMap
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set
open scoped Topology

variable {h t : ℝ}

structure ParamDerivBounds (f : ℝ → ℝ) (h C₁ C₂ : ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ 2 f h
  first : |deriv f h| ≤ C₁
  second : |iteratedDeriv 2 f h| ≤ C₂

theorem iteratedDeriv_two_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f h)
    (hg : ContDiffAt ℝ 2 g h) :
    iteratedDeriv 2 (fun x => f x * g x) h =
      f h * iteratedDeriv 2 g h + 2 * (deriv f h * deriv g h) + iteratedDeriv 2 f h * g h := by
  rw [iteratedDeriv_fun_mul (n := 2) hf hg]
  norm_num [Finset.sum_range_succ, Nat.choose, mul_assoc]

namespace ParamDerivBounds

variable {u v : ℝ → ℝ} {U₁ U₂ V₁ V₂ : ℝ}

theorem const_add (hv : ParamDerivBounds v h V₁ V₂) (a : ℝ) :
    ParamDerivBounds (fun x => a + v x) h V₁ V₂ := by
  refine ⟨contDiffAt_const.add hv.contDiffAt, ?_, ?_⟩
  · rw [deriv_const_add]; exact hv.first
  · rw [iteratedDeriv_const_add (by decide)]; exact hv.second

theorem const_mul_of_abs_le_one (hv : ParamDerivBounds v h V₁ V₂) {c : ℝ} (hc : |c| ≤ 1) :
    ParamDerivBounds (fun x => c * v x) h V₁ V₂ := by
  refine ⟨contDiffAt_const.mul hv.contDiffAt, ?_, ?_⟩
  · rw [deriv_const_mul_field, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hv.first
  · rw [iteratedDeriv_const_mul_field, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hv.second

theorem of_mul_affine {a c : ℝ} (hv : ParamDerivBounds v h V₁ V₂) (hpos : 0 < v h)
    (he : (fun x => u x * v x) =ᶠ[𝓝 h] fun x => a + x * c)
    (h₁ : |c| + |u h| * V₁ ≤ U₁ * v h)
    (h₂ : |u h| * V₂ + 2 * (U₁ * V₁) ≤ U₂ * v h) :
    ParamDerivBounds u h U₁ U₂ := by
  have hu : ContDiffAt ℝ 2 u h := by
    have ha : ContDiffAt ℝ 2 (fun x : ℝ => a + x * c) h := by fun_prop
    apply (ha.div hv.contDiffAt hpos.ne').congr_of_eventuallyEq
    filter_upwards [he, hv.contDiffAt.continuousAt.eventually_ne hpos.ne'] with x hx hx'
    exact (eq_div_iff hx').mpr hx
  have hmul (r : ℝ) : |r| * v h = |r * v h| := by rw [abs_mul, abs_of_pos hpos]
  have hu₁ : |deriv u h| ≤ U₁ := by
    have hd := he.deriv_eq
    rw [deriv_fun_mul (hu.differentiableAt (by norm_num))
      (hv.contDiffAt.differentiableAt (by norm_num)), deriv_const_add,
      deriv_mul_const_field, deriv_id'', one_mul] at hd
    rw [← mul_le_mul_iff_left₀ hpos, hmul, eq_sub_of_add_eq hd]
    refine (abs_sub _ _).trans (le_trans ?_ h₁)
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.first (abs_nonneg _))
  refine ⟨hu, hu₁, ?_⟩
  have hd := he.iteratedDeriv_eq 2
  rw [iteratedDeriv_two_mul hu hv.contDiffAt, iteratedDeriv_const_add (by decide),
    iteratedDeriv_mul_const_field (fun x : ℝ => x)] at hd
  norm_num [iteratedDeriv_fun_id] at hd
  rw [← mul_le_mul_iff_left₀ hpos, hmul, eq_neg_of_add_eq_zero_right hd, abs_neg]
  refine (abs_add_le _ _).trans (le_trans ?_ h₂)
  rw [abs_mul, abs_mul, abs_mul, abs_two]
  exact add_le_add (mul_le_mul_of_nonneg_left hv.second (abs_nonneg _))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul hu₁ hv.first (abs_nonneg _) ((abs_nonneg _).trans hu₁)) zero_le_two)

end ParamDerivBounds

theorem Dₕ_pos (hh : h ∈ Icc 0 (1 / 10)) (t : ℝ) : 0 < Dₕ h t :=
  lt_of_lt_of_le (by norm_num) (Dₕ_bounds hh t).1

theorem hasDerivAt_Dₕ (hD : 0 < Dₕ h t) :
    HasDerivAt (fun x => Dₕ x t) (-(h * ℓ t ^ 2) / Dₕ h t) h := by
  have hd := ((hasDerivAt_pow 2 h).mul_const (ℓ t ^ 2)).const_sub 1
  apply (hd.sqrt (sqrt_pos.mp hD).ne').congr_deriv
  norm_num [Dₕ, div_eq_mul_inv, mul_inv_rev]
  ring

theorem iteratedDeriv_two_Dₕ (hh : h ∈ Icc 0 (1 / 10)) (t : ℝ) :
    iteratedDeriv 2 (fun x => Dₕ x t) h = -(ℓ t ^ 2) / Dₕ h t ^ 3 := by
  have hD := Dₕ_pos hh t
  have hd := hasDerivAt_Dₕ hD
  have he : deriv (fun x => Dₕ x t) =ᶠ[𝓝 h] fun x => -(x * ℓ t ^ 2) / Dₕ x t := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hD)] with x hx
    exact (hasDerivAt_Dₕ hx).deriv
  have hn := ((hasDerivAt_id' h).mul_const (ℓ t ^ 2)).fun_neg
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq, (hn.fun_div hd hD.ne').deriv]
  have hsq : Dₕ h t ^ 2 = 1 - h ^ 2 * ℓ t ^ 2 := sq_sqrt (sqrt_pos.mp hD).le
  field_simp
  linear_combination -(ℓ t ^ 2) * hsq

theorem Dₕ_deriv_bounds (hh : h ∈ Icc 0 (1 / 10)) (t : ℝ) :
    ParamDerivBounds (fun x => Dₕ x t) h 1 2 := by
  have hD := Dₕ_pos hh t
  have hl := (Dₕ_bounds hh t).1
  have hℓ : ℓ t ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, ← sin_φ]
    exact abs_sin_le_one _
  refine ⟨?_, ?_, ?_⟩
  · have hr : ContDiffAt ℝ 2 (fun x : ℝ => 1 - x ^ 2 * ℓ t ^ 2) h := by fun_prop
    exact hr.sqrt (sqrt_pos.mp hD).ne'
  · rw [(hasDerivAt_Dₕ hD).deriv, abs_div, abs_neg, abs_mul, abs_of_nonneg hh.1,
      abs_of_nonneg (sq_nonneg _), abs_of_pos hD, div_le_one hD]
    exact (mul_le_of_le_one_right hh.1 hℓ).trans (by linarith only [hh.2, hl])
  · rw [iteratedDeriv_two_Dₕ hh, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (pow_pos hD _), div_le_iff₀ (pow_pos hD _)]
    linarith only [hℓ, pow_le_pow_left₀ (by norm_num) hl 3]

theorem Aminus_deriv_bounds (hh : h ∈ Icc 0 (1 / 10)) (t : ℝ) :
    ParamDerivBounds (fun x => Aminus x t) h 2 2 := by
  have hd := Dₕ_deriv_bounds hh t
  have hc : ContDiffAt ℝ 2 (fun x : ℝ => c₀ t * x) h := by fun_prop
  unfold Aminus
  refine ⟨hd.contDiffAt.sub hc, ?_, ?_⟩
  · rw [deriv_fun_sub (hd.contDiffAt.differentiableAt (by norm_num))
      (hc.differentiableAt (by norm_num)), deriv_const_mul_id]
    have hcos : |c₀ t| ≤ 1 := by rw [← cos_φ]; exact abs_cos_le_one _
    exact (abs_sub _ _).trans ((add_le_add hd.first hcos).trans (by norm_num))
  · rw [iteratedDeriv_fun_sub (n := 2) hd.contDiffAt hc,
      iteratedDeriv_const_mul_field _ (fun x : ℝ => x)]
    simpa [iteratedDeriv_fun_id] using hd.second

theorem abs_uₕ_le (hh : 0 ≤ h) (ht : t ∈ Ioo 0 1) : |uₕ h t| ≤ h := by
  obtain ⟨hl, hu⟩ := uₕ_bounds hh ht
  exact (abs_of_nonneg hl).trans_le hu

theorem uₕ_deriv_bounds (hh : h ∈ Icc 0 (1 / 10)) (ht : t ∈ Ioo 0 1) :
    ParamDerivBounds (fun x => uₕ x t) h 2 4 := by
  have hv := (Dₕ_deriv_bounds hh t).const_add 1
  have hpos (x : ℝ) : 0 < 1 + Dₕ x t := add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)
  have hD := (Dₕ_bounds hh t).1
  have hu := (abs_uₕ_le hh.1 ht).trans hh.2
  refine ParamDerivBounds.of_mul_affine (a := 0) (c := ℓ t) hv (hpos h) ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x => by
      simp only [uₕ, div_mul_cancel₀ _ (hpos x).ne', zero_add]
  · rw [abs_of_pos (ℓ_pos ht)]
    linarith only [hD, hu, ℓ_le_one t]
  · linarith only [hD, hu]

theorem tMinus_den_deriv_bounds (hh : h ∈ Icc 0 (1 / 10)) (ht : t ∈ Ioo 0 1) :
    ParamDerivBounds (fun x => 1 + (2 * t - 1) * uₕ x t) h 2 4 := by
  have hc : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  exact ((uₕ_deriv_bounds hh ht).const_mul_of_abs_le_one hc).const_add 1

theorem factor_bounds_on_enlargedBox {b : ℕ} {p : Center} {σ k z : ℝ}
    (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hx : (σ, t, k, z) ∈ enlargedBox b p)
    (hh : h ∈ Icc 0 (stepSize σ)) :
    (h ≤ 1 / 10 ∧ h * Y b < 1 / 10) ∧
    (9 / 10 ≤ Dₕ h t ∧ ParamDerivBounds (fun x => Dₕ x t) h 1 2) ∧
    (1 / 2 ≤ Aminus h t ∧ ParamDerivBounds (fun x => Aminus x t) h 2 2) ∧
    (|uₕ h t| ≤ h ∧ ParamDerivBounds (fun x => uₕ x t) h 2 4) ∧
    (1 / 2 ≤ 1 + (2 * t - 1) * uₕ h t ∧
      ParamDerivBounds (fun x => 1 + (2 * t - 1) * uₕ x t) h 2 4) := by
  obtain ⟨hs, ht, _⟩ := inverse_margins hb hp hx hh
  have hY := (mul_le_mul_of_nonneg_right hh.2 (zero_le_one.trans (one_le_Y b))).trans_lt
    (step_margins hb hx.1).2.1
  exact ⟨⟨hs.2, hY⟩, ⟨(Dₕ_bounds hs t).1, Dₕ_deriv_bounds hs t⟩,
    ⟨(Aminus_bounds hs t).2, Aminus_deriv_bounds hs t⟩,
    ⟨abs_uₕ_le hs.1 ht, uₕ_deriv_bounds hs ht⟩,
    ⟨tMinus_den_bound hs ht, tMinus_den_deriv_bounds hs ht⟩⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
