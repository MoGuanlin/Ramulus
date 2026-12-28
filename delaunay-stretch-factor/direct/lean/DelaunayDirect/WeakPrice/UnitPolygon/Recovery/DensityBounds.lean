module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.CoordinateBounds
public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.ParameterDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set

variable {h t : ℝ}

namespace ParamDerivBounds

variable {f g : ℝ → ℝ} {F₁ F₂ G₁ G₂ : ℝ}

theorem comp (hg : ParamDerivBounds g (f h) G₁ G₂) (hf : ParamDerivBounds f h F₁ F₂) :
    ParamDerivBounds (g ∘ f) h (G₁ * F₁) (G₂ * F₁ ^ 2 + G₁ * F₂) := by
  refine ⟨hg.contDiffAt.comp h hf.contDiffAt, ?_, ?_⟩
  · rw [deriv_comp h (hg.contDiffAt.differentiableAt (by norm_num))
      (hf.contDiffAt.differentiableAt (by norm_num))]
    exact abs_mul_bound hg.first hf.first
  · rw [iteratedDeriv_comp_two hg.contDiffAt hf.contDiffAt]
    have hs : |deriv f h ^ 2| ≤ F₁ ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hf.first 2
    exact (abs_add_le _ _).trans (add_le_add (abs_mul_bound hg.second hs)
      (abs_mul_bound hg.first hf.second))

theorem mul_const (hf : ParamDerivBounds f h F₁ F₂) {c C : ℝ} (hc : |c| ≤ C) :
    ParamDerivBounds (fun r => f r * c) h (F₁ * C) (F₂ * C) := by
  refine ⟨hf.contDiffAt.mul contDiffAt_const, ?_, ?_⟩
  · rw [deriv_mul_const_field]
    exact abs_mul_bound hf.first hc
  · rw [iteratedDeriv_mul_const_field]
    exact abs_mul_bound hf.second hc

end ParamDerivBounds

theorem half_le_lam (t : ℝ) : 1 / 2 ≤ lam t := by
  unfold lam
  linarith only [sq_nonneg (1 - 2 * t)]

theorem abs_inv_lam_le_two (t : ℝ) : |(lam t)⁻¹| ≤ 2 := by
  rw [abs_of_pos (inv_pos.mpr (lam_pos t)), ← one_div, div_le_iff₀ (lam_pos t)]
  linarith only [half_le_lam t]

theorem iteratedDeriv_two_lam (t : ℝ) : iteratedDeriv 2 lam t = 4 := by
  have hd : deriv lam = fun u => 4 * u - 2 := funext fun u => (hasDerivAt_lam u).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_sub_const, deriv_const_mul_id]

theorem lam_bounds (ht : t ∈ Icc 0 1) :
    |lam t| ≤ 1 ∧ ParamDerivBounds lam t 2 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (lam_pos t), lam]
    linarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  · unfold lam
    fun_prop
  · rw [(hasDerivAt_lam t).deriv, abs_le]
    constructor <;> linarith only [ht.1, ht.2]
  · rw [iteratedDeriv_two_lam]
    norm_num

variable {b : ℕ} {p : Center} {σ k z : ℝ}

theorem lam_tMinus_bounds_on_enlargedBox (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize σ)) :
    |lam (tMinus h t)| ≤ 1 ∧
      ParamDerivBounds (fun r => lam (tMinus r t)) h (2 * 10 ^ 3) (4 * 10 ^ 6 + 2 * 10 ^ 3) := by
  obtain ⟨ht, hd⟩ := tMinus_bounds_on_enlargedBox hb hp hx hh
  obtain ⟨hl, hlam⟩ := lam_bounds (Ioo_subset_Icc_self ht)
  have hc := hlam.comp (f := fun r => tMinus r t) hd
  exact ⟨hl, hc.mono le_rfl (by norm_num)⟩

theorem Aminus_inv_sq_bounds_on_enlargedBox (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize σ)) :
    |(Aminus h t)⁻¹ ^ 2| ≤ 4 ∧
      ParamDerivBounds (fun r => (Aminus r t)⁻¹ ^ 2) h 32 448 := by
  obtain ⟨hi, hI⟩ := (reciprocal_bounds_on_enlargedBox hb hp hx hh).1
  simp only [sq]
  constructor
  · exact (abs_mul_bound hi hi).trans (by norm_num)
  · exact (hI.mul hI hi hi).mono (by norm_num) (by norm_num)

theorem J_eq_mul_inv (h t : ℝ) :
    J h t = lam (tMinus h t) * (Aminus h t)⁻¹ ^ 2 * (lam t)⁻¹ := by
  rw [J, div_eq_mul_inv, mul_inv_rev, inv_pow, mul_assoc]

theorem J_bounds_on_enlargedBox (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize σ)) :
    |J h t| ≤ 10 ^ 8 ∧ ParamDerivBounds (fun r => J r t) h (10 ^ 8) (10 ^ 8) := by
  obtain ⟨hl, hlam⟩ := lam_tMinus_bounds_on_enlargedBox hb hp hx hh
  obtain ⟨ha, hA⟩ := Aminus_inv_sq_bounds_on_enlargedBox hb hp hx hh
  have hi := abs_inv_lam_le_two t
  have hprod := hlam.mul hA hl ha
  simp only [J_eq_mul_inv]
  constructor
  · exact (abs_mul_bound (abs_mul_bound hl ha) hi).trans (by norm_num)
  · exact (hprod.mul_const hi).mono (by norm_num) (by norm_num)

theorem J_mul_bounds_on_enlargedBox (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    {x : State} (hx : x ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize x.1))
    {u : ℝ → ℝ} {C : ℝ} (hu : |u h| ≤ C)
    (hd : let L := 10 ^ 3 * (1 + Y b)
          ParamDerivBounds u h (4 * L * C) ((16 * L ^ 2 + 4 * L) * C)) :
    ParamDerivBounds (fun r => J r x.2.1 * u r) h (10 ^ 12 * (1 + Y b) * C)
      (10 ^ 16 * (1 + Y b) ^ 2 * C) := by
  obtain ⟨σ, t, k, z⟩ := x
  obtain ⟨hj, hJ⟩ := J_bounds_on_enlargedBox hb hp hx hh
  have hC := (abs_nonneg _).trans hu
  have hYC := mul_nonneg (zero_le_one.trans (one_le_Y b)) hC
  have hY₂C := mul_nonneg (sq_nonneg (Y b)) hC
  apply (hJ.mul hd hj hu).mono
  · linarith only [hC, hYC]
  · linarith only [hC, hYC, hY₂C]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
