module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.DensityBounds

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set

variable {b : ℕ} {h L : ℝ} {f g : ℝ → ℝ}

theorem ParamDerivBounds.sub_const {C₁ C₂ : ℝ} (hf : ParamDerivBounds f h C₁ C₂) (c : ℝ) :
    ParamDerivBounds (fun r => f r - c) h C₁ C₂ := by
  simpa only [sub_eq_add_neg, add_comm (-c)] using hf.const_add (-c)

theorem scaledβ_deriv_bounds {a : ℝ} (ha : 0 < a) (hu : a ≤ (η b)⁻¹) (d x : ℝ) :
    |scaledβ a d x| ≤ 2 * a ∧ ParamDerivBounds (scaledβ a d) x
      (2 * a * (5 * (η b)⁻¹)) (2 * a * (5 * (η b)⁻¹) ^ 2) := by
  have hd {n : ℕ} (hn : n ≤ 2) := scaledβ_bound ha hu hn d x
  refine ⟨?_, (scaledβ_contDiff a d).contDiffAt, ?_, hd le_rfl⟩
  · simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hd (Nat.zero_le 2)
  · simpa only [iteratedDeriv_one, pow_one] using hd (show 1 ≤ 2 by decide)

private def KernelCurveBounds (f : ℝ → ℝ) (h A q : ℝ) : Prop :=
  |f h| ≤ A ∧ ParamDerivBounds f h (A * q) (A * (q ^ 2 + q))

private theorem scaledβ_comp_bounds {a : ℝ} (ha : 0 < a) (hu : a ≤ (η b)⁻¹) (d : ℝ)
    (hf : ParamDerivBounds f h L L) :
    KernelCurveBounds (fun r => scaledβ a d (f r)) h (2 * a) (5 * (η b)⁻¹ * L) := by
  obtain ⟨hv, hd⟩ := scaledβ_deriv_bounds ha hu d (f h)
  exact ⟨hv, (hd.comp hf).mono (le_of_eq (by ring)) (le_of_eq (by ring))⟩

private theorem KernelCurveBounds.mul {A B q r : ℝ}
    (hf : KernelCurveBounds f h A q) (hg : KernelCurveBounds g h B r) :
    KernelCurveBounds (fun u => f u * g u) h (A * B) (q + r) := by
  have hd := hf.2.mul hg.2 hf.1 hg.1
  exact ⟨abs_mul_bound hf.1 hg.1, hd.mono (le_of_eq (by ring)) (le_of_eq (by ring))⟩

private theorem KernelCurveBounds.four {A q C : ℝ}
    (hf : KernelCurveBounds f h A (4 * (q * L))) (hL : 0 ≤ L)
    (hs : ∀ n : ℕ, n ≤ 2 → A * q ^ n ≤ C) :
    |f h| ≤ C ∧ ParamDerivBounds f h (4 * L * C) ((16 * L ^ 2 + 4 * L) * C) := by
  have h₀ : A ≤ C := by simpa only [pow_zero, mul_one] using hs 0 (by decide)
  have h₁ : A * q ≤ C := by simpa only [pow_one] using hs 1 (by decide)
  have h₂ := hs 2 le_rfl
  refine ⟨hf.1.trans h₀, hf.2.mono ?_ ?_⟩
  · calc
      _ = 4 * L * (A * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · calc
      _ = 16 * L ^ 2 * (A * q ^ 2) + 4 * L * (A * q) := by ring
      _ ≤ 16 * L ^ 2 * C + 4 * L * C := by gcongr
      _ = _ := by ring

theorem Ψ_curve_bounds (hb : 32 ≤ b) (p : Center) {γ : ℝ → State}
    (hσ : ParamDerivBounds (fun r => (γ r).1) h L L)
    (ht : ParamDerivBounds (fun r => (γ r).2.1) h L L)
    (hk : ParamDerivBounds (fun r => (γ r).2.2.1) h L L)
    (hz : ParamDerivBounds (fun r => (γ r).2.2.2) h L L) :
    let C := 10 ^ 6 * (η b)⁻¹ ^ 5 / M b
    |Ψ b p (γ h)| ≤ C ∧
      ParamDerivBounds (fun r => Ψ b p (γ r)) h (4 * L * C) ((16 * L ^ 2 + 4 * L) * C) := by
  have hχ := scaledβ_comp_bounds (div_pos zero_lt_two (M_pos b)) (two_div_M_le_inv_η hb) 3 hσ
  have hβ {u : ℝ → ℝ} (hu : ParamDerivBounds u h L L) (c : ℝ) :=
    scaledβ_comp_bounds (b := b) (inv_pos.mpr (η_pos b)) le_rfl 0 (hu.sub_const c)
  have hprod := hχ.mul ((hβ ht p.1).mul ((hβ hk p.2.1).mul (hβ hz p.2.2)))
  have hA (D : ℝ) : 2 * (2 / M b) * (2 * D * (2 * D * (2 * D))) = 32 * D ^ 3 / M b := by
    ring
  have hq (q : ℝ) : q + (q + (q + q)) = 4 * q := by ring
  rw [hA, hq] at hprod
  exact hprod.four ((abs_nonneg _).trans hσ.first) fun _ hn => Ψ_scale_bound b hn

variable {p : Center} {y : ℝ} {x : State}

theorem Ψ_ℐ_bounds_on_enlargedBox (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b)
    (hx : x ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize x.1)) :
    let u := fun r => Ψ b p (ℐ y r x)
    let L := 10 ^ 3 * (1 + Y b)
    let C := 10 ^ 6 * (η b)⁻¹ ^ 5 / M b
    |u h| ≤ C ∧ ParamDerivBounds u h (4 * L * C) ((16 * L ^ 2 + 4 * L) * C) := by
  obtain ⟨hσ, ht, hk, hz⟩ := ℐ_coordinate_bounds hb hp hy hx hh
  exact Ψ_curve_bounds hb p (γ := fun r => ℐ y r x) hσ ht hk hz

theorem pullback_bounds_on_enlargedBox (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hy : |y| ≤ Y b) (hx : x ∈ enlargedBox b p) (hh : h ∈ Icc 0 (stepSize x.1)) :
    let C := 10 ^ 6 * (η b)⁻¹ ^ 5 / M b
    ParamDerivBounds (fun r => J r x.2.1 * Ψ b p (ℐ y r x)) h
      (10 ^ 12 * (1 + Y b) * C) (10 ^ 16 * (1 + Y b) ^ 2 * C) := by
  obtain ⟨hu, hd⟩ := Ψ_ℐ_bounds_on_enlargedBox hb hp hy hx hh
  exact J_mul_bounds_on_enlargedBox hb hp hx hh (u := fun r => Ψ b p (ℐ y r x)) hu hd

theorem pullback_bounds_on_Icc (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hy : |y| ≤ Y b) (hx : x ∈ enlargedBox b p) :
    let F := fun r => J r x.2.1 * Ψ b p (ℐ y r x)
    let I := Icc 0 (stepSize x.1)
    let C := 10 ^ 6 * (η b)⁻¹ ^ 5 / M b
    ContDiffOn ℝ 2 F I ∧
      ∀ h ∈ I, ‖iteratedDerivWithin 2 F I h‖ ≤ 10 ^ 16 * (1 + Y b) ^ 2 * C := by
  have hd {u : ℝ} (hu : u ∈ Icc 0 (stepSize x.1)) :=
    pullback_bounds_on_enlargedBox hb hp hy hx hu
  refine ⟨fun _ hh => (hd hh).contDiffAt.contDiffWithinAt, fun r hr => ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (stepSize_pos x.1))
    (hd hr).contDiffAt hr, Real.norm_eq_abs]
  exact (hd hr).second

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
