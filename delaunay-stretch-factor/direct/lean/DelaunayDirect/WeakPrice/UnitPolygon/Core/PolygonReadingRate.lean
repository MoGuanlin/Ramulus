module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonReading
public import DelaunayDirect.EdgeReading.PolarRate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set

variable (T : EdgeReading.NormalizedFace)

def transitPoint (r θ : ℝ) : ReadingPoint :=
  (tInv θ, T.b θ / sin θ, r / sin θ)

def radialFormula (g : ReadingPoint → ℝ) (r θ : ℝ) : ℝ :=
  sin θ * g (transitPoint T r θ)

theorem radialFormula_readingAt (f : ℝ → ℝ → ℝ → ℝ) (r θ : ℝ) :
    radialFormula T (readingAt f) r θ = T.radial (angleProfile f) r θ := by
  rw [T.radial_eq]
  rfl

section

variable {r θ : ℝ}

theorem transitPoint_mem_readingBox (hθ : θ ∈ Icc T.α T.γ) (hr : r ∈ Icc 0 (sin θ)) :
    transitPoint T r θ ∈ readingBox :=
  ⟨(tInv_spec (Ioo_subset_Icc_self (T.angle_mem hθ))).1, abs_le.mp (T.slope_le_one hθ),
    div_nonneg hr.1 (T.sin_pos hθ).le, (div_le_one (T.sin_pos hθ)).mpr hr.2⟩

theorem transitPoint_z_mem_Ioo (hr : r ∈ Ioo 0 (sin θ)) :
    (transitPoint T r θ).2.2 ∈ Ioo 0 1 :=
  ⟨div_pos hr.1 (hr.1.trans hr.2), (div_lt_one (hr.1.trans hr.2)).mpr hr.2⟩

theorem ℓ_mul_transitPoint (hθ : θ ∈ Ioo 0 π) :
    ℓ (transitPoint T r θ).1 * (transitPoint T r θ).2.2 = r := by
  rw [transitPoint, ℓ_tInv (Ioo_subset_Icc_self hθ)]
  exact mul_div_cancel₀ _ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'

theorem continuousAt_transitPoint (hθ : θ ∈ Ioo 0 π) :
    ContinuousAt (fun q : ℝ × ℝ => transitPoint T q.1 q.2) (r, θ) := by
  have hl := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hs : ContinuousAt (fun q : ℝ × ℝ => sin q.2) (r, θ) :=
    continuous_sin.continuousAt.comp continuousAt_snd
  exact ((hasDerivAt_tInv hθ).continuousAt.comp continuousAt_snd).prodMk
    (((T.continuous_b.continuousAt.comp continuousAt_snd).div hs hl).prodMk
      (continuousAt_fst.div hs hl))

end

variable {P₀ r' θ' w : ℝ} {D : ReadingPoint →L[ℝ] ℝ}

namespace ReadingBounds

variable {p : ReadingPoint} {v r : ℝ} (h : ReadingBounds P₀ p v D)

include h

theorem polarBound (he : ℓ p.1 * p.2.2 = r) :
    EdgeReading.PolarBound (P₀ * r) (r * D (0, 0, 1)) (readingB p v D) := by
  have hs := h.support
  rw [he, semicircleSupport, max_comm, sqrt_le_iff] at hs
  exact hs.2

theorem rate_le (hP : 0 ≤ P₀) (he : ℓ p.1 * p.2.2 = r) (hr : 0 < r)
    (hθ' : 0 ≤ θ') (hw : w ≤ 1) :
    D (0, 0, 1) * r' + (readingB p v D + (w - 1) * D (0, 1, 0)) * θ' ≤
      P₀ * √(r' ^ 2 + (r * θ') ^ 2) := by
  have hB : readingB p v D + (w - 1) * D (0, 1, 0) ≤ readingB p v D :=
    add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) h.label.1)
  refine (add_le_add_right (mul_le_mul_of_nonneg_right hB hθ') _).trans ?_
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    _ = r * D (0, 0, 1) * r' + readingB p v D * r * θ' := by ring
    _ ≤ P₀ * r * √(r' ^ 2 + (r * θ') ^ 2) :=
      (h.polarBound he).rate_le (mul_nonneg hP hr.le) (mul_nonneg hr.le hθ')
    _ = _ := by ring

end ReadingBounds

variable {T} {s : Set ℝ} {x : ℝ} {r θ : ℝ → ℝ} {g : ReadingPoint → ℝ}

theorem hasDerivWithinAt_transitPoint (hθ : θ x ∈ Ioo 0 π)
    (hdr : HasDerivWithinAt r r' s x) (hdθ : HasDerivWithinAt θ θ' s x)
    (hdb : HasDerivWithinAt (fun y => T.b (θ y)) (w * θ') s x) :
    let p := transitPoint T (r x) (θ x)
    HasDerivWithinAt (fun y => transitPoint T (r y) (θ y))
      (deriv tInv (θ x) * θ', (w - p.2.1 * cos (θ x)) / sin (θ x) * θ',
        (r' - p.2.2 * cos (θ x) * θ') / sin (θ x)) s x := by
  have hl := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have ht := (hasDerivAt_tInv hθ).differentiableAt.hasDerivAt.comp_hasDerivWithinAt x hdθ
  have hk := EdgeReading.hasDerivWithinAt_labelSlope hl hdθ hdb
  refine ht.prodMk (hk.prodMk ((hdr.fun_div hdθ.sin hl).congr_deriv ?_))
  dsimp only [transitPoint]
  field_simp

private theorem apply_velocity (D : ReadingPoint →L[ℝ] ℝ) (a b c : ℝ) :
    D (a, b, c) = a * D (1, 0, 0) + b * D (0, 1, 0) + c * D (0, 0, 1) := by
  have hv : (a, b, c) = a • ((1, 0, 0) : ReadingPoint) +
      b • ((0, 1, 0) : ReadingPoint) + c • ((0, 0, 1) : ReadingPoint) := by
    ext <;> simp
  simp only [hv, map_add, map_smul, smul_eq_mul]

theorem hasDerivWithinAt_radialFormula (hθ : θ x ∈ Ioo 0 π)
    (hdr : HasDerivWithinAt r r' s x) (hdθ : HasDerivWithinAt θ θ' s x)
    (hdb : HasDerivWithinAt (fun y => T.b (θ y)) (w * θ') s x)
    (hg : HasFDerivAt g D (transitPoint T (r x) (θ x))) :
    let p := transitPoint T (r x) (θ x)
    HasDerivWithinAt (fun y => radialFormula T g (r y) (θ y))
      (D (0, 0, 1) * r' + (readingB p (g p) D + (w - 1) * D (0, 1, 0)) * θ') s x := by
  have hp := hasDerivWithinAt_transitPoint hθ hdr hdθ hdb
  refine (hdθ.sin.fun_mul (hg.comp_hasDerivWithinAt_of_eq x hp rfl)).congr_deriv ?_
  dsimp only [Function.comp_apply, readingB, transitPoint]
  rw [apply_velocity, c₀_tInv (Ioo_subset_Icc_self hθ), ← sin_mul_deriv_tInv hθ]
  have hl := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  field_simp
  ring

theorem exists_rightDeriv_radialFormula_le (hP : 0 ≤ P₀) (hθ : θ x ∈ Ioo 0 π)
    (hr : 0 < r x) (hθ' : 0 ≤ θ') (hdr : HasDerivWithinAt r r' (Ici x) x)
    (hdθ : HasDerivWithinAt θ θ' (Ici x) x)
    (hg : HasFDerivAt g D (transitPoint T (r x) (θ x)))
    (hb : ReadingBounds P₀ (transitPoint T (r x) (θ x)) (g (transitPoint T (r x) (θ x))) D) :
    ∃ d ≤ P₀ * √(r' ^ 2 + (r x * θ') ^ 2),
      HasDerivWithinAt (fun y => radialFormula T g (r y) (θ y)) d (Ici x) x := by
  obtain ⟨w, hw, hbw⟩ := T.exists_rightDeriv_b (θ x)
  have hdb := T.hasDerivWithinAt_b_comp hbw hdθ hθ'
  exact ⟨_, hb.rate_le hP (ℓ_mul_transitPoint T hθ) hr hθ' hw.2,
    hasDerivWithinAt_radialFormula hθ hdr hdθ hdb hg⟩

end DelaunayDirect.WeakPrice.UnitPolygon
