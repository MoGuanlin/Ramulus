module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.Parameters
public import DelaunayDirect.EdgeReading.Boundary
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set Filter
open scoped NNReal Topology

variable {θ : ℝ}

theorem strictMonoOn_tInv : StrictMonoOn tInv (Icc 0 π) :=
  Function.strictMonoOn_of_rightInvOn_of_mapsTo strictMonoOn_φ
    (fun _ h => (tInv_spec h).2) (fun _ h => (tInv_spec h).1)

theorem ℓ_tInv (hθ : θ ∈ Icc 0 π) : ℓ (tInv θ) = sin θ := by
  rw [← sin_φ, (tInv_spec hθ).2]

theorem c₀_tInv (hθ : θ ∈ Icc 0 π) : c₀ (tInv θ) = cos θ := by
  rw [← cos_φ, (tInv_spec hθ).2]

theorem hasDerivAt_tInv (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt tInv (lam (tInv θ) / 2) θ := by
  have hm : θ / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨(neg_neg_of_pos pi_div_two_pos).trans (half_pos hθ.1), div_lt_div_of_pos_right hθ.2 zero_lt_two⟩
  have ht : HasDerivAt (fun x => tan (x / 2)) ((1 + tan (θ / 2) ^ 2) / 2) θ := by
    refine ((hasDerivAt_tan_of_mem_Ioo hm).comp θ
      ((hasDerivAt_id' θ).div_const 2)).congr_deriv ?_
    rw [one_div, ← inv_one_add_tan_sq (cos_pos_of_mem_Ioo hm).ne', inv_inv]
    ring
  have hp := add_pos zero_lt_one (tan_pos_of_pos_of_lt_pi_div_two (half_pos hθ.1) hm.2)
  refine ((ht.fun_div (ht.const_add 1) hp.ne').congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [gt_mem_nhds hθ.2] with x hx
    exact ite_eq_right (ne_of_lt hx)
  · rw [lam, tInv, ite_eq_right hθ.2.ne]
    field_simp
    ring

theorem sin_mul_deriv_tInv (hθ : θ ∈ Ioo 0 π) :
    sin θ * deriv tInv θ = w₀ (tInv θ) := by
  rw [(hasDerivAt_tInv hθ).deriv, ← ℓ_tInv (Ioo_subset_Icc_self hθ), ℓ]
  have := lam_pos (tInv θ)
  field_simp

theorem continuousOn_tInv : ContinuousOn tInv (Ioo 0 π) :=
  fun _ hθ => (hasDerivAt_tInv hθ).continuousAt.continuousWithinAt

abbrev ReadingPoint := ℝ × ℝ × ℝ

def readingBox : Set ReadingPoint := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1

def readingAt (f : ℝ → ℝ → ℝ → ℝ) (p : ReadingPoint) : ℝ := f p.1 p.2.1 p.2.2

def semicircleSupport (u v : ℝ) : ℝ := √(u ^ 2 + (max v 0) ^ 2)

def readingB (p : ReadingPoint) (v : ℝ) (D : ReadingPoint →L[ℝ] ℝ) : ℝ :=
  w₀ p.1 * D (1, 0, 0) +
    c₀ p.1 * (v - p.2.1 * D (0, 1, 0) - p.2.2 * D (0, 0, 1)) + D (0, 1, 0)

structure ReadingBounds (P₀ : ℝ) (p : ReadingPoint) (v : ℝ)
    (D : ReadingPoint →L[ℝ] ℝ) : Prop where
  label : D (0, 1, 0) ∈ Icc 0 1
  support : semicircleSupport (ℓ p.1 * p.2.2 * D (0, 0, 1)) (readingB p v D) ≤
    P₀ * (ℓ p.1 * p.2.2)

structure IsReadingPiece (P₀ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (K : Set ReadingPoint) : Prop where
  closed : IsClosed K
  formula : ∀ p ∈ K, ∃ (g : ReadingPoint → ℝ) (D : ReadingPoint →L[ℝ] ℝ),
    g =ᶠ[𝓝[K] p] readingAt f ∧ HasFDerivAt g D p ∧
    (p.2.2 ∈ Ioo 0 1 → ReadingBounds P₀ p (readingAt f p) D)

structure IsReconstructedReading (P₀ : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop where
  lipschitz : ∃ C : ℝ≥0, LipschitzOnWith C (readingAt f) readingBox
  endpoints : ∀ ⦃t k⦄, t ∈ Icc 0 1 → k ∈ Icc (-1) 1 → f t k 0 = 0 ∧ f t k 1 = k
  reverse : ∀ ⦃t k z⦄, t ∈ Icc 0 1 → k ∈ Icc (-1) 1 → z ∈ Icc 0 1 →
    f t k z = k + f t (-k) (1 - z)
  mono_t : ∀ ⦃k z⦄, k ∈ Icc (-1) 1 → z ∈ Icc 0 1 → MonotoneOn (fun t => f t k z) (Icc 0 1)
  cover : ∃ (n : ℕ) (K : Fin n → Set ReadingPoint),
    (∀ i, IsReadingPiece P₀ f (K i)) ∧ readingBox = ⋃ i, K i

def HasReconstructedReadings (V : ℝ) : Prop :=
  ∀ b' : ℕ, 32 ≤ b' → ∃ f, IsReconstructedReading (V + 3 * ε b') f

def angleProfile (f : ℝ → ℝ → ℝ → ℝ) : EdgeReading.Profile :=
  fun θ k z => f (tInv θ) k z

namespace IsReconstructedReading

variable {P₀ : ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hf : IsReconstructedReading P₀ f)

include hf

theorem exists_frequent_formula {ι : Type*} {l : Filter ι} {u : ι → ReadingPoint}
    {p : ReadingPoint} (hu : Tendsto u l (𝓝 p)) (hm : ∃ᶠ i in l, u i ∈ readingBox)
    (hz : p.2.2 ∈ Ioo 0 1) :
    ∃ (g : ReadingPoint → ℝ) (D : ReadingPoint →L[ℝ] ℝ),
      g p = readingAt f p ∧ (∃ᶠ i in l, g (u i) = readingAt f (u i)) ∧
      HasFDerivAt g D p ∧ ReadingBounds P₀ p (readingAt f p) D := by
  obtain ⟨n, K, hK, hcov⟩ := hf.cover
  have h : ∃ᶠ i in l, ∃ j, u i ∈ K j := by simpa only [hcov, mem_iUnion] using hm
  obtain ⟨j, hj⟩ := frequently_exists.mp h
  have hp := (hK j).closed.mem_of_frequently_of_tendsto hj hu
  obtain ⟨g, D, he, hg, hb⟩ := (hK j).formula p hp
  refine ⟨g, D, he.eq_of_nhdsWithin hp, ?_, hg, hb hz⟩
  exact (hj.and_eventually (hu.eventually (eventually_nhdsWithin_iff.mp he))).mono
    fun _ hi => hi.2 hi.1

theorem isReading : EdgeReading.IsReading (angleProfile f) where
  left _ _ hθ hk := (hf.endpoints (tInv_spec (Ioo_subset_Icc_self hθ)).1 (abs_le.mp hk)).1
  reverse _ _ _ hθ hk hz := hf.reverse (tInv_spec (Ioo_subset_Icc_self hθ)).1 (abs_le.mp hk) hz
  mono := by
    intro k z hk hz a ha b hb hab
    have ha' := Ioo_subset_Icc_self ha
    have hb' := Ioo_subset_Icc_self hb
    exact hf.mono_t (abs_le.mp hk) hz (tInv_spec ha').1 (tInv_spec hb').1
      (strictMonoOn_tInv.monotoneOn ha' hb' hab)

theorem continuousOn_angleProfile :
    ContinuousOn (fun p : ReadingPoint => angleProfile f p.1 p.2.1 p.2.2)
      (Ioo 0 π ×ˢ Icc (-1) 1 ×ˢ Icc 0 1) := by
  obtain ⟨C, hC⟩ := hf.lipschitz
  have ht : ContinuousOn (fun p : ReadingPoint => tInv p.1)
      (Ioo 0 π ×ˢ Icc (-1) 1 ×ˢ Icc 0 1) :=
    continuousOn_tInv.comp continuousOn_fst fun _ hp => hp.1
  exact hC.continuousOn.comp (ht.prodMk continuousOn_snd)
    fun _ hp => ⟨(tInv_spec (Ioo_subset_Icc_self hp.1)).1, hp.2⟩

theorem continuousOn_radial (T : EdgeReading.NormalizedFace) :
    ContinuousOn (fun p : ℝ × ℝ => T.radial (angleProfile f) p.1 p.2) T.sector :=
  T.continuousOn_radial hf.continuousOn_angleProfile

end IsReconstructedReading

end DelaunayDirect.WeakPrice.UnitPolygon
