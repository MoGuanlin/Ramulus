module

public import DelaunayDirect.UpperDirect.TerminalSubdivision
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.Image
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set

def readingAngle (t : ℝ) : ℝ :=
  if t = 1 then π else 2 * arctan (t / (1 - t))

def readingParam (φ : ℝ) : ℝ :=
  sin (φ / 2) / (sin (φ / 2) + cos (φ / 2))

@[simp] theorem readingAngle_zero : readingAngle 0 = 0 := by simp [readingAngle]

@[simp] theorem readingAngle_one : readingAngle 1 = π := by simp [readingAngle]

@[simp] theorem readingParam_zero : readingParam 0 = 0 := by simp [readingParam]

@[simp] theorem readingParam_pi : readingParam π = 1 := by simp [readingParam]

variable {t φ : ℝ}

theorem readingAngle_of_lt_one (ht : t < 1) :
    readingAngle t = 2 * arctan (t / (1 - t)) :=
  ite_eq_right ht.ne

theorem strictMonoOn_readingAngle : StrictMonoOn readingAngle (Icc 0 1) := by
  intro s _ t ht h
  have hs := h.trans_le ht.2
  rw [readingAngle_of_lt_one hs]
  rcases ht.2.eq_or_lt with rfl | ht'
  · rw [readingAngle_one]
    linarith only [arctan_lt_pi_div_two (s / (1 - s))]
  rw [readingAngle_of_lt_one ht', mul_lt_mul_iff_right₀ two_pos, arctan_lt_arctan_iff,
    div_lt_div_iff₀ (sub_pos.mpr hs) (sub_pos.mpr ht')]
  linarith only [h]

private theorem half_mem (hφ : φ ∈ Ico 0 π) : φ / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le (div_nonneg hφ.1 zero_le_two),
    div_lt_div_of_pos_right hφ.2 two_pos⟩

private theorem one_le_half_sum (hφ : φ ∈ Icc 0 π) : 1 ≤ sin (φ / 2) + cos (φ / 2) := by
  have h := div_nonneg hφ.1 zero_le_two
  have hs := sin_nonneg_of_nonneg_of_le_pi h ((half_le_self hφ.1).trans hφ.2)
  have hc := cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans h, div_le_div_of_nonneg_right hφ.2 zero_le_two⟩
  apply (one_le_sq_iff₀ (add_nonneg hs hc)).mp
  linarith only [sin_sq_add_cos_sq (φ / 2), mul_nonneg hs hc]

private theorem half_sum_pos (hφ : φ ∈ Icc 0 π) : 0 < sin (φ / 2) + cos (φ / 2) :=
  zero_lt_one.trans_le (one_le_half_sum hφ)

theorem readingParam_sub {ψ : ℝ} (hφ : φ ∈ Icc 0 π) (hψ : ψ ∈ Icc 0 π) :
    readingParam ψ - readingParam φ = sin ((ψ - φ) / 2) /
      ((sin (ψ / 2) + cos (ψ / 2)) * (sin (φ / 2) + cos (φ / 2))) := by
  rw [sub_div, sin_sub, readingParam, readingParam,
    div_sub_div _ _ (half_sum_pos hψ).ne' (half_sum_pos hφ).ne',
    mul_add, add_mul, add_sub_add_left_eq_sub]

theorem strictMonoOn_readingParam : StrictMonoOn readingParam (Icc 0 π) := by
  intro φ hφ ψ hψ h
  rw [← sub_pos, readingParam_sub hφ hψ]
  refine div_pos ?_ (mul_pos (half_sum_pos hψ) (half_sum_pos hφ))
  exact sin_pos_of_pos_of_lt_pi (half_pos (sub_pos.mpr h))
    (by linarith only [hφ.1, hψ.2, pi_pos])

theorem readingParam_sub_mem {ψ : ℝ} (hφ : φ ∈ Icc 0 π) (hψ : ψ ∈ Icc 0 π) (h : φ ≤ ψ) :
    readingParam ψ - readingParam φ ∈ Icc 0 ((ψ - φ) / 2) := by
  refine ⟨sub_nonneg.mpr (strictMonoOn_readingParam.monotoneOn hφ hψ h), ?_⟩
  have hd := one_le_mul_of_one_le_of_one_le (one_le_half_sum hψ) (one_le_half_sum hφ)
  have hn := div_nonneg (sub_nonneg.mpr h) zero_le_two
  rw [readingParam_sub hφ hψ]
  exact (div_le_div_of_nonneg_right (sin_le hn) (zero_le_one.trans hd)).trans (div_le_self hn hd)

theorem readingAngle_readingParam (hφ : φ ∈ Icc 0 π) : readingAngle (readingParam φ) = φ := by
  rcases hφ.2.eq_or_lt with rfl | h
  · simp
  have ht : readingParam φ < 1 := by
    rw [← readingParam_pi]
    exact strictMonoOn_readingParam hφ (right_mem_Icc.mpr pi_pos.le) h
  have hd := (half_sum_pos hφ).ne'
  have hh := half_mem ⟨hφ.1, h⟩
  rw [readingAngle_of_lt_one ht, readingParam, one_sub_div hd, add_sub_cancel_left,
    div_div_div_cancel_right₀ hd, ← tan_eq_sin_div_cos, arctan_tan hh.1 hh.2,
    mul_div_cancel₀ _ two_ne_zero]

theorem readingParam_readingAngle (ht : t ∈ Icc 0 1) : readingParam (readingAngle t) = t := by
  have hφ : readingAngle t ∈ Icc 0 π := by
    simpa using strictMonoOn_readingAngle.monotoneOn.mapsTo_Icc ht
  have hu : readingParam (readingAngle t) ∈ Icc 0 1 := by
    simpa using strictMonoOn_readingParam.monotoneOn.mapsTo_Icc hφ
  exact strictMonoOn_readingAngle.injOn hu ht (readingAngle_readingParam hφ)

theorem invOn_readingParam : InvOn readingParam readingAngle (Icc 0 1) (Icc 0 π) :=
  ⟨fun _ ht => readingParam_readingAngle ht, fun _ hφ => readingAngle_readingParam hφ⟩

theorem mapsTo_readingParam : MapsTo readingParam (Ioo 0 π) (Ioo 0 1) := by
  simpa using strictMonoOn_readingParam.mapsTo_Ioo

theorem bijOn_readingAngle : BijOn readingAngle (Ioo 0 1) (Ioo 0 π) :=
  (invOn_readingParam.mono Ioo_subset_Icc_self Ioo_subset_Icc_self).bijOn
    (by simpa using strictMonoOn_readingAngle.mapsTo_Ioo) mapsTo_readingParam

def readSide (f : ℝ → ℝ → ℝ → ℝ) : SideReading :=
  ofNormalized (fun φ => f (readingParam φ))

variable {f : ℝ → ℝ → ℝ → ℝ}

structure ReadingLaws (f : ℝ → ℝ → ℝ → ℝ) : Prop where
  endpoints : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, f t k 0 = 0 ∧ f t k 1 = k
  reversal : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    f t k z = k + f t (-k) (1 - z)
  monotone : ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    MonotoneOn (fun t => f t k z) (Ioo 0 1)

namespace ReadingLaws

variable (hf : ReadingLaws f)
include hf

theorem endpointExact : EndpointExact (readSide f) :=
  endpointExact_ofNormalized fun _ hφ => hf.endpoints _ (mapsTo_readingParam hφ)

theorem orientationIndependent : OrientationIndependent (readSide f) :=
  orientationIndependent_ofNormalized fun _ hφ => hf.reversal _ (mapsTo_readingParam hφ)

theorem angularMonotone : AngularMonotone (readSide f) :=
  angularMonotone_ofNormalized fun k hk z hz =>
    (hf.monotone k hk z hz).comp (strictMonoOn_readingParam.monotoneOn.mono Ioo_subset_Icc_self)
      mapsTo_readingParam

variable {P U : ℝ} (hc : TriangleComparison P (readSide f)) {S : Finset Point}
include hc

theorem d_D_le (hP : 1 ≤ P) (D : LegalDelaunay S) (p q : S) :
    d_D D p q ≤ P * dist p q :=
  D.d_D_le_of_reading hf.endpointExact hf.orientationIndependent hf.angularMonotone hc hP p q

theorem mem_upperBounds_stretchSet (hP : 1 ≤ P) (K : Finset Point → Prop) :
    P ∈ upperBounds (stretchSet K) :=
  mem_upperBounds_stretchSet_iff.mpr fun D _ => hf.d_D_le hc hP D

theorem bddAbove_stretchSet (hP : 1 ≤ P) (K : Finset Point → Prop) :
    BddAbove (stretchSet K) :=
  ⟨P, hf.mem_upperBounds_stretchSet hc hP K⟩

theorem C_D_le (hP : 1 ≤ P) : C_D ≤ P :=
  DelaunayDirect.C_D_le fun D => hf.d_D_le hc hP D

end ReadingLaws

end DelaunayDirect.TerminalRefinement
