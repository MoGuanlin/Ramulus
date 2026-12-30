module

public import DelaunayDirect.UpperDirect.TerminalUnitField
import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set MeasureTheory

def upperSemicircleSupport (X Y : ℝ) : ℝ := √(X ^ 2 + max Y 0 ^ 2)

variable {X Y u v B : ℝ}

theorem upperSemicircleSupport_of_nonpos (X : ℝ) (hY : Y ≤ 0) :
    upperSemicircleSupport X Y = |X| := by
  rw [upperSemicircleSupport, max_eq_right hY, zero_pow two_ne_zero, add_zero, sqrt_sq_eq_abs]

theorem dot_le_upperSemicircleSupport (X Y : ℝ) (hu : u ^ 2 + v ^ 2 = 1) (hv : 0 ≤ v) :
    u * X + v * Y ≤ upperSemicircleSupport X Y := by
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left Y 0) hv)).trans ?_
  apply le_sqrt_of_sq_le
  calc
    _ ≤ (u * max Y 0 - v * X) ^ 2 + (u * X + v * max Y 0) ^ 2 :=
      le_add_of_nonneg_left (sq_nonneg _)
    _ = _ := by rw [← sq_add_sq_mul_sq_add_sq, hu, one_mul, add_comm]

theorem isGreatest_upperSemicircle (X Y : ℝ) :
    IsGreatest {s : ℝ | ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ 0 ≤ v ∧ u * X + v * Y = s}
      (upperSemicircleSupport X Y) := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt Y 0 with hY | hY
    · rw [upperSemicircleSupport_of_nonpos X hY]
      rcases le_total 0 X with hX | hX
      · exact ⟨1, 0, by simp, le_rfl, by simp [abs_of_nonneg hX]⟩
      · exact ⟨-1, 0, by simp, le_rfl, by simp [abs_of_nonpos hX]⟩
    rw [upperSemicircleSupport, max_eq_left hY.le]
    let r := √(X ^ 2 + Y ^ 2)
    have hs := add_pos_of_nonneg_of_pos (sq_nonneg X) (sq_pos_of_pos hY)
    have hr : 0 < r := sqrt_pos.mpr hs
    have hr₂ : r ^ 2 = X ^ 2 + Y ^ 2 := sq_sqrt hs.le
    refine ⟨X / r, Y / r, ?_, (div_pos hY hr).le, ?_⟩
    · rw [div_pow, div_pow, ← add_div, hr₂, div_self hs.ne']
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hr.ne', ← sq, ← sq]
      exact (mul_self_sqrt hs.le).symm
  · rintro _ ⟨u, v, hu, hv, rfl⟩
    exact dot_le_upperSemicircleSupport X Y hu hv

theorem upperSemicircleSupport_le_iff :
    upperSemicircleSupport X Y ≤ B ↔
      ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → 0 ≤ v → u * X + v * Y ≤ B := by
  refine ⟨fun h _ _ hu hv => (dot_le_upperSemicircleSupport X Y hu hv).trans h, ?_⟩
  intro h
  obtain ⟨u, v, hu, hv, he⟩ := (isGreatest_upperSemicircle X Y).1
  exact he.ge.trans (h u v hu hv)

variable {P ε : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {a : ℝ × ℝ × ℝ}

theorem readingDirectionBound_iff_support :
    ReadingDirectionBound P ε f a ↔
      upperSemicircleSupport (readingRadius a * readingDerivZ f a) (readingAngularRate f a 1) ≤
        P * readingRadius a + ε :=
  upperSemicircleSupport_le_iff.symm

theorem readingDirectionBound_iff_sq (h : 0 ≤ P * readingRadius a + ε) :
    ReadingDirectionBound P ε f a ↔
      (readingRadius a * readingDerivZ f a) ^ 2 + max (readingAngularRate f a 1) 0 ^ 2 ≤
        (P * readingRadius a + ε) ^ 2 := by
  rw [readingDirectionBound_iff_support, upperSemicircleSupport, sqrt_le_left h]

def readingSupportResidual (P : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  max (upperSemicircleSupport (readingRadius a * readingDerivZ f a)
    (readingAngularRate f a 1) - P * readingRadius a) 0

theorem readingDirectionBound_iff_residual_le (hε : 0 ≤ ε) :
    ReadingDirectionBound P ε f a ↔ readingSupportResidual P f a ≤ ε := by
  rw [readingDirectionBound_iff_support, readingSupportResidual, max_le_iff,
    and_iff_left hε, sub_le_iff_le_add']

theorem readingDirectionBound_zero_iff_residual :
    ReadingDirectionBound P 0 f a ↔ readingSupportResidual P f a = 0 := by
  rw [readingDirectionBound_iff_residual_le le_rfl]
  exact ⟨fun h => h.antisymm (le_max_right _ _), fun h => h.le⟩

def readingOpenBox : Set (ℝ × ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1

theorem isOpen_readingOpenBox : IsOpen readingOpenBox :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem readingRadius_pos (ha : a ∈ readingOpenBox) : 0 < readingRadius a := by
  have hφ := bijOn_readingAngle.mapsTo ha.1
  exact mul_pos (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2) ha.2.2.1

def ReadingKSecantNonneg (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1,
    ∀ k' ∈ Icc (-1 : ℝ) 1, 0 ≤ slope (fun l => f t l z) k k'

theorem ReadingKSecantNonneg.monotoneOn (hk : ReadingKSecantNonneg f)
    {t z : ℝ} (ht : t ∈ Ioo 0 1) (hz : z ∈ Icc 0 1) :
    MonotoneOn (fun k => f t k z) (Icc (-1) 1) :=
  fun _ hx _ hy hxy => (slope_nonneg_iff_of_le hxy).mp (hk t ht z hz _ hx _ hy)

theorem ReadingKSecantNonneg.readingDerivK_nonneg (hk : ReadingKSecantNonneg f)
    (ha : a ∈ readingOpenBox) : 0 ≤ readingDerivK f a := by
  have hm := (hk.monotoneOn ha.1 (Ioo_subset_Icc_self ha.2.2)).mono Ioo_subset_Icc_self
  rw [readingDerivK, ← derivWithin_of_isOpen isOpen_Ioo ha.2.1]
  exact hm.derivWithin_nonneg

def ReadingSquaredBoundAE (P : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ a ∂volume.restrict readingOpenBox,
    (readingRadius a * readingDerivZ f a) ^ 2 + max (readingAngularRate f a 1) 0 ^ 2 ≤
      (P * readingRadius a) ^ 2

theorem readingSquaredBoundAE_iff_direction (hP : 1 ≤ P) :
    ReadingSquaredBoundAE P f ↔
      ∀ᵐ a ∂volume.restrict readingOpenBox, ReadingDirectionBound P 0 f a := by
  apply Filter.eventually_congr
  filter_upwards [ae_restrict_mem isOpen_readingOpenBox.measurableSet] with a ha
  have h := mul_nonneg (zero_le_one.trans hP) (readingRadius_pos ha).le
  rw [readingDirectionBound_iff_sq (add_nonneg h le_rfl), add_zero]

theorem ReadingSquaredBoundAE.tests (hs : ReadingSquaredBoundAE P f)
    (hP : 1 ≤ P) (hk : ReadingKSecantNonneg f) :
    ∀ᵐ a ∂volume.restrict readingOpenBox,
      0 ≤ readingDerivK f a ∧ ReadingDirectionBound P 0 f a := by
  filter_upwards [ae_restrict_mem isOpen_readingOpenBox.measurableSet,
    (readingSquaredBoundAE_iff_direction hP).mp hs] with a ha hd
  exact ⟨hk.readingDerivK_nonneg ha, hd⟩

end DelaunayDirect.TerminalRefinement
