module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayChains.LimitFigure

open Real Set

theorem one_sub_sq_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < 1 - s ^ 2 := by
  nlinarith [hs.1, hs.2]

def angularLength (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

theorem angularLength_nonneg (v : ℝ × ℝ) : 0 ≤ angularLength v := sqrt_nonneg _

theorem angularLength_sq (v : ℝ × ℝ) : angularLength v ^ 2 = v.1 ^ 2 + v.2 ^ 2 :=
  sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem abs_le_angularLength (v : ℝ × ℝ) :
    |v.1| ≤ angularLength v ∧ |v.2| ≤ angularLength v :=
  ⟨Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)),
    Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem angle_sq_pos {p y : ℝ × ℝ} (hne : p ≠ y) :
    0 < (y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2 := by
  by_cases h : y.1 = p.1
  · have h' : y.2 ≠ p.2 := fun e => hne (Prod.ext h e).symm
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)

theorem quadratic_lower {f : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : DifferentiableOn ℝ f (Icc 0 1)) (h0 : deriv f 0 = 0)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ deriv (deriv f) t) :
    f 0 + m / 2 ≤ f 1 := by
  have hd : DifferentiableOn ℝ (deriv f) (Icc 0 1) := fun t ht =>
    (differentiableAt_of_deriv_ne_zero (hm.trans_le (h₂ t ht)).ne').differentiableWithinAt
  have hz : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hmono : MonotoneOn (fun t => f t - m / 2 * t ^ 2) (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => deriv f t - m * t) (hf.continuousOn.sub (by fun_prop)) ?_ ?_
    · intro t ht
      have h := hf.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
      convert (h.fun_sub ((hasDerivAt_pow 2 t).const_mul (m / 2))).hasDerivWithinAt using 1
      norm_num
      ring
    · intro t ht
      have ht' := interior_subset ht
      have h := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hd.continuousOn
        (hd.mono interior_subset) (fun u hu => h₂ u (interior_subset hu)) 0 hz t ht' ht'.1
      linarith
  linarith [hmono hz (right_mem_Icc.mpr zero_le_one) zero_le_one]

theorem segment_growth {t : ℝ} {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' u) (Icc 0 1) u)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, a ≤ f' u) (ht : t ∈ Icc (0 : ℝ) 1) :
    f 0 + a * t ≤ f t := by
  have hd (u : ℝ) (hu : u ∈ interior (Icc (0 : ℝ) 1)) :=
    (hf u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)
  have h := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv (HasDerivWithinAt.continuousOn hf)
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (ha u (interior_subset hu)).trans_eq (hd u hu).deriv.symm)
    0 (left_mem_Icc.mpr zero_le_one) t ht ht.1
  rwa [sub_zero, le_sub_iff_add_le'] at h

end DelaunayChains.LimitFigure
