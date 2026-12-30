module

public import DelaunayDirect.WordTransfer.SectionLifts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace DelaunayDirect.WordTransfer.QueryFrame

open Real

variable {F : QueryFrame} {T : Triangle} {P Q : Pt} {θ θ' r a a' : ℝ}

theorem CirclePosition.chord (hp : F.CirclePosition T P θ) (hq : F.CirclePosition T Q θ')
    (hr : (θ - θ') / 2 ∈ Set.Icc 0 π) :
    dist P Q = 2 * T.circumdisk.radius * sin ((θ - θ') / 2) := by
  have hs := sin_nonneg_of_mem_Icc hr
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (mul_pos zero_lt_two T.circumdisk.radius_pos).le hs)).mp
  rw [F.dist_sq, hp.x_eq, hq.x_eq, hp.y_eq, hq.y_eq, add_sub_add_left_eq_sub,
    sub_sub_sub_cancel_left, ← mul_sub, ← mul_sub, ← neg_sub (cos θ) (cos θ'),
    sin_sub_sin, cos_sub_cos]
  linear_combination (2 * T.circumdisk.radius * sin ((θ - θ') / 2)) ^ 2 *
    cos_sq_add_sin_sq ((θ + θ') / 2)

def labelChange (T : Triangle) (a a' : ℝ) : ℝ := (a' - a) / (2 * T.circumdisk.radius)

def deficit (T : Triangle) (r a a' : ℝ) : ℝ := r - labelChange T a a'

theorem weight_mul_labelChange (T : Triangle) (a a' : ℝ) :
    T.circumdisk.radius * labelChange T a a' = (a' - a) / 2 := by
  rw [labelChange, ← div_div, mul_div_cancel₀ _ T.circumdisk.radius_pos.ne']

theorem abs_labelChange_le {S : Finset Pt} {D : DelaunayTriangulation S} {f : S → ℝ}
    {A A' : S} (hT : T ∈ D.triangles) (hf : EdgeLabels D f)
    (ha : A.val ∈ T.vertices) (ha' : A'.val ∈ T.vertices)
    (hc : dist A.val A'.val = 2 * T.circumdisk.radius * sin r) :
    |labelChange T (f A) (f A')| ≤ sin r := by
  have hw := mul_pos zero_lt_two T.circumdisk.radius_pos
  rw [labelChange, abs_div, abs_of_pos hw, div_le_iff₀ hw, mul_comm (sin r), ← hc, abs_sub_comm]
  exact hf.on_triangle hT ha ha'

theorem deficit_nonneg (hr : 0 ≤ r) (hb : |labelChange T a a'| ≤ sin r) :
    0 ≤ deficit T r a a' :=
  sub_nonneg.mpr ((le_of_abs_le hb).trans (sin_le hr))

theorem deficit_pos (hr : 0 < r) (hb : |labelChange T a a'| ≤ sin r) :
    0 < deficit T r a a' :=
  sub_pos.mpr ((le_of_abs_le hb).trans_lt (sin_lt hr))

theorem mean_sub_mean (T : Triangle) (a b a' b' : ℝ) :
    (a' + b') / 2 - (a + b) / 2 =
      T.circumdisk.radius * (labelChange T a a' + labelChange T b b') := by
  rw [mul_add, weight_mul_labelChange, weight_mul_labelChange]
  ring

end DelaunayDirect.WordTransfer.QueryFrame
