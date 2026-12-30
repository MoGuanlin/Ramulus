module

public import DelaunayChains.LabelExtension.NumericAux
public import DelaunayChains.LabelExtension.RunCoordinates
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set
open scoped InnerProductSpace

theorem inner_coordinates (z v : Pt) : ⟪z, v⟫_ℝ = x z * x v + y z * y v := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, x, y, mul_comm]

theorem inner_conjPt (z v : Pt) : ⟪z, conjPt v⟫_ℝ = x z * x v - y z * y v := by
  rw [inner_coordinates, x_conjPt, y_conjPt, mul_neg, sub_eq_add_neg]

theorem inner_conjPt_comm (z v : Pt) : ⟪z, conjPt v⟫_ℝ = ⟪v, conjPt z⟫_ℝ := by
  rw [real_inner_comm, ← conjPt.inner_map_map, conjPt_conjPt]

theorem concaveOn_normal_inner {a b : ℝ} {v : Pt}
    (hpos : ∀ θ ∈ Icc a b, 0 < ⟪normal θ, v⟫_ℝ) :
    ConcaveOn ℝ (Icc a b) (fun θ => ⟪normal θ, v⟫_ℝ) := by
  have hd (θ : ℝ) : HasDerivAt (fun t => ⟪normal t, v⟫_ℝ) ⟪tangent θ, v⟫_ℝ θ := by
    simp only [inner_coordinates]
    exact ((hasDerivAt_cos θ).mul_const (x v)).add ((hasDerivAt_sin θ).mul_const (y v))
  have hdd (θ : ℝ) : HasDerivAt (fun t => ⟪tangent t, v⟫_ℝ) (-⟪normal θ, v⟫_ℝ) θ := by
    simp only [inner_coordinates, neg_add, ← neg_mul]
    exact ((hasDerivAt_sin θ).neg.mul_const (x v)).add ((hasDerivAt_cos θ).mul_const (y v))
  exact concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun t => ⟪tangent t, v⟫_ℝ)
    (f'' := fun t => -⟪normal t, v⟫_ℝ) (convex_Icc ..)
    (fun θ _ => (hd θ).continuousAt.continuousWithinAt)
    (fun θ _ => (hd θ).hasDerivWithinAt) (fun θ _ => (hdd θ).hasDerivWithinAt)
    (fun θ hθ => neg_nonpos.mpr (hpos θ (interior_subset hθ)).le)

namespace PeriodTipBounds

variable {τ : Pt} (h : PeriodTipBounds τ)
include h

theorem x_pos : 0 < x τ := lt_trans (by norm_num) h.abscissa.1

theorem y_pos : 0 < y τ := lt_trans (by norm_num) h.ordinate.1

theorem norm_bounds : 10022 / 10000 < ‖τ‖ ∧ ‖τ‖ < 10025 / 10000 := by
  have hsq : ‖τ‖ ^ 2 = x τ ^ 2 + y τ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_coordinates, sq, sq]
  constructor
  · rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), hsq]
    exact lt_trans (by norm_num) (add_lt_add
      ((sq_lt_sq₀ (by norm_num) h.x_pos.le).mpr h.abscissa.1)
      ((sq_lt_sq₀ (by norm_num) h.y_pos.le).mpr h.ordinate.1))
  · rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), hsq]
    exact (add_lt_add ((sq_lt_sq₀ h.x_pos.le (by norm_num)).mpr h.abscissa.2)
      ((sq_lt_sq₀ h.y_pos.le (by norm_num)).mpr h.ordinate.2)).trans (by norm_num)

theorem inner_self_conj_lt : ⟪τ, conjPt τ⟫_ℝ < 74 / 100 := by
  rw [inner_conjPt, ← sq, ← sq]
  exact (sub_lt_sub ((sq_lt_sq₀ h.x_pos.le (by norm_num)).mpr h.abscissa.2)
    ((sq_lt_sq₀ (by norm_num) h.y_pos.le).mpr h.ordinate.1)).trans (by norm_num)

theorem inner_lower {z : Pt} {a b : ℝ} (hx : a < x z) (hy : y z < b)
    (ha : 0 < a) (hb : 0 < b) :
    a * (9337 / 10000) - b * (3644 / 10000) < ⟪z, conjPt τ⟫_ℝ := by
  rw [inner_conjPt]
  exact sub_lt_sub (mul_lt_mul_of_pos hx h.abscissa.1 ha h.x_pos)
    (mul_lt_mul_of_pos' hy h.ordinate.2 h.y_pos hb)

end PeriodTipBounds

end DelaunayChains.LabelExtension
