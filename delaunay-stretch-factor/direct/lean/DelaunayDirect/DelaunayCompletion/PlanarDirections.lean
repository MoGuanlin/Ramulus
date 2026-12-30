module

public import DelaunayDirect.DelaunayCompletion.Determinants
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Real
open scoped InnerProductSpace

def J (v : Pt) : Pt := !₂[-y v, x v]

def unitDir (α : ℝ) : Pt := !₂[cos α, sin α]

theorem J_smul (r : ℝ) (v : Pt) : J (r • v) = r • J v := by
  ext i
  fin_cases i <;> simp [J, x, y]

theorem unitDir_add (α β : ℝ) :
    unitDir (α + β) = cos β • unitDir α + sin β • J (unitDir α) := by
  ext i
  fin_cases i <;> simp [unitDir, J, x, y, cos_add, sin_add] <;> ring

theorem unitDir_sub (α β : ℝ) :
    unitDir (α - β) = cos β • unitDir α - sin β • J (unitDir α) := by
  rw [sub_eq_add_neg, unitDir_add, cos_neg, sin_neg, neg_smul, sub_eq_add_neg]

@[simp] theorem norm_unitDir (α : ℝ) : ‖unitDir α‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, unitDir, cos_sq_add_sin_sq]

theorem dist_of_sub_eq_unitDir {P Q : Pt} {r α : ℝ} (hr : 0 ≤ r)
    (hv : Q - P = r • unitDir α) : dist P Q = r := by
  rw [dist_comm, dist_eq_norm, hv, norm_smul, Real.norm_of_nonneg hr, norm_unitDir, mul_one]

theorem inner_unitDir (α β : ℝ) : ⟪unitDir α, unitDir β⟫_ℝ = cos (α - β) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, unitDir, cos_sub, mul_comm]

theorem angle_unitDir (α β : ℝ) :
    InnerProductGeometry.angle (unitDir α) (unitDir β) = arccos (cos (α - β)) := by
  simp [InnerProductGeometry.angle, inner_unitDir]

def det₂ (u v : Pt) : ℝ := x u * y v - y u * x v

theorem orient_eq_det₂ (P Q R : Pt) : orient P Q R = det₂ (Q - P) (R - P) := rfl

theorem orient_swap (P Q R : Pt) : orient P Q R = -orient P R Q := by
  unfold orient
  ring

theorem orient_cyclic (P Q R : Pt) : orient P Q R = orient Q R P := by
  unfold orient
  ring

theorem det₂_smul_left (r : ℝ) (u v : Pt) : det₂ (r • u) v = r * det₂ u v := by
  simp only [det₂, x, y, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det₂_sub_right (u v w : Pt) : det₂ u (v - w) = det₂ u v - det₂ u w := by
  simp only [det₂, x, y, PiLp.sub_apply]
  ring

theorem det₂_unitDir_smul (α β r : ℝ) :
    det₂ (unitDir α) (r • unitDir β) = r * sin (β - α) := by
  simp [det₂, x, y, unitDir, sin_sub]
  ring

end DelaunayDirect.DelaunayCompletion
