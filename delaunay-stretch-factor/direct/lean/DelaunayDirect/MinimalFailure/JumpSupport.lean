import DelaunayDirect.MinimalFailure.ApexReduction
import DelaunayDirect.MinimalFailure.ScaledWords
import DelaunayDirect.MinimalFailure.Rescaling
import DelaunayDirect.MinimalFailure.CompactWords
import DelaunayDirect.MinimalFailure.ZeroWidth
import DelaunayDirect.MinimalFailure.NormalizedExcess
import DelaunayDirect.MinimalFailure.Projection
import DelaunayDirect.MinimalFailure.Rotation
import DelaunayDirect.MinimalFailure.Heights
import DelaunayDirect.MinimalFailure.Variations
import DelaunayDirect.MinimalFailure.LocalFeasibility
import DelaunayDirect.MinimalFailure.DirectionDerivatives
import DelaunayDirect.MinimalFailure.IncrementVariation
import DelaunayDirect.MinimalFailure.SuffixPrices
import DelaunayDirect.MinimalFailure.AngleVariation
import DelaunayDirect.MinimalFailure.FaceMoments
import DelaunayDirect.MinimalFailure.FaceDifferential
import DelaunayDirect.MinimalFailure.TightGuard
import DelaunayDirect.MinimalFailure.FaceInterpolation
import DelaunayDirect.MinimalFailure.TightResidual
import DelaunayDirect.MinimalFailure.JumpPropagation
import DelaunayDirect.MinimalFailure.JumpPolar
import DelaunayDirect.MinimalFailure.JumpReconstruction
import DelaunayDirect.MinimalFailure.JumpGroups
import DelaunayDirect.MinimalFailure.JumpLabels
import DelaunayDirect.MinimalFailure.JumpFeasibility
import DelaunayDirect.MinimalFailure.JumpResiduals

namespace DelaunayDirect.MinimalFailure
open Real Scaled Coordinates
noncomputable section

namespace JumpPropagation

variable {p : List Bool}

theorem dot_le_radius (t : ℝ) (d : Triple) :
    sin t * d.1 + cos t * d.2.1 ≤ radius d := by
  apply Real.le_sqrt_of_sq_le
  refine (le_add_of_nonneg_right (sq_nonneg (cos t * d.1 - sin t * d.2.1))).trans_eq ?_
  linear_combination (d.1 ^ 2 + d.2.1 ^ 2) * sin_sq_add_cos_sq t

theorem radius_deriv {w : ℝ} (hw : 0 < w) (t a b : ℝ) :
    HasDerivAt (fun τ => √((w * sin t + τ * a) ^ 2 + (w * cos t + τ * b) ^ 2))
      (sin t * a + cos t * b) 0 := by
  have hs : (w * sin t) ^ 2 + (w * cos t) ^ 2 = w ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]
  have hx := (hasDerivAt_mul_const (x := (0 : ℝ)) a).const_add (w * sin t)
  have hy := (hasDerivAt_mul_const (x := (0 : ℝ)) b).const_add (w * cos t)
  apply (((hx.fun_pow 2).fun_add (hy.fun_pow 2)).sqrt ?_).congr_deriv
  · norm_num [hs, Real.sqrt_sq hw.le]
    field_simp
  · simpa only [zero_mul, add_zero, hs] using pow_ne_zero 2 hw.ne'

def weightDiff (u : Row p) (i : Fin (p.length + 1)) : Xi p →ₗ[ℝ] ℝ :=
  sin (u i).2.2.1 • (LinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (propagate u i) +
    cos (u i).2.2.1 • ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (propagate u i)

theorem weightDiff_apply (u : Row p) (i : Fin (p.length + 1)) (v : Xi p) :
    weightDiff u i v = sin (u i).2.2.1 * (propagate u i v).1 +
      cos (u i).2.2.1 * (propagate u i v).2.1 := rfl

theorem weightDiff_le (u : Row p) (i : Fin (p.length + 1)) (ξ : Xi p) :
    weightDiff u i ξ ≤ (recover u ξ i).1 :=
  dot_le_radius (u i).2.2.1 (propagate u i ξ)

theorem linear_deriv (L : Xi p →ₗ[ℝ] ℝ) (ξ v : Xi p) :
    HasDerivAt (fun τ : ℝ => L (ξ + τ • v)) (L v) 0 := by
  simp only [map_add, map_smul, smul_eq_mul]
  exact (hasDerivAt_mul_const _).const_add _

def decreaseDiff (u : Row p) (g : FaceGroup u) : Xi p →ₗ[ℝ] ℝ :=
  ∑ i ∈ groupFaces u g, decrease u i • weightDiff u i.castSucc

def residualDiff (u : Row p) (g : FaceGroup u) : Xi p →ₗ[ℝ] ℝ :=
  (∑ i ∈ groupFaces u g, (Variations.base p u).inc i • weightDiff u i.castSucc) + boundary u g

def branchDiff (V : ℝ) (u : Row p) (η : FaceGroup u → Bool) : Xi p →ₗ[ℝ] ℝ :=
  (∑ g, (decreaseDiff u g + branchSign (η g) • residualDiff u g)) - V • directionSum u sin

theorem branchDiff_apply (V : ℝ) (u : Row p) (η : FaceGroup u → Bool) (v : Xi p) :
    branchDiff V u η v =
      (∑ g, (decreaseDiff u g v + branchSign (η g) * residualDiff u g v)) -
        V * directionSum u sin v := by
  simp only [branchDiff, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]

theorem branchDiff_faces (V : ℝ) (u : Row p) (η : FaceGroup u → Bool) (v : Xi p) :
    branchDiff V u η v = (∑ g, ((∑ i ∈ groupFaces u g,
      (decrease u i + branchSign (η g) * (Variations.base p u).inc i) * weightDiff u i.castSucc v) +
        branchSign (η g) * boundary u g v)) - V * directionSum u sin v := by
  rw [branchDiff_apply]
  simp only [decreaseDiff, residualDiff, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum, add_assoc]

end JumpPropagation

open JumpPropagation
namespace ProjectedMaximum

variable {V : ℝ} {p : List Bool} {u : Row p}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem weightDiff_base (i : Fin (p.length + 1)) :
    weightDiff u i (base u) = (u i).1 := by
  rw [weightDiff_apply, h.propagate_base]
  simp only [x, y, decode]
  linear_combination (u i).1 * sin_sq_add_cos_sq (u i).2.2.1

theorem weight_deriv (i : Fin (p.length + 1)) (v : Xi p) :
    HasDerivAt (fun τ : ℝ => (recover u (base u + τ • v) i).1) (weightDiff u i v) 0 := by
  simp only [weightDiff_apply, recover, polar, radius, map_add, map_smul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    h.propagate_base, x, y, decode]
  exact radius_deriv (h.cut_weight_pos i) _ _ _

theorem residual_deriv (g : FaceGroup u) (v : Xi p) :
    HasDerivAt (fun τ : ℝ => groupResidual u g (base u + τ • v)) (residualDiff u g v) 0 := by
  simp only [groupResidual, weightedInc, residualDiff, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  refine HasDerivAt.fun_add (HasDerivAt.fun_sum fun i _ => ?_) (linear_deriv _ _ _)
  rw [mul_comm]
  exact (h.weight_deriv i.castSucc v).mul_const _

theorem decrease_deriv (g : FaceGroup u) (v : Xi p) :
    HasDerivAt (fun τ : ℝ => groupDecrease u g (base u + τ • v)) (decreaseDiff u g v) 0 := by
  simp only [groupDecrease, decreaseDiff, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (h.weight_deriv i.castSucc v).const_mul _

theorem branch_deriv (η : FaceGroup u → Bool) (v : Xi p) :
    HasDerivAt (fun τ : ℝ => branch V u η (base u + τ • v)) (branchDiff V u η v) 0 := by
  simp only [branch_eq, branchDiff_apply]
  exact (HasDerivAt.fun_sum fun g _ =>
    (h.decrease_deriv g v).fun_add ((h.residual_deriv g v).const_mul _)).fun_sub
      ((linear_deriv _ _ _).const_mul V)

theorem branch_coeff_nonneg {i : Fin p.length} (hi : p[i] = true) (s : Bool) :
    0 ≤ decrease u i + branchSign s * (Variations.base p u).inc i := by
  have hg : |(Variations.base p u).inc i| ≤ decrease u i := h.base_allowed.guard i hi
  obtain ⟨ha, hb⟩ := abs_le.mp hg
  cases s <;> simp only [branchSign, Bool.false_eq_true, ite_false, ite_true, neg_one_mul,
    one_mul] <;> linarith only [ha, hb]

theorem branchDiff_le (η : FaceGroup u → Bool) (ξ : Xi p) :
    branchDiff V u η ξ ≤ branch V u η ξ := by
  rw [branchDiff_faces, branch]
  refine sub_le_sub (Finset.sum_le_sum fun g _ => add_le_add
    (Finset.sum_le_sum fun i hi => ?_) le_rfl) le_rfl
  exact mul_le_mul_of_nonneg_left (weightDiff_le u _ ξ)
    (h.branch_coeff_nonneg (mem_groupFaces.mp hi).1 _)

theorem branch_tangent (η : FaceGroup u → Bool) (v : Xi p) (τ : ℝ) :
    branch V u η (base u) + τ * deriv (fun t : ℝ => branch V u η (base u + t • v)) 0 ≤
      branch V u η (base u + τ • v) := by
  have eq : branchDiff V u η (base u) = branch V u η (base u) := by
    simp only [branchDiff_faces, branch, h.weightDiff_base, h.recover_base]
  rw [(h.branch_deriv η v).deriv, ← eq, ← smul_eq_mul, ← map_smul, ← map_add]
  exact h.branchDiff_le η _

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
