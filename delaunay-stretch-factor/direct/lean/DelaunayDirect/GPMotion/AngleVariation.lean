module

public import DelaunayDirect.GPMotion.CyclicAngles
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry
open scoped InnerProductSpace Real

section Sites

variable {ι : Type*}

def lengthRate (p : ι → Pt) (i j : ι) : (ι → Pt) →L[ℝ] ℝ :=
  fderiv ℝ (fun q : ι → Pt => dist (q i) (q j)) p

def logLengthRate (p : ι → Pt) (i j : ι) : (ι → Pt) →L[ℝ] ℝ :=
  fderiv ℝ (fun q : ι → Pt => Real.log (dist (q i) (q j))) p

def angleRate (p : ι → Pt) (i j k : ι) : (ι → Pt) →L[ℝ] ℝ :=
  fderiv ℝ (fun q : ι → Pt => ∠ (q i) (q j) (q k)) p

theorem lengthRate_comm (p : ι → Pt) (i j : ι) :
    lengthRate p i j = lengthRate p j i := by
  unfold lengthRate
  exact congrArg (fun f => fderiv ℝ f p) (funext fun q => dist_comm (q i) (q j))

theorem logLengthRate_comm (p : ι → Pt) (i j : ι) :
    logLengthRate p i j = logLengthRate p j i := by
  unfold logLengthRate
  exact congrArg (fun f => fderiv ℝ f p)
    (funext fun q => congrArg Real.log (dist_comm (q i) (q j)))

theorem angleRate_comm (p : ι → Pt) (i j k : ι) :
    angleRate p i j k = angleRate p k j i := by
  unfold angleRate
  exact congrArg (fun f => fderiv ℝ f p) (funext fun q => angle_comm (q i) (q j) (q k))

def edgeLogLengthRate (p : ι → Pt) : Sym2 ι → (ι → Pt) →L[ℝ] ℝ :=
  Sym2.lift ⟨logLengthRate p, logLengthRate_comm p⟩

@[simp] theorem edgeLogLengthRate_mk (p : ι → Pt) (i j : ι) :
    edgeLogLengthRate p s(i, j) = logLengthRate p i j := rfl

variable [Fintype ι] {p : ι → Pt} {i j k : ι}

theorem hasFDerivAt_length (h : p i ≠ p j) :
    HasFDerivAt (fun q : ι → Pt => dist (q i) (q j)) (lengthRate p i j) p :=
  ((differentiableAt_apply i p).dist ℝ (differentiableAt_apply j p) h).hasFDerivAt

theorem lengthRate_apply (h : p i ≠ p j) (w : ι → Pt) :
    lengthRate p i j w = ⟪p j - p i, w j - w i⟫_ℝ / dist (p i) (p j) := by
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) j p).fun_sub (hasFDerivAt_apply i p)
  have hs := hd.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)))
  simp only [← dist_eq_norm, Real.sqrt_sq dist_nonneg] at hs
  rw [lengthRate_comm, lengthRate, hs.fderiv, dist_comm (p i)]
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  ring

theorem hasFDerivAt_logLength (h : p i ≠ p j) :
    HasFDerivAt (fun q : ι → Pt => Real.log (dist (q i) (q j))) (logLengthRate p i j) p :=
  ((hasFDerivAt_length h).log (dist_ne_zero.mpr h)).differentiableAt.hasFDerivAt

theorem logLengthRate_apply (h : p i ≠ p j) (w : ι → Pt) :
    logLengthRate p i j w = lengthRate p i j w / dist (p i) (p j) := by
  rw [logLengthRate, ((hasFDerivAt_length h).log (dist_ne_zero.mpr h)).fderiv,
    smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem lengthRate_eq_mul_logLengthRate (h : p i ≠ p j) (w : ι → Pt) :
    lengthRate p i j w = dist (p i) (p j) * logLengthRate p i j w := by
  rw [logLengthRate_apply h, mul_div_cancel₀ _ (dist_ne_zero.mpr h)]

theorem hasFDerivAt_angle (h : ¬Collinear ℝ ({p i, p j, p k} : Set Pt)) :
    HasFDerivAt (fun q : ι → Pt => ∠ (q i) (q j) (q k)) (angleRate p i j k) p := by
  let c (q : ι → Pt) := ⟪q i - q j, q k - q j⟫_ℝ / (‖q i - q j‖ * ‖q k - q j‖)
  have hi := sub_ne_zero.mpr (ne₁₂_of_not_collinear h)
  have hk := sub_ne_zero.mpr (ne₂₃_of_not_collinear h).symm
  have hd (a : ι) := (differentiableAt_apply (𝕜 := ℝ) a p).fun_sub (differentiableAt_apply j p)
  have hc : DifferentiableAt ℝ c p := by
    have hn := ((hd i).norm ℝ hi).fun_mul ((hd k).norm ℝ hk)
    simp only [c, div_eq_mul_inv]
    exact ((hd i).inner ℝ (hd k)).fun_mul
      (hn.fun_inv (mul_ne_zero (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hk)))
  have he (q : ι → Pt) : ∠ (q i) (q j) (q k) = Real.arccos (c q) := rfl
  have h₁ : -1 < c p := by
    rw [← Real.arccos_lt_pi, ← he]
    exact angle_lt_pi_of_not_collinear h
  have h₂ : c p < 1 := by
    rw [← Real.arccos_pos, ← he]
    exact angle_pos_of_not_collinear h
  unfold angleRate
  simp only [he]
  exact ((Real.differentiableAt_arccos.mpr ⟨h₁.ne', h₂.ne⟩).comp p hc).hasFDerivAt

theorem angleRate_cosine_law (h : ¬Collinear ℝ ({p i, p j, p k} : Set Pt)) (w : ι → Pt) :
    let a := dist (p i) (p k)
    let b := dist (p i) (p j)
    let c := dist (p k) (p j)
    let A := ∠ (p i) (p j) (p k)
    b * c * Real.sin A * angleRate p i j k w =
      a ^ 2 * logLengthRate p i k w -
      b * (b - c * Real.cos A) * logLengthRate p i j w -
      c * (c - b * Real.cos A) * logLengthRate p k j w := by
  have ha := hasFDerivAt_length (ne₁₃_of_not_collinear h)
  have hb := hasFDerivAt_length (ne₁₂_of_not_collinear h)
  have hc := hasFDerivAt_length (ne₂₃_of_not_collinear h).symm
  have hl := ha.fun_mul ha
  have hr := ((hb.fun_mul hb).fun_add (hc.fun_mul hc)).fun_sub
    (((hb.const_mul 2).fun_mul hc).fun_mul (hasFDerivAt_angle h).cos)
  have he := hl.unique (hr.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => law_cos (q i) (q j) (q k)))
  have hw := DFunLike.congr_fun he w
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    lengthRate_eq_mul_logLengthRate (ne₁₃_of_not_collinear h),
    lengthRate_eq_mul_logLengthRate (ne₁₂_of_not_collinear h),
    lengthRate_eq_mul_logLengthRate (ne₂₃_of_not_collinear h).symm] at hw
  dsimp only
  linear_combination -hw / 2

end Sites

variable {S : Finset Pt} {D : DelaunayTriangulation S} {u v z : S}
    {T U : Triangle} {b d : Pt}

def edgeAngleRate (D : DelaunayTriangulation S) (e : Sym2 S) : (S → Pt) →L[ℝ] ℝ :=
  fderiv ℝ (Sym2.lift ⟨oppositeAngleSum D, oppositeAngleSum_comm D⟩ e) Subtype.val

theorem edgeAngleRate_mk (D : DelaunayTriangulation S) (u v : S) :
    edgeAngleRate D s(u, v) = fderiv ℝ (oppositeAngleSum D u v) Subtype.val := rfl

theorem hasFDerivAt_angle_of_mem_oppositeSites (hz : z ∈ oppositeSites D u v) :
    HasFDerivAt (fun q : S → Pt => ∠ (q u) (q z) (q v))
      (angleRate Subtype.val u z v) Subtype.val := by
  obtain ⟨T, h⟩ := mem_oppositeSites.mp hz
  apply hasFDerivAt_angle
  rw [Set.insert_comm]
  exact h.noncollinear

private theorem hasFDerivAt_sum_angles (D : DelaunayTriangulation S) (u v : S) :
    HasFDerivAt (oppositeAngleSum D u v)
      (∑ z ∈ oppositeSites D u v, angleRate Subtype.val u z v) Subtype.val :=
  HasFDerivAt.fun_sum (A := fun z (q : S → Pt) => ∠ (q u) (q z) (q v))
    fun _ hz => hasFDerivAt_angle_of_mem_oppositeSites hz

theorem hasFDerivAt_oppositeAngleSum (D : DelaunayTriangulation S) (u v : S) :
    HasFDerivAt (oppositeAngleSum D u v) (edgeAngleRate D s(u, v)) Subtype.val :=
  (hasFDerivAt_sum_angles D u v).differentiableAt.hasFDerivAt

theorem edgeAngleRate_eq_sum (D : DelaunayTriangulation S) (u v : S) :
    edgeAngleRate D s(u, v) =
      ∑ z ∈ oppositeSites D u v, angleRate Subtype.val u z v :=
  (hasFDerivAt_sum_angles D u v).fderiv

theorem edgeAngleRate_apply (D : DelaunayTriangulation S) (u v : S) (w : S → Pt) :
    edgeAngleRate D s(u, v) w =
      ∑ z ∈ oppositeSites D u v, angleRate Subtype.val u z v w := by
  rw [edgeAngleRate_eq_sum, sum_apply]

theorem hasDerivAt_oppositeAngleSum (D : DelaunayTriangulation S) (u v : S)
    {q : ℝ → S → Pt} {w : S → Pt} (h₀ : q 0 = Subtype.val) (hq : HasDerivAt q w 0) :
    HasDerivAt (fun t => oppositeAngleSum D u v (q t)) (edgeAngleRate D s(u, v) w) 0 := by
  have h := hasFDerivAt_oppositeAngleSum D u v
  rw [← h₀] at h
  exact h.comp_hasDerivAt 0 hq

namespace IncidentTriangle

variable (h : IncidentTriangle D u v T b)
include h

theorem edgeAngleRate_of_boundary
    (hm : midpoint ℝ u.val v.val ∉ interior (convexHull ℝ (S : Set Pt))) :
    edgeAngleRate D s(u, v) = angleRate Subtype.val u h.thirdSite v := by
  rw [edgeAngleRate_mk, funext (h.oppositeAngleSum_of_boundary hm)]
  rfl

theorem edgeAngleRate_of_ne (k : IncidentTriangle D u v U d) (hne : T ≠ U) :
    edgeAngleRate D s(u, v) =
      angleRate Subtype.val u h.thirdSite v + angleRate Subtype.val u k.thirdSite v := by
  rw [edgeAngleRate_mk, funext (h.oppositeAngleSum_of_ne k hne)]
  exact ((hasFDerivAt_angle_of_mem_oppositeSites h.thirdSite_mem).fun_add
    (hasFDerivAt_angle_of_mem_oppositeSites k.thirdSite_mem)).fderiv

end IncidentTriangle

end DelaunayDirect.GPMotion
