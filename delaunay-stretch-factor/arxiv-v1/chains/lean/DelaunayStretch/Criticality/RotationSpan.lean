module

public import DelaunayStretch.Criticality.ChainSymmetry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Real Set
open scoped ContDiff Topology

section

variable {u v : Pt} (hu : y u = 0) (hv : y v = 0)
include hu hv

theorem dist_rotateAbout_sq (Q : Pt) (t : ℝ) :
    let L := x v - x u
    let X := x Q - x u
    dist u (rotateAbout Q t v) ^ 2 =
      L ^ 2 + 2 * (L * y Q * sin t + (y Q ^ 2 - X * (L - X)) * (1 - cos t)) := by
  rw [dist_sq_coordinates, rotateAbout_apply]
  change (x u - (x Q + (cos t * (x v - x Q) + sin t * -(y v - y Q)))) ^ 2 +
    (y u - (y Q + (cos t * (y v - y Q) + sin t * (x v - x Q)))) ^ 2 = _
  rw [hu, hv]
  linear_combination ((x v - x Q) ^ 2 + y Q ^ 2) * sin_sq_add_cos_sq t

theorem hasDerivAt_dist_rotateAbout_sq (Q : Pt) (t : ℝ) :
    let L := x v - x u
    let X := x Q - x u
    HasDerivAt (fun s => dist u (rotateAbout Q s v) ^ 2)
      (2 * (L * y Q * cos t + (y Q ^ 2 - X * (L - X)) * sin t)) t := by
  intro L X
  have h₁ := (hasDerivAt_sin t).const_mul (L * y Q)
  have h₂ := ((hasDerivAt_cos t).const_sub 1).const_mul (y Q ^ 2 - X * (L - X))
  rw [neg_neg] at h₂
  exact (((h₁.fun_add h₂).const_mul 2).const_add (L ^ 2)).congr_of_eventuallyEq
    (Eventually.of_forall (dist_rotateAbout_sq hu hv Q))

theorem hasDerivAt_dist_rotateAbout_of_pos {Q : Pt} {t : ℝ}
    (ht : 0 < dist u (rotateAbout Q t v)) :
    let L := x v - x u
    let X := x Q - x u
    HasDerivAt (fun s => dist u (rotateAbout Q s v))
      ((L * y Q * cos t + (y Q ^ 2 - X * (L - X)) * sin t) / dist u (rotateAbout Q t v)) t := by
  have h := (hasDerivAt_dist_rotateAbout_sq hu hv Q t).sqrt (pow_ne_zero 2 ht.ne')
  simpa only [sqrt_sq dist_nonneg, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h

theorem dist_rotateAbout_derivatives (hx : x u < x v) (Q : Pt) :
    let L := x v - x u
    let X := x Q - x u
    let f := fun t => dist u (rotateAbout Q t v)
    HasDerivAt f (y Q) 0 ∧ HasDerivAt (deriv f) (-(X * (L - X)) / L) 0 := by
  intro L X f
  have hL : 0 < L := sub_pos.mpr hx
  have h₀ : f 0 = L := by
    apply (sq_eq_sq₀ dist_nonneg hL.le).mp
    simpa only [sin_zero, cos_zero, sub_self, mul_zero, add_zero] using
      dist_rotateAbout_sq hu hv Q 0
  have hp : 0 < f 0 := h₀.symm ▸ hL
  have hf : HasDerivAt f (y Q) 0 := by
    refine (hasDerivAt_dist_rotateAbout_of_pos hu hv hp).congr_deriv ?_
    change (L * y Q * cos 0 + (y Q ^ 2 - X * (L - X)) * sin 0) / f 0 = _
    rw [cos_zero, sin_zero, mul_one, mul_zero, add_zero, h₀, mul_div_cancel_left₀ _ hL.ne']
  refine ⟨hf, ?_⟩
  have hn := ((hasDerivAt_cos 0).const_mul (L * y Q)).fun_add
    ((hasDerivAt_sin 0).const_mul (y Q ^ 2 - X * (L - X)))
  refine ((hn.fun_div hf hp.ne').congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hp] with t ht
    exact (hasDerivAt_dist_rotateAbout_of_pos hu hv ht).deriv
  · rw [h₀, sin_zero, cos_zero]
    field_simp
    ring

end

namespace DiskChain

variable {n : ℕ} (C : DiskChain n)

def rotationSpan (Q : Pt) (t : ℝ) : ℝ :=
  dist (C.pos .source) (rotateAbout Q t (C.pos .sink))

theorem contDiffAt_rotationSpan (Q : Pt) : ContDiffAt ℝ ∞ (C.rotationSpan Q) 0 := by
  apply contDiffAt_const.dist ℝ (contDiff_rotateAbout Q (C.pos .sink)).contDiffAt
  rw [rotateAbout_zero]
  exact dist_pos.mp C.L_pos

theorem hasDerivAt_rotationSpan (Q : Pt) :
    HasDerivAt (C.rotationSpan Q) (y Q) 0 :=
  (dist_rotateAbout_derivatives C.source_axis C.sink_axis C.x_lt Q).1

theorem hasDerivAt_deriv_rotationSpan (Q : Pt) :
    let X := x Q - x (C.pos .source)
    HasDerivAt (deriv (C.rotationSpan Q)) (-(X * (C.L - X)) / C.L) 0 := by
  rw [C.L_eq]
  exact (dist_rotateAbout_derivatives C.source_axis C.sink_axis C.x_lt Q).2

theorem deriv2_rotationSpan_eq (Q : Pt) :
    deriv (deriv (C.rotationSpan Q)) 0 =
      (x Q - x (C.pos .source)) * (x Q - x (C.pos .sink)) / C.L := by
  rw [(C.hasDerivAt_deriv_rotationSpan Q).deriv, C.L_eq, sub_sub_sub_cancel_right,
    ← mul_neg, neg_sub]

theorem deriv2_rotationSpan_neg_iff (Q : Pt) :
    deriv (deriv (C.rotationSpan Q)) 0 < 0 ↔
      x Q ∈ Ioo (x (C.pos .source)) (x (C.pos .sink)) := by
  rw [C.deriv2_rotationSpan_eq, div_lt_iff₀ C.L_pos, zero_mul, sub_mul_sub_neg_iff _ C.x_lt.le]
  rfl

theorem deriv2_rotationSpan_pos_iff (Q : Pt) :
    0 < deriv (deriv (C.rotationSpan Q)) 0 ↔
      x Q < x (C.pos .source) ∨ x (C.pos .sink) < x Q := by
  rw [C.deriv2_rotationSpan_eq, div_pos_iff_of_pos_right C.L_pos,
    sub_mul_sub_pos_iff _ C.x_lt.le]

theorem deriv2_rotationSpan_center_neg (i : Fin (n + 1)) :
    deriv (deriv (C.rotationSpan (C.disk i).center)) 0 < 0 :=
  (C.deriv2_rotationSpan_neg_iff _).mpr (C.center_mem_query i)

theorem rotationSpan_overshoot {Q : Pt} (h : 0 < deriv (deriv (C.rotationSpan Q)) 0) :
    ∃ d > 0, (x Q = x (C.pos .source) - d ∨ x Q = x (C.pos .sink) + d) ∧
      deriv (deriv (C.rotationSpan Q)) 0 = d + d ^ 2 / C.L := by
  obtain ⟨d, hd, he⟩ : ∃ d > 0, x Q = x (C.pos .source) - d ∨ x Q = x (C.pos .sink) + d := by
    rcases (C.deriv2_rotationSpan_pos_iff Q).mp h with hl | hr
    · exact ⟨_, sub_pos.mpr hl, Or.inl (sub_sub_cancel _ _).symm⟩
    · exact ⟨_, sub_pos.mpr hr, Or.inr (add_sub_cancel _ _).symm⟩
  refine ⟨d, hd, he, ?_⟩
  rw [C.deriv2_rotationSpan_eq]
  have hL := C.L_pos
  field_simp
  rcases he with he | he <;> rw [C.L_eq, he] <;> ring
end DiskChain
end DelaunayStretch
