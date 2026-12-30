module

public import DelaunayChains.MaximalChain.SeparationCurvature
public import DelaunayChains.MaximalChain.SuffixRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder

theorem rotateAbout_derivatives (o p : Pt) (ω : ℝ) :
    HasTwoDerivsAt (fun t => x (rotateAbout o (ω * t) p))
      (ω * (y o - y p)) (ω ^ 2 * (x o - x p)) 0 ∧
    HasTwoDerivsAt (fun t => y (rotateAbout o (ω * t) p))
      (ω * (x p - x o)) (ω ^ 2 * (y o - y p)) 0 := by
  let R := fun t : ℝ => rotateAbout o (ω * t) p
  have h0 : R 0 = p := by simp [R]
  have hx (t : ℝ) : HasDerivAt (fun s => x (R s)) (ω * (y o - y (R t))) t := by
    have ht := (hasDerivAt_id' t).const_mul ω
    simp only [R, x_rotateAbout, y_rotateAbout]
    apply (((ht.cos.mul_const (x p - x o)).fun_sub
      (ht.sin.mul_const (y p - y o))).const_add (x o)).congr_deriv
    ring
  have hy (t : ℝ) : HasDerivAt (fun s => y (R s)) (ω * (x (R t) - x o)) t := by
    have ht := (hasDerivAt_id' t).const_mul ω
    simp only [R, x_rotateAbout, y_rotateAbout]
    apply (((ht.cos.mul_const (y p - y o)).fun_add
      (ht.sin.mul_const (x p - x o))).const_add (y o)).congr_deriv
    ring
  constructor
  · refine ⟨fun t => ω * (y o - y (R t)), .of_forall hx, by simp only [h0], ?_⟩
    apply (((hy 0).const_sub (y o)).const_mul ω).congr_deriv
    rw [h0]
    ring
  · refine ⟨fun t => ω * (x (R t) - x o), .of_forall hy, by simp only [h0], ?_⟩
    apply (((hx 0).sub_const (x o)).const_mul ω).congr_deriv
    rw [h0]
    ring

variable {n k : ℕ} {C : DiskChain n}

theorem IsNormalized.centerX_mem (hn : IsNormalized C) (i : Fin (n + 1)) :
    x (C.disk i).center ∈ Set.Ioo (0 : ℝ) 1 := by
  simpa only [Set.mem_Ioo, hn.source_x, hn.sink_x] using centerX_between C i

namespace suffixRotation

variable (C) (i : Fin (n + 1)) (hn : IsNormalized C)
include hn

theorem displacement_derivatives :
    HasTwoDerivsAt (fun t => x (displacement C i t))
      (y (C.disk i).center) (x (C.disk i).center - 1) 0 ∧
    HasTwoDerivsAt (fun t => y (displacement C i t))
      (1 - x (C.disk i).center) (y (C.disk i).center) 0 := by
  simpa [displacement, hn.source, hn.sink, x, y] using
    rotateAbout_derivatives (C.disk i).center (C.pos .sink) 1

theorem separation_derivatives :
    HasTwoDerivsAt (fun t => ‖displacement C i t‖) (y (C.disk i).center)
      (-x (C.disk i).center * (1 - x (C.disk i).center)) 0 := by
  obtain ⟨hx, hy⟩ := displacement_derivatives C i hn
  rw [show -x (C.disk i).center * (1 - x (C.disk i).center) =
    x (C.disk i).center - 1 + (1 - x (C.disk i).center) ^ 2 by ring]
  exact MaximalChain.separation_derivatives (displacement_zero C i hn) hx hy

theorem separation_curvature_neg :
    deriv (deriv (fun t => ‖displacement C i t‖)) 0 < 0 := by
  rw [(separation_derivatives C i hn).second.deriv]
  obtain ⟨hl, hr⟩ := hn.centerX_mem i
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hl) (sub_pos.mpr hr)

end suffixRotation

theorem critical_of_both_pos (i : Fin (n + 1)) (hn : IsNormalized C) (hk : n + 1 ≤ k)
    (hmax : C.P = R_n k) (hp : ∀ s, 0 < C.rail i s) :
    ∀ s, Critical C.weight (.rail i s) := by
  intro s
  by_contra hu
  obtain ⟨a, hsa⟩ := (show ∀ s : Side, ∃ a, s ≠ a by decide) s
  have hm := suffixRotation.isLocalMax_of_unused C i hn hp hk hsa hu hmax
  have hd := suffixRotation.separation_derivatives C i hn
  have hneg := suffixRotation.separation_curvature_neg C i hn
  rw [hd.second.deriv] at hneg
  have hK := R_pos (show 1 ≤ k from le_trans (Nat.succ_pos n) hk)
  have ha := HasTwoDerivsAt.affine C.P (rotationSign a * (C.disk i).radius) 0
  exact (ha.sub (hd.const_mul (R_n k))).not_isLocalMax
    (sub_pos.mpr (mul_neg_of_pos_of_neg hK hneg)) hm

end DelaunayChains.MaximalChain
