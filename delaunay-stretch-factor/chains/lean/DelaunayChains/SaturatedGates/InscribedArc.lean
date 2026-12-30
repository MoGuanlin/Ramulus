module

public import DelaunayChains.SaturatedGates.ArcBranch
public import DelaunayChains.SaturatedGates.Wedge
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side
open scoped Real EuclideanGeometry

theorem chord_direction (s : ℝ) :
    (Circle.exp s : ℂ) - 1 = (2 * Real.sin (s / 2)) • (Circle.exp (π / 2 + s / 2) : ℂ) := by
  rw [add_comm (π / 2)]
  apply Complex.ext
  · rw [Complex.sub_re, Complex.one_re, Complex.smul_re, smul_eq_mul, Circle.coe_exp,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_add_pi_div_two]
    have hc := Real.cos_two_mul_eq_one_sub (s / 2)
    rw [two_mul (s / 2), add_halves] at hc
    rw [hc]
    ring
  · rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.smul_im, smul_eq_mul, Circle.coe_exp,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Real.sin_add_pi_div_two]
    simpa only [two_mul (s / 2), add_halves] using Real.sin_two_mul (s / 2)

private theorem angle_chords {z : ℂ} (hz : z ≠ 0) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t < 2 * π) :
    ∠ (z * Circle.exp s) z (z * Circle.exp t) = (t - s) / 2 := by
  have pos {u : ℝ} (h₁ : 0 < u) (h₂ : u < 2 * π) : 0 < 2 * Real.sin (u / 2) :=
    mul_pos two_pos (Real.sin_pos_of_mem_Ioo ⟨half_pos h₁, by linarith only [h₂]⟩)
  have hd := half_pos (sub_pos.mpr hst)
  have hm : (t - s) / 2 ∈ Set.Ioc (-π) (-π + 2 * π) :=
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans hd, by linarith only [hs, ht]⟩
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← mul_sub_one, ← mul_sub_one,
    Complex.angle_mul_left hz, chord_direction, chord_direction,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (pos hs (hst.trans ht)),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (pos (hs.trans hst) ht),
    InnerProductGeometry.angle_comm, Circle.coe_exp, Circle.coe_exp, Complex.angle_exp_exp,
    add_sub_add_left_eq_sub, ← sub_div, (toIocMod_eq_self _).mpr hm, abs_of_pos hd]

structure InscribedArc (O : Disk) (b : Side) (a p q : Pt) : Prop where
  apex : a ∈ O.circle
  start : p ∈ O.circle
  finish : q ∈ O.circle
  ordered : O.arcPos b p < O.arcPos b q
  avoids : O.arcPos b a ∉ Set.Icc (O.arcPos b p) (O.arcPos b q)

namespace InscribedArc

variable {O : Disk} {b : Side} {a p q : Pt}

private theorem radial_eq (ha : a ∈ O.circle) (hp : p ∈ O.circle) :
    O.radial b p = O.radial b a * Circle.exp (O.arcPos b p - O.arcPos b a) := by
  have polar (x : Pt) (hx : x ∈ O.circle) :
      (O.radius : ℂ) * Circle.exp (O.arcPos b x) = O.radial b x := by
    rw [← O.norm_radial b x hx, Circle.coe_exp, Disk.arcPos, Complex.norm_mul_exp_arg_mul_I]
  rw [← polar p hp, ← polar a ha, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
    add_comm, sub_add_cancel]

variable (h : InscribedArc O b a p q)
include h

theorem apex_notMem : a ∉ O.arcPoint b '' Set.Icc (O.arcPos b p) (O.arcPos b q) := by
  rintro ⟨u, hu, he⟩
  have hu' : u ∈ Set.Ioc (-π) π :=
    ⟨(Complex.neg_pi_lt_arg _).trans_le hu.1, hu.2.trans (Complex.arg_le_pi _)⟩
  apply h.avoids
  rwa [← he, O.arcPos_arcPoint b hu']

theorem coordinates :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 2 * π ∧ t - s = O.arcPos b q - O.arcPos b p ∧
      O.radial b p = O.radial b a * Circle.exp s ∧
      O.radial b q = O.radial b a * Circle.exp t := by
  have hp := radial_eq (b := b) h.apex h.start
  have hq := radial_eq (b := b) h.apex h.finish
  rcases lt_or_ge (O.arcPos b a) (O.arcPos b p) with ha | ha
  · refine ⟨O.arcPos b p - O.arcPos b a, O.arcPos b q - O.arcPos b a, sub_pos.mpr ha,
      sub_lt_sub_right h.ordered _, ?_, sub_sub_sub_cancel_right _ _ _, hp, hq⟩
    exact (le_abs_self _).trans_lt (Complex.abs_arg_sub_arg_lt _ _)
  · have hl : O.arcPos b q < O.arcPos b a := lt_of_not_ge fun he => h.avoids ⟨ha, he⟩
    have hu : O.arcPos b a - O.arcPos b p < 2 * π :=
      (le_abs_self _).trans_lt (Complex.abs_arg_sub_arg_lt _ _)
    refine ⟨O.arcPos b p - O.arcPos b a + 2 * π, O.arcPos b q - O.arcPos b a + 2 * π,
      by linarith only [hu], by linarith only [h.ordered], by linarith only [hl], ?_, ?_, ?_⟩
    · rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
    · rwa [Circle.exp_add_two_pi]
    · rwa [Circle.exp_add_two_pi]

theorem advance : O.arcPos b q - O.arcPos b p = 2 * ∠ p a q := by
  have hi : Isometry (O.radial b) := isometry_iff_dist_eq.mpr fun u v => by
    rw [dist_eq_norm, O.norm_radial_sub]
  have he : ∠ (O.radial b p) (O.radial b a) (O.radial b q) = ∠ p a q :=
    hi.affineIsometryOfStrictConvexSpace.angle_map p a q
  have hn : O.radial b a ≠ 0 := norm_ne_zero_iff.mp
    ((O.norm_radial b a h.apex).trans_ne O.radius_pos.ne')
  obtain ⟨s, t, hs, hst, ht, hd, hp, hq⟩ := h.coordinates
  rw [← he, hp, hq, angle_chords hn hs hst ht, hd, two_mul, add_halves]

theorem angle_mem : ∠ p a q ∈ Set.Ioo 0 π := by
  have ht : O.arcPos b q - O.arcPos b p < 2 * π :=
    (le_abs_self _).trans_lt (Complex.abs_arg_sub_arg_lt _ _)
  rw [h.advance] at ht
  exact ⟨by linarith only [h.advance, h.ordered], lt_of_mul_lt_mul_left ht two_pos.le⟩

theorem chord : dist p q = 2 * O.radius * Real.sin (∠ p a q) := by
  have hs := Real.sin_pos_of_mem_Ioo h.angle_mem
  apply (sq_eq_sq₀ dist_nonneg (mul_pos (mul_pos two_pos O.radius_pos) hs).le).mp
  have hd : ((O.radial b q).arg - (O.radial b p).arg) / 2 = ∠ p a q := by
    rw [← Disk.arcPos, ← Disk.arcPos, h.advance, mul_div_cancel_left₀ _ two_ne_zero]
  rw [dist_comm, ← O.norm_radial_sub b q p, Complex.norm_sub_sq_eq_norm_sub_norm_sq_add,
    O.norm_radial b p h.start, O.norm_radial b q h.finish, hd]
  ring

theorem length : O.radius * (O.arcPos b q - O.arcPos b p) =
    dist p q * ∠ p a q / Real.sin (∠ p a q) := by
  rw [h.advance, h.chord, eq_div_iff (Real.sin_pos_of_mem_Ioo h.angle_mem).ne']
  ring

end InscribedArc

def arcFactor (θ : ℝ) : ℝ := θ / Real.sin θ

theorem arcFactor_pos {θ : ℝ} (h : θ ∈ Set.Ioo 0 π) : 0 < arcFactor θ :=
  div_pos h.1 (Real.sin_pos_of_mem_Ioo h)

variable {n : ℕ}

def wedgeAngle (C : DiskChain n) (i : Fin (n + 1)) (s : Side) : ℝ :=
  ∠ (C.pos (tag i.castSucc (opposite s))) (C.pos (tag i.castSucc s))
    (C.pos (tag i.succ (opposite s)))

namespace Wedge

variable {C : DiskChain n} {i : Fin (n + 1)} {s : Side} (h : Wedge C i s)
include h

theorem opposite_arc :
    InscribedArc (C.disk i) (opposite s) (C.pos (tag i.castSucc s))
      (C.pos (tag i.castSucc (opposite s))) (C.pos (tag i.succ (opposite s))) := by
  have ha : (opposite s).height (C.pos (tag i.castSucc s)) < 0 := by
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h.internal.1
    rw [← hj, Fin.castSucc_succ, tag_gate]
    cases s
    · exact neg_neg_of_pos (C.straddle j).1
    · exact (C.straddle j).2
  refine ⟨C.entrance_on i s, C.entrance_on i _, C.exit_on i _, ?_, ?_⟩
  · simpa only [DiskChain.rail, mul_pos_iff_of_pos_left (C.disk i).radius_pos, sub_pos] using h.pos
  · intro hm
    have mem {p : Pt} (hp : p ∈ (C.disk i).circle) :=
      (C.disk i).arcPos_mem_iff (opposite s) (axis_width C i) hp
    have hp := (mem (C.entrance_on i _)).mpr (tag_height_nonneg C _ _)
    have hq := (mem (C.exit_on i _)).mpr (tag_height_nonneg C _ _)
    exact ha.not_ge ((mem (C.entrance_on i s)).mp (Set.Icc_subset_Icc hp.1 hq.2 hm))

theorem angle_mem : wedgeAngle C i s ∈ Set.Ioo 0 π := h.opposite_arc.angle_mem

theorem opposite_rail : C.rail i (opposite s) = arcFactor (wedgeAngle C i s) *
    dist (C.pos (tag i.castSucc (opposite s))) (C.pos (tag i.succ (opposite s))) := by
  rw [DiskChain.rail, h.opposite_arc.length, arcFactor, wedgeAngle, mul_comm (_ / _), mul_div_assoc]

end Wedge

end DelaunayChains.SaturatedGates
