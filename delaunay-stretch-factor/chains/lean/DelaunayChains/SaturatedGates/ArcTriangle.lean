module

public import DelaunayChains.SaturatedGates.OppositeGeometry
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology
open scoped Real EuclideanGeometry

def wedgeCoord (a q : Pt) : Pt ≃ᵃⁱ[ℝ] ℂ :=
  (realign 0 a q).trans complexCoord.toAffineIsometryEquiv

theorem wedgeCoord_apply (a q p : Pt) :
    wedgeCoord a q p = (terminalRotation a q : ℂ) * complexCoord (p - a) := by
  change complexCoord (realign 0 a q p) = _
  rw [realign_apply, add_zero, complexCoord.apply_symm_apply]

@[simp] theorem wedgeCoord_apex (a q : Pt) : wedgeCoord a q a = 0 := by
  rw [wedgeCoord_apply, sub_self, map_zero, mul_zero]

@[simp] theorem wedgeCoord_fixed (a q : Pt) : wedgeCoord a q q = (dist a q : ℂ) := by
  rw [wedgeCoord_apply, terminalRotation_mul]

theorem wedgeCoord_similarityAt (a q p : Pt) (m : ℂ) :
    wedgeCoord a q (similarityAt a m p) = m * wedgeCoord a q p := by
  rw [wedgeCoord_apply, similarityAt, add_sub_cancel_right, complexCoord.apply_symm_apply,
    mul_left_comm, wedgeCoord_apply]

structure ArcTriangle where
  w : ℝ
  b : ℝ
  ω : ℝ
  w_pos : 0 < w
  b_pos : 0 < b
  ω_mem : ω ∈ Set.Ioo 0 π

namespace ArcTriangle

variable (T : ArcTriangle)

def z : ℂ := T.b * (Circle.exp (-T.ω) : ℂ)

theorem norm_z : ‖T.z‖ = T.b := by
  rw [z, norm_mul, Complex.norm_of_nonneg T.b_pos.le, Circle.norm_coe, mul_one]

theorem z_ne_zero : T.z ≠ 0 := norm_pos_iff.mp (T.norm_z.symm ▸ T.b_pos)

theorem arg_z : T.z.arg = -T.ω := by
  rw [z, Complex.arg_ofReal_mul T.b_pos]
  exact Circle.arg_exp (neg_lt_neg T.ω_mem.2) ((neg_neg_of_pos T.ω_mem.1).le.trans Real.pi_pos.le)

theorem z_im_neg : T.z.im < 0 := by
  rw [← Complex.arg_neg_iff, T.arg_z]
  exact neg_neg_of_pos T.ω_mem.1

theorem z_ne_w : T.z ≠ (T.w : ℂ) := fun he =>
  T.z_im_neg.ne ((congrArg Complex.im he).trans (Complex.ofReal_im _))

theorem coord_of_rays {a q p : Pt} {φ : ℝ} (hd : dist a q = T.w)
    (hq : complexCoord (q - a) = (T.w : ℂ) * Circle.exp φ)
    (hp : complexCoord (p - a) = (T.b : ℂ) * Circle.exp (φ - T.ω)) :
    wedgeCoord a q p = T.z := by
  have hr : (terminalRotation a q : ℂ) * Circle.exp φ = 1 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr T.w_pos.ne')
    rw [mul_one, mul_left_comm, ← hq, terminalRotation_mul, hd]
  rw [wedgeCoord_apply, hp, sub_eq_add_neg φ, Circle.exp_add, Circle.coe_mul,
    mul_left_comm, ← mul_assoc (terminalRotation a q : ℂ), hr, one_mul, z]

variable {m : ℂ}

theorem eventually_turn :
    ∀ᶠ m : ℂ in 𝓝 1, m ≠ 0 ∧ T.ω - m.arg ∈ Set.Ioo 0 π := by
  have ht : Tendsto (fun m : ℂ => T.ω - m.arg) (𝓝 1) (𝓝 T.ω) := by
    simpa only [Complex.arg_one, sub_zero] using
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.const_sub T.ω
  exact (eventually_ne_nhds one_ne_zero).and (ht (Ioo_mem_nhds T.ω_mem.1 T.ω_mem.2))

theorem arg_mul (hm : m ≠ 0) (ht : T.ω - m.arg ∈ Set.Ioo 0 π) :
    (m * T.z).arg = -(T.ω - m.arg) := by
  have he : m.arg + T.z.arg = -(T.ω - m.arg) := by
    rw [T.arg_z, neg_sub, sub_eq_add_neg]
  refine (Complex.arg_mul hm T.z_ne_zero ?_).trans he
  rw [he]
  exact ⟨neg_lt_neg ht.2, (neg_neg_of_pos ht.1).le.trans Real.pi_pos.le⟩

theorem angle_mul (hm : m ≠ 0) (ht : T.ω - m.arg ∈ Set.Ioo 0 π) :
    ∠ (m * T.z) (0 : ℂ) (T.w : ℂ) = T.ω - m.arg := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
    Complex.angle_eq_abs_arg (mul_ne_zero hm T.z_ne_zero) (Complex.ofReal_ne_zero.mpr T.w_pos.ne'),
    Complex.arg_div_ofReal _ T.w_pos, T.arg_mul hm ht, abs_neg, abs_of_pos ht.1]

theorem angle_z : ∠ T.z (0 : ℂ) (T.w : ℂ) = T.ω := by
  simpa only [one_mul, Complex.arg_one, sub_zero] using
    T.angle_mul one_ne_zero (by simpa only [Complex.arg_one, sub_zero] using T.ω_mem)

def movingArc (m : ℂ) : ℝ := arcFactor (T.ω - m.arg) * ‖m * T.z - T.w‖

@[simp] theorem movingArc_one : T.movingArc 1 = arcFactor T.ω * ‖T.z - T.w‖ := by
  rw [movingArc, Complex.arg_one, sub_zero, one_mul]

theorem movingArc_pos (hm : m ≠ 0) (ht : T.ω - m.arg ∈ Set.Ioo 0 π) :
    0 < T.movingArc m := by
  refine mul_pos (arcFactor_pos ht) (norm_pos_iff.mpr (sub_ne_zero.mpr ?_))
  intro he
  have ha := T.arg_mul hm ht
  rw [he, Complex.arg_ofReal_of_nonneg T.w_pos.le] at ha
  exact (neg_neg_of_pos ht.1).ne ha.symm

variable {a q p : Pt} (hd : dist a q = T.w) (hp : wedgeCoord a q p = T.z)
include hd hp

theorem angle_similarityAt (hm : m ≠ 0) (ht : T.ω - m.arg ∈ Set.Ioo 0 π) :
    ∠ (similarityAt a m p) a q = T.ω - m.arg := by
  have ha : ∠ (wedgeCoord a q (similarityAt a m p)) (wedgeCoord a q a) (wedgeCoord a q q) =
      ∠ (similarityAt a m p) a q :=
    (wedgeCoord a q).toAffineIsometry.angle_map _ _ _
  rw [← ha, wedgeCoord_similarityAt, wedgeCoord_apex, wedgeCoord_fixed, hd, hp, T.angle_mul hm ht]

theorem chord_similarityAt (m : ℂ) :
    dist (similarityAt a m p) q = ‖m * T.z - T.w‖ := by
  rw [← (wedgeCoord a q).dist_map, wedgeCoord_similarityAt, wedgeCoord_fixed, hd, hp, dist_eq_norm]

theorem eventually_wedgeArcLength :
    (fun m => wedgeArcLength a q (similarityAt a m p)) =ᶠ[𝓝 1] T.movingArc := by
  filter_upwards [T.eventually_turn] with m ⟨hm, ht⟩
  rw [wedgeArcLength, T.angle_similarityAt hd hp hm ht, T.chord_similarityAt hd hp, movingArc]

end ArcTriangle
end DelaunayChains.SaturatedGates
