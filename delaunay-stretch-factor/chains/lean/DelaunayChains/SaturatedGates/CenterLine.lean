module

public import DelaunayChains.SaturatedGates.Reflection
public import DelaunayChains.SaturatedGates.RotationDistance
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Side
open scoped ComplexConjugate Real

variable {α : Type*} {l : Filter α} {u v c : Pt}

def centerAngle (u v : Pt) : ℝ := (complexCoord (v - u)).arg

theorem centerAngle_mem (hx : x u < x v) :
    centerAngle u v ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  apply abs_lt.mp
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl (by
    rw [complexCoord_re]
    exact sub_pos.mpr hx))

theorem tan_centerAngle (u v : Pt) :
    Real.tan (centerAngle u v) = (y v - y u) / (x v - x u) := by
  rw [centerAngle, Complex.tan_arg, complexCoord_im, complexCoord_re]
  rfl

theorem tendsto_centerAngle {U V : α → Pt} (hu : Tendsto U l (𝓝 u)) (hv : Tendsto V l (𝓝 v))
    (hx : x u < x v) :
    Tendsto (fun t => centerAngle (U t) (V t)) l (𝓝 (centerAngle u v)) := by
  have hs : complexCoord (v - u) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rw [complexCoord_re]
    exact .inl (sub_pos.mpr hx)
  exact (Complex.continuousAt_arg hs).tendsto.comp
    ((complexCoord.continuous.tendsto _).comp (hv.sub hu))

theorem exp_centerAngle (u v : Pt) :
    Circle.exp (centerAngle u v) = (terminalRotation u v)⁻¹ := by
  rcases eq_or_ne u v with rfl | h
  · have ht : terminalRotation u u = 1 := Circle.ext (by simp [terminalRotation])
    simp [centerAngle, ht]
  have he := Circle.exp_arg (terminalRotation u v)⁻¹
  rw [Circle.coe_inv_eq_conj, terminalRotation_eq h, map_div₀, Complex.conj_conj,
    Complex.conj_ofReal, Complex.arg_div_ofReal _ (dist_pos.mpr h)] at he
  exact he

def centerReflect (u v p : Pt) : Pt :=
  (realign 0 u v).symm (reflectPoint (realign 0 u v p))

theorem centerReflect_inv (u v : Pt) : Function.Involutive (centerReflect u v) := by
  intro p
  rw [centerReflect, centerReflect, AffineIsometryEquiv.apply_symm_apply, reflectPoint_inv _,
    AffineIsometryEquiv.symm_apply_apply]

theorem centerReflect_fixed (hc : c = u ∨ c = v) : centerReflect u v c = c := by
  apply (realign 0 u v).injective
  rw [centerReflect, AffineIsometryEquiv.apply_symm_apply]
  rcases hc with rfl | rfl <;> apply PiLp.ext <;>
    simp [Fin.forall_fin_two, reflectPoint, x, y]

theorem dist_centerReflect (u v p q : Pt) :
    dist (centerReflect u v p) (centerReflect u v q) = dist p q := by
  simp only [centerReflect, AffineIsometryEquiv.dist_map, dist_reflectPoint]

theorem centerReflect_mem_circle {O : Disk} (hc : O.center = u ∨ O.center = v) (p : Pt) :
    centerReflect u v p ∈ O.circle ↔ p ∈ O.circle := by
  rw [Disk.mem_circle, Disk.mem_circle, ← dist_centerReflect u v p O.center, centerReflect_fixed hc]

theorem centerReflect_circlePoint (O Q : Disk) (s : Side) :
    centerReflect O.center Q.center (circlePoint O Q s) = circlePoint O Q (opposite s) := by
  simp only [centerReflect, circlePoint, AffineIsometryEquiv.apply_symm_apply]
  apply congrArg (realign 0 O.center Q.center).symm
  cases s
  · rfl
  · exact PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)

theorem complexCoord_reflectPoint (p : Pt) : complexCoord (reflectPoint p) = conj (complexCoord p) :=
  Complex.ext (by simp) (by simp)

theorem centerReflect_sub (u v p q : Pt) :
    complexCoord (centerReflect u v p - centerReflect u v q) =
      (Circle.exp (2 * centerAngle u v) : ℂ) * conj (complexCoord (p - q)) := by
  have he : complexCoord (realign 0 u v (centerReflect u v p) -
      realign 0 u v (centerReflect u v q)) =
      conj (complexCoord (realign 0 u v p - realign 0 u v q)) := by
    simp only [centerReflect, AffineIsometryEquiv.apply_symm_apply, map_sub,
      complexCoord_reflectPoint]
  rw [realign_sub, realign_sub, map_mul, ← Circle.coe_inv_eq_conj] at he
  rw [two_mul, Circle.exp_add, exp_centerAngle, Circle.coe_mul, mul_assoc, ← he,
    ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]

variable {O Q O' Q' : Disk}

theorem circlePoint_reflection (hc : c = O.center ∨ c = Q.center) :
    complexCoord (circlePoint O Q lower - c) =
      (Circle.exp (2 * centerAngle O.center Q.center) : ℂ) *
        conj (complexCoord (circlePoint O Q upper - c)) := by
  have he := centerReflect_sub O.center Q.center (circlePoint O Q upper) c
  rw [centerReflect_circlePoint, centerReflect_fixed hc] at he
  exact he

theorem circlePoint_rotate_of_upper_eq (hc : c = O.center ∨ c = Q.center)
    (hc' : c = O'.center ∨ c = Q'.center) (ha : circlePoint O' Q' upper = circlePoint O Q upper) :
    circlePoint O' Q' lower =
      rotateAt c (2 * (centerAngle O'.center Q'.center - centerAngle O.center Q.center))
        (circlePoint O Q lower) := by
  apply (sub_left_inj (a := c)).mp
  apply complexCoord.injective
  rw [rotateAt, similarityAt, add_sub_cancel_right, complexCoord.apply_symm_apply,
    circlePoint_reflection hc', circlePoint_reflection hc, ha, mul_sub, Circle.exp_sub,
    Circle.coe_div, ← mul_assoc, div_mul_cancel₀ _ (Circle.coe_ne_zero _)]

theorem Transverse.eventually_rotate_of_fixed_apex (h : Transverse O Q) {D E : α → Disk}
    (hD : DiskTendsto D l O) (hE : DiskTendsto E l Q)
    (hc : c = O.center ∨ c = Q.center) (hc' : ∀ᶠ t in l, c = (D t).center ∨ c = (E t).center)
    (ha : ∀ᶠ t in l, circlePoint O Q upper ∈ (D t).circle ∩ (E t).circle) :
    ∀ᶠ t in l, circlePoint (D t) (E t) upper = circlePoint O Q upper ∧
      circlePoint (D t) (E t) lower =
        rotateAt c (2 * (centerAngle (D t).center (E t).center - centerAngle O.center Q.center))
          (circlePoint O Q lower) := by
  filter_upwards [hc', h.eventually_eq_circlePoint hD hE upper tendsto_const_nhds ha]
    with t ht he
  exact ⟨he.symm, circlePoint_rotate_of_upper_eq hc ht he.symm⟩

end DelaunayChains.SaturatedGates
