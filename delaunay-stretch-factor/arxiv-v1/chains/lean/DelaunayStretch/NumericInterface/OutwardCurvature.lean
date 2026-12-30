module

public import DelaunayStretch.NumericInterface.OutwardStationarity
public import DelaunayStretch.NumericInterface.CentralFirst
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration
open scoped Topology

namespace Calibration

def outwardForm (U l y v ngpp wy wyy ap app : ℝ) : LinearMap.BilinForm ℝ (ℝ × ℝ) := by
  refine LinearMap.mk₂ ℝ (outwardEntry U l y v ngpp wy wyy ap app) ?_ ?_ ?_ ?_
  all_goals
    intros
    simp only [outwardEntry, angleVelocity, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring

theorem outwardForm_apply (U l y v ngpp wy wyy ap app : ℝ) (i j : ℝ × ℝ) :
    outwardForm U l y v ngpp wy wyy ap app i j = outwardEntry U l y v ngpp wy wyy ap app i j :=
  rfl

theorem outwardForm_isSymm (U l y v ngpp wy wyy ap app : ℝ) :
    (outwardForm U l y v ngpp wy wyy ap app).IsSymm := by
  refine ⟨fun i j => ?_⟩
  simp only [outwardForm_apply, outwardEntry]
  ring

theorem contact_basis_decomposition (i : ℝ × ℝ) :
    (i.1 + 2 * i.2) • ((1, 0) : ℝ × ℝ) + i.2 • ((-2, 1) : ℝ × ℝ) = i := by
  ext <;> simp
  ring

theorem ContactTest.neg {B : LinearMap.BilinForm ℝ (ℝ × ℝ)}
    (ht : ContactTest (fun i j => B i j)) (hs : B.IsSymm) {i : ℝ × ℝ} (hi : i ≠ 0) :
    B i i < 0 := by
  let e : ℝ × ℝ := (1, 0)
  let f : ℝ × ℝ := (-2, 1)
  obtain ⟨ha, hd⟩ : B e e < 0 ∧ 0 < B e e * B f f - B e f * B e f := ht
  have he : B e e * B i i =
      (B e e * (i.1 + 2 * i.2) + B e f * i.2) ^ 2 +
        (B e e * B f f - B e f * B e f) * i.2 ^ 2 := by
    have hi' : (i.1 + 2 * i.2) • e + i.2 • f = i := contact_basis_decomposition i
    conv_lhs => rw [← hi']
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hs.eq f e]
    ring
  refine neg_of_mul_pos_right ?_ ha.le
  rw [he]
  by_cases hk : i.2 = 0
  · have hh : i.1 ≠ 0 := fun h => hi (Prod.ext h hk)
    simpa only [hk, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using
      sq_pos_of_ne_zero (mul_ne_zero ha.ne hh)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hk))

end Calibration

namespace ODERootData

variable (R : ODERootData)

def AffineSmooth (l y : ℝ) : Prop :=
  l ∈ Ioo R.b_star (R.Λ 0.31) ∧ y ∈ Ioo (0 : ℝ) 1 ∧
    R.affineAngle l y ∈ Ioo (-0.31 : ℝ) 0.806

def affineHSlope (l y : ℝ) (i : ℝ × ℝ) : ℝ :=
  let z := R.affineAngle l y
  let v := opening y - z
  let ζ := angleVelocity i
  let δ := deriv opening y * i.2 - ζ
  (-deriv R.g l) * i.1 + R.U_star * i.1 * sin v - R.U_star * (1 - l) * cos v * δ +
    i.2 * R.A z + y * deriv R.A z * ζ

def affineHessian (l y : ℝ) : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  let z := R.affineAngle l y
  outwardForm R.U_star l y (opening y - z) (-deriv (deriv R.g) l)
    (deriv opening y) (deriv (deriv opening) y) (deriv R.A z) (deriv (deriv R.A) z)

theorem affineHessian_isSymm (l y : ℝ) : (R.affineHessian l y).IsSymm :=
  outwardForm_isSymm ..

def affineHLine (l y : ℝ) (i : ℝ × ℝ) (u : ℝ) : ℝ :=
  R.affineH (l + u * i.1) (y + u * i.2)

variable {R} {L Y : ℝ → ℝ} {h k u : ℝ}

theorem AffineSmooth.eventually (hs : R.AffineSmooth (L u) (Y u))
    (hL : HasDerivAt L h u) (hY : HasDerivAt Y k u) :
    ∀ᶠ t in 𝓝 u, R.AffineSmooth (L t) (Y t) :=
  (hL.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hs.1)).and
    ((hY.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hs.2.1)).and
      ((R.hasDerivAt_affineAngle hL hY).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hs.2.2)))

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R)
    {L Y : ℝ → ℝ} {h k l y u : ℝ}
include C

theorem hasDerivAt_affineH (hL : HasDerivAt L h u) (hY : HasDerivAt Y k u)
    (hs : R.AffineSmooth (L u) (Y u)) :
    HasDerivAt (fun t => R.affineH (L t) (Y t)) (R.affineHSlope (L u) (Y u) (h, k)) u := by
  have hg := (C.hasDerivAt_g_analytic
    (Ioo_subset_Ioc_self hs.1)).differentiableAt.hasDerivAt.comp u hL
  have hz := R.hasDerivAt_affineAngle hL hY
  have hw := (hasDerivAt_opening hs.2.1).differentiableAt.hasDerivAt.comp u hY
  have ha := (C.hasDerivAt_A hs.2.2).differentiableAt.hasDerivAt.comp u hz
  have hv := hw.fun_sub hz
  refine (((hg.const_sub 1).fun_sub (((hL.const_sub 1).const_mul R.U_star).fun_mul hv.sin)).fun_add
    (hY.fun_mul ha)).congr_deriv ?_
  simp only [ODERootData.affineHSlope, angleVelocity, Function.comp_apply]
  ring

theorem hasDerivAt_affineHSlope (i : ℝ × ℝ) (hL : HasDerivAt L h u) (hY : HasDerivAt Y k u)
    (hs : R.AffineSmooth (L u) (Y u)) :
    HasDerivAt (fun t => R.affineHSlope (L t) (Y t) i)
      (R.affineHessian (L u) (Y u) i (h, k)) u := by
  have hg := (C.hasDerivAt_deriv_g_analytic
    (Ioo_subset_Ioc_self hs.1)).differentiableAt.hasDerivAt.comp u hL
  have hz := R.hasDerivAt_affineAngle hL hY
  have hw := (hasDerivAt_opening hs.2.1).differentiableAt.hasDerivAt.comp u hY
  have hwp := (hasDerivAt_deriv_opening hs.2.1).differentiableAt.hasDerivAt.comp u hY
  have ha := (C.hasDerivAt_A hs.2.2).differentiableAt.hasDerivAt.comp u hz
  have hap := (C.hasDerivAt_deriv_A hs.2.2).differentiableAt.hasDerivAt.comp u hz
  have hv := hw.fun_sub hz
  have hδ := (hwp.mul_const i.2).sub_const (angleVelocity i)
  have hd := (((hL.const_sub 1).const_mul R.U_star).fun_mul hv.cos).fun_mul hδ
  have hp := (hg.fun_neg.mul_const i.1).fun_add (hv.sin.const_mul (R.U_star * i.1))
  refine (((hp.fun_sub hd).fun_add (ha.const_mul i.2)).fun_add
    ((hY.fun_mul hap).mul_const (angleVelocity i))).congr_deriv ?_
  simp only [ODERootData.affineHessian, outwardForm_apply, outwardEntry, angleVelocity,
    Function.comp_apply]
  ring

omit C in
private theorem hasDerivAt_lineCoord (a b u : ℝ) : HasDerivAt (fun t => a + t * b) b u :=
  (((hasDerivAt_id' u).mul_const b).const_add a).congr_deriv (one_mul b)

theorem hasDerivAt_affineHLine (i : ℝ × ℝ) (hs : R.AffineSmooth (l + u * i.1) (y + u * i.2)) :
    HasDerivAt (R.affineHLine l y i) (R.affineHSlope (l + u * i.1) (y + u * i.2) i) u :=
  C.hasDerivAt_affineH (hasDerivAt_lineCoord l i.1 u) (hasDerivAt_lineCoord y i.2 u) hs

theorem hasDerivAt_deriv_affineHLine (i : ℝ × ℝ)
    (hs : R.AffineSmooth (l + u * i.1) (y + u * i.2)) :
    HasDerivAt (deriv (R.affineHLine l y i))
      (R.affineHessian (l + u * i.1) (y + u * i.2) i i) u := by
  have hl := hasDerivAt_lineCoord l i.1 u
  have hy := hasDerivAt_lineCoord y i.2 u
  refine (C.hasDerivAt_affineHSlope i hl hy hs).congr_of_eventuallyEq ?_
  exact (hs.eventually hl hy).mono fun _ ht => (C.hasDerivAt_affineHLine i ht).deriv

theorem deriv_affineHLine_contact (i : ℝ × ℝ) :
    deriv (R.affineHLine R.l_star R.y_star i) 0 = 0 :=
  (C.hasDerivAt_affineH_contact (hasDerivAt_lineCoord R.l_star i.1 0)
    (hasDerivAt_lineCoord R.y_star i.2 0) (by simp) (by simp)).deriv

theorem deriv2_affineHLine_neg {i : ℝ × ℝ} (hi : i ≠ 0)
    (hs : R.AffineSmooth (l + u * i.1) (y + u * i.2))
    (ht : ContactTest (fun a b => R.affineHessian (l + u * i.1) (y + u * i.2) a b)) :
    deriv (deriv (R.affineHLine l y i)) u < 0 := by
  rw [(C.hasDerivAt_deriv_affineHLine i hs).deriv]
  exact ht.neg (R.affineHessian_isSymm _ _) hi

variable {θ w : ℝ}

theorem localAngle_eq (hθ : θ ∈ pricePhases) (w : ℝ) :
    R.localAngle θ w = R.affineAngle (R.Λ θ) (openingY w) := by
  rw [ODERootData.localAngle, ODERootData.pointLambda, ODERootData.pointLambda,
    ← C.Λ_eq (pricePhases_subset_grid hθ),
    ← C.Λ_eq (pricePhases_subset_grid R.p_mem_pricePhases)]
  rfl

theorem affineSmooth_of_localAngle (hθ : θ ∈ Ioo (-0.81 : ℝ) 0.31)
    (hw : w ∈ Ioo 0 (opening 1)) (hz : R.localAngle θ w ∈ Ioo (-0.31 : ℝ) 0.806) :
    R.AffineSmooth (R.Λ θ) (openingY w) := by
  have hp : θ ∈ pricePhases := Ioo_subset_Icc_self hθ
  rw [C.localAngle_eq hp] at hz
  exact ⟨⟨C.strictMonoOn_Λ (by norm_num [pricePhases]) hp hθ.1,
    C.strictMonoOn_Λ hp (by norm_num [pricePhases]) hθ.2⟩, openingY_mem_Ioo hw, hz⟩

theorem neg_deriv2_g_Λ (hθ : θ ∈ pricePhases) (hl : R.b_star < R.Λ θ) :
    -deriv (deriv R.g) (R.Λ θ) = R.U_star * cos θ / lamd θ (R.sigma θ) (R.Λ θ) := by
  rw [(C.eventuallyEq_g_analyticPrice hl).deriv.deriv.eq_of_nhds, C.neg_deriv2_analyticPrice_Λ hθ]

theorem localEntry_eq (hθ : θ ∈ Ioo (-0.81 : ℝ) 0.31)
    (hw : w ∈ Ioo 0 (opening 1)) (hz : R.localAngle θ w ∈ Ioo (-0.31 : ℝ) 0.806) :
    R.localEntry θ w = fun i j => R.affineHessian (R.Λ θ) (openingY w) i j := by
  have hp : θ ∈ pricePhases := Ioo_subset_Icc_self hθ
  have hs := C.affineSmooth_of_localAngle hθ hw hz
  obtain ⟨hwy, hwyy⟩ := opening_jet hw
  funext i j
  simp only [ODERootData.localEntry, ODERootData.pointLambda,
    ← C.Λ_eq (pricePhases_subset_grid hp), C.localAngle_eq hp, C.Ajet_eq hs.2.2,
    ODERootData.affineHessian, outwardForm_apply, opening_openingY (Ioo_subset_Icc_self hw),
    C.neg_deriv2_g_Λ hp hs.1.1, hwy, hwyy]

end UpperNumericCertificate
end DelaunayStretch
