import DelaunayChains.LimitFigure.RunFlow
import DelaunayChains.LimitFigure.UnitDir

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open Complex (I)
open scoped ComplexConjugate

noncomputable section

theorem unitDir_arcsin {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    unitDir (arcsin s) = ell s + s * I := by
  rw [unitDir, Complex.exp_ofReal_mul_I, sin_arcsin (neg_one_lt_zero.trans hs.1).le hs.2.le,
    cos_arcsin]
  rfl

theorem unitDir_neg_arcsin {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    unitDir (-arcsin s) = ell s - s * I := by
  rw [← conj_unitDir, unitDir_arcsin hs]
  simp [sub_eq_add_neg]

structure PlanarRun where
  t : ℝ → ℝ
  h : ℝ → ℝ
  A : ℝ → ℂ
  FA : ℝ → ℝ

namespace PlanarRun

variable (R : PlanarRun) (x : ℝ)

def alpha : ℝ := x + arcsin (R.t x)
def beta : ℝ := x - arcsin (R.t x)
def radius : ℝ := R.h x / R.t x
def v : ℝ := runSpeed (R.h x) (R.t x)
def vPlus : ℝ := R.radius x * (1 / ell (R.t x) + 1)

def Y : ℂ := R.A x - 2 * I * R.h x * unitDir x
def FY : ℝ := R.FA x - 2 * R.h x
def center : ℂ := R.A x - R.radius x * unitDir (R.alpha x)

def velA : ℂ := -I * R.v x * unitDir (R.alpha x)
def velY : ℂ := I * R.vPlus x * unitDir (R.beta x)

theorem v_eq : R.v x = R.radius x * (1 / ell (R.t x) - 1) := rfl

theorem vPlus_eq : R.vPlus x = R.v x + 2 * R.radius x := by
  rw [vPlus, v_eq]
  ring

@[simp] theorem conj_Y : conj (R.Y x) = conj (R.A x) + 2 * I * R.h x * unitDir (-x) := by
  simp [Y, map_ofNat]

@[simp] theorem conj_center :
    conj (R.center x) = conj (R.A x) - R.radius x * unitDir (-R.alpha x) := by
  simp [center]

end PlanarRun

structure IsPlanarRun (C a g : ℝ) (R : PlanarRun) : Prop where
  scalar : IsRun C a g R.t R.h (fun x => (R.A x).re) R.FA
  positive : ∀ x ∈ Icc a g, 0 < R.h x
  short : ∀ x ∈ Icc a g, HasDerivWithinAt R.A (R.velA x) (Icc a g) x

def planarFlow (a : ℝ) (t : ℝ → ℝ) (b : ℝ) (P : ℂ) (F₀ : ℝ) : PlanarRun :=
  let r := runFlow a t ⟨b, P.re, F₀⟩
  let y := fun x => P.im + ∫ u in a..x, -(runSpeed (r u).h (t u) * cos (u + arcsin (t u)))
  ⟨t, fun x => (r x).h, fun x => (r x).X + y x * I, fun x => (r x).F⟩

theorem planarFlow_initial (a : ℝ) (t : ℝ → ℝ) (b : ℝ) (P : ℂ) (F₀ : ℝ) :
    let R := planarFlow a t b P F₀
    R.h a = b ∧ R.A a = P ∧ R.FA a = F₀ := by
  simp [planarFlow]

theorem planarFlow_scalar (a : ℝ) (t : ℝ → ℝ) (b : ℝ) (P : ℂ) (F₀ x : ℝ) :
    let R := planarFlow a t b P F₀
    (⟨R.h x, (R.A x).re, R.FA x⟩ : RunState) = runFlow a t ⟨b, P.re, F₀⟩ x := by
  simp [planarFlow, -runFlow_height]

variable {C a g b x : ℝ} {t : ℝ → ℝ}

theorem planarFlow_isPlanarRun (hb : 0 < b) (P : ℂ) (F₀ : ℝ) (hc : ContinuousOn t (Icc a g))
    (ht : ∀ u ∈ Icc a g, IsControl C u (t u)) :
    IsPlanarRun C a g (planarFlow a t b P F₀) := by
  have S := runFlow_isRun ⟨b, P.re, F₀⟩ hc ht
  refine ⟨?_, fun u _ => runHeight_pos hb a t u, ?_⟩
  · simpa only [planarFlow, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero] using S
  intro u hu
  have cy := (S.continuous_speed.mul
    (Real.continuous_cos.comp_continuousOn (continuousOn_id.add hc.arcsin))).neg
  have dy := (hasDerivWithinAt_integral_Icc cy hu).const_add P.im
  refine ((S.flow u hu).horizontal.ofReal_comp.add (dy.ofReal_comp.mul_const I)).congr_deriv ?_
  apply Complex.ext <;>
    simp [PlanarRun.velA, PlanarRun.v, PlanarRun.alpha, planarFlow, -Complex.ofReal_mul]

theorem matched_planarFlow (fig : LimitFigureBounds) (hC : C ∈ boxI)
    (hI : Icc a g ⊆ J_anchor fig.H) (hb : 0 < b) (P : ℂ) (F₀ : ℝ) :
    IsPlanarRun C a g (planarFlow a (fig.tFam C) b P F₀) := by
  refine planarFlow_isPlanarRun hb P F₀ ?_ (fun u hu => matched_control fig hC (hI hu))
  exact fun u hu => (((fig.htFam_anchor C hC).1 u (hI hu)).2.2.2.mono hI).continuousWithinAt

namespace IsPlanarRun

open PlanarRun

variable {R : PlanarRun} (S : IsPlanarRun C a g R)

include S

theorem control_mem (hx : x ∈ Icc a g) : R.t x ∈ Ioo (0 : ℝ) 1 :=
  (S.scalar.control x hx).mem_Ioo

theorem radius_pos (hx : x ∈ Icc a g) : 0 < R.radius x :=
  div_pos (S.positive x hx) (S.control_mem hx).1

theorem radius_mul_control (hx : x ∈ Icc a g) : R.radius x * R.t x = R.h x :=
  div_mul_cancel₀ _ (S.control_mem hx).1.ne'

theorem height (hx : x ∈ Icc a g) : HasDerivWithinAt R.h (-R.radius x) (Icc a g) x :=
  (S.scalar.flow x hx).height

theorem short_label (hx : x ∈ Icc a g) : HasDerivWithinAt R.FA (R.v x) (Icc a g) x :=
  (S.scalar.flow x hx).label

theorem radial_gap (hx : x ∈ Icc a g) :
    R.radius x * (unitDir (R.alpha x) - unitDir (R.beta x)) = 2 * I * R.h x * unitDir x := by
  have ht := S.control_mem hx
  rw [alpha, beta, unitDir_chord, sin_arcsin (neg_one_lt_zero.trans ht.1).le ht.2.le,
    ← S.radius_mul_control hx, Complex.ofReal_mul]
  ring

theorem center_eq (hx : x ∈ Icc a g) :
    R.center x = R.Y x - R.radius x * unitDir (R.beta x) := by
  rw [PlanarRun.center, Y, ← S.radial_gap hx]
  ring

theorem center_sub_eq {s : ℝ} (hs : s ∈ Icc a g) {v : ℂ} {b : ℝ}
    (hA : R.A s - v = (b + R.h s * I) * unitDir s) :
    R.center s - v = (b - R.h s * ell (R.t s) / R.t s) • unitDir s := by
  rw [PlanarRun.center, sub_right_comm, hA, PlanarRun.alpha, unitDir_add,
    unitDir_arcsin (S.control_mem hs), mul_div_right_comm, ← PlanarRun.radius,
    ← S.radius_mul_control hs, Complex.real_smul]
  push_cast
  ring

theorem end_center_sub_eq (hg : g ∈ Icc a g) {q r : ℝ} {v : ℂ}
    (hA : R.A g = v + r * unitDir (g + q))
    (hh : r * sin q = R.h g) :
    R.center g - v = (r * (cos q - sin q * ell (R.t g) / R.t g)) • unitDir g := by
  have h : R.A g - v = (↑(r * cos q) + R.h g * I) * unitDir g := by
    rw [hA, add_sub_cancel_left, unitDir_add, ← hh, Complex.ofReal_mul,
      Complex.ofReal_mul, show unitDir q = cos q + sin q * I from Complex.exp_ofReal_mul_I q]
    ring
  rw [S.center_sub_eq hg h, ← hh, mul_sub, ← mul_div_assoc, ← mul_assoc]

theorem long (hx : x ∈ Icc a g) : HasDerivWithinAt R.Y (R.velY x) (Icc a g) x := by
  have ht := S.control_mem hx
  have hd := ((S.height hx).ofReal_comp.const_mul (2 * I)).mul
    (hasDerivAt_unitDir x).hasDerivWithinAt
  refine ((S.short x hx).sub hd).congr_deriv ?_
  rw [velA, velY, alpha, beta, sub_eq_add_neg x, unitDir_add, unitDir_add,
    unitDir_arcsin ht, unitDir_neg_arcsin ht, ← S.radius_mul_control hx, v_eq, vPlus]
  push_cast
  field_simp [(ell_pos ht).ne']
  ring

theorem long_label (hx : x ∈ Icc a g) : HasDerivWithinAt R.FY (R.vPlus x) (Icc a g) x := by
  refine ((S.short_label hx).sub ((S.height hx).const_mul 2)).congr_deriv ?_
  rw [vPlus_eq]
  ring

theorem speeds (hx : x ∈ Icc a g) :
    0 < R.v x ∧ ‖R.velA x‖ = R.v x ∧ 0 < R.vPlus x ∧ ‖R.velY x‖ = R.vPlus x := by
  have hv : 0 < R.v x := runSpeed_pos (S.positive x hx) (S.control_mem hx)
  have hp : 0 < R.vPlus x := by
    rw [vPlus_eq]
    exact add_pos hv (mul_pos two_pos (S.radius_pos hx))
  refine ⟨hv, ?_, hp, ?_⟩ <;> simp [velA, velY, abs_of_pos hv, abs_of_pos hp]

theorem chord_label (hx : x ∈ Icc a g) :
    dist (R.A x) (R.Y x) = 2 * R.h x ∧ |R.FA x - R.FY x| = 2 * R.h x := by
  simp [Y, FY, abs_mul, abs_of_pos (S.positive x hx)]

theorem conj_short (hx : x ∈ Icc a g) :
    HasDerivWithinAt (fun u => conj (R.A u)) (I * R.v x * unitDir (-R.alpha x)) (Icc a g) x := by
  simpa [velA] using hasDerivWithinAt_conj (S.short x hx)

theorem conj_long (hx : x ∈ Icc a g) :
    HasDerivWithinAt (fun u => conj (R.Y u)) (-I * R.vPlus x * unitDir (-R.beta x)) (Icc a g) x := by
  simpa [velY] using hasDerivWithinAt_conj (S.long hx)

end IsPlanarRun

end

end DelaunayChains.LimitFigure
