module

public import DelaunayChains.SaturatedGates.AxisIntervals
public import DelaunayChains.SaturatedGates.RailSimilarity
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology
open scoped RealInnerProductSpace

section Displacement

private theorem norm_hasDerivAt {V : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (h : HasDerivAt V v t) (hne : V t ≠ 0) :
    HasDerivAt (fun s => ‖V s‖) (⟪V t, v⟫ / ‖V t‖) t := by
  have hd := h.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using hd

theorem complex_norm_derivatives {V V' : ℝ → ℂ} {a : ℂ} {L : ℝ}
    (hL : 0 < L) (h0 : V 0 = (L : ℂ))
    (hv : ∀ᶠ t in 𝓝 0, HasDerivAt V (V' t) t) (ha : HasDerivAt V' a 0) :
    HasDerivAt (fun t => ‖V t‖) (V' 0).re 0 ∧
      HasDerivAt (deriv fun t => ‖V t‖) (a.re + (V' 0).im ^ 2 / L) 0 := by
  have h := hv.self_of_nhds
  have hn : V 0 ≠ 0 := h0 ▸ Complex.ofReal_ne_zero.mpr hL.ne'
  have hd : HasDerivAt (fun t => ‖V t‖) (V' 0).re 0 := by
    refine (norm_hasDerivAt h hn).congr_deriv ?_
    rw [h0, Complex.inner, Complex.conj_ofReal, Complex.norm_of_nonneg hL.le,
      mul_comm, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ hL.ne']
  have he : (deriv fun t => ‖V t‖) =ᶠ[𝓝 0] fun t => ⟪V t, V' t⟫ / ‖V t‖ := by
    filter_upwards [hv, h.continuousAt.eventually_ne hn] with t ht hne
    exact (norm_hasDerivAt ht hne).deriv
  refine ⟨hd, ?_⟩
  have hq := (h.inner ℝ ha).fun_div hd (norm_ne_zero_iff.mpr hn)
  refine (hq.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [h0, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.norm_of_nonneg hL.le]
  field_simp
  ring

theorem displacement_derivatives {V V' : ℝ → Pt} {a : Pt} {L : ℝ}
    (hL : 0 < L) (h0 : V 0 = !₂[L, 0])
    (hv : ∀ᶠ t in 𝓝 0, HasDerivAt V (V' t) t) (ha : HasDerivAt V' a 0) :
    HasDerivAt (fun t => ‖V t‖) (x (V' 0)) 0 ∧
      HasDerivAt (deriv fun t => ‖V t‖) (x a + y (V' 0) ^ 2 / L) 0 := by
  have h₀ : complexCoord (V 0) = (L : ℂ) := by
    rw [h0]
    apply Complex.ext <;> simp [x, y]
  have h₁ : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => complexCoord (V s)) (complexCoord (V' t)) t :=
    hv.mono fun t ht => complexCoord.hasFDerivAt.comp_hasDerivAt t ht
  have h₂ : HasDerivAt (fun t => complexCoord (V' t)) (complexCoord a) 0 :=
    complexCoord.hasFDerivAt.comp_hasDerivAt 0 ha
  simpa only [complexCoord.norm_map, complexCoord_re, complexCoord_im] using
    complex_norm_derivatives hL h₀ h₁ h₂

theorem displacement_derivatives_unit {V V' : ℝ → Pt} {a : Pt}
    (h0 : V 0 = !₂[1, 0]) (hv : ∀ᶠ t in 𝓝 0, HasDerivAt V (V' t) t)
    (ha : HasDerivAt V' a 0) :
    HasDerivAt (fun t => ‖V t‖) (x (V' 0)) 0 ∧
      HasDerivAt (deriv fun t => ‖V t‖) (x a + y (V' 0) ^ 2) 0 := by
  simpa only [div_one] using displacement_derivatives zero_lt_one h0 hv ha

end Displacement

section Rotation

def rotateAt (o : Pt) (t : ℝ) (p : Pt) : Pt := similarityAt o (Circle.exp t) p

@[simp] theorem rotateAt_zero (o p : Pt) : rotateAt o 0 p = p := by
  simp [rotateAt]

@[simp] theorem rotateAt_self (o : Pt) (t : ℝ) : rotateAt o t o = o :=
  similarityAt_self _ _

theorem rotateAt_direct (o : Pt) (t : ℝ) :
    IsDirectSimilarity (rotateAt o t) (Circle.exp t) :=
  similarityAt_direct o (Circle.coe_ne_zero _)

theorem dist_rotateAt (o p q : Pt) (t : ℝ) :
    dist (rotateAt o t p) (rotateAt o t q) = dist p q := by
  rw [(rotateAt_direct o t).dist_eq, Circle.norm_coe, one_mul]

def rotationVelocity (o p : Pt) (t : ℝ) : Pt :=
  complexCoord.symm ((Circle.exp t : ℂ) * Complex.I * complexCoord (p - o))

theorem hasDerivAt_circle_exp (t : ℝ) :
    HasDerivAt (fun s => (Circle.exp s : ℂ)) ((Circle.exp t : ℂ) * Complex.I) t := by
  simpa only [Circle.coe_exp, Complex.ofReal_one, one_mul] using
    ((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp

theorem hasDerivAt_rotateAt (o p : Pt) (t : ℝ) :
    HasDerivAt (fun s => rotateAt o s p) (rotationVelocity o p t) t := by
  have hd := (hasDerivAt_circle_exp t).mul_const (complexCoord (p - o))
  exact (complexCoord.symm.hasFDerivAt.comp_hasDerivAt t hd).add_const o

theorem rotationVelocity_zero (o p : Pt) :
    rotationVelocity o p 0 = !₂[y o - y p, x p - x o] := by
  apply complexCoord.injective
  rw [rotationVelocity, complexCoord.apply_symm_apply, Circle.exp_zero, Circle.coe_one,
    one_mul, map_sub]
  apply Complex.ext <;> simp [x, y]

theorem hasDerivAt_rotationVelocity_zero (o p : Pt) :
    HasDerivAt (rotationVelocity o p) (o - p) 0 := by
  have hd := ((hasDerivAt_circle_exp 0).mul_const Complex.I).mul_const (complexCoord (p - o))
  refine (complexCoord.symm.hasFDerivAt.comp_hasDerivAt 0 hd).congr_deriv ?_
  change complexCoord.symm _ = _
  rw [Circle.exp_zero, Circle.coe_one, one_mul, Complex.I_mul_I, neg_one_mul, map_neg,
    complexCoord.symm_apply_apply, neg_sub]

end Rotation

section Suffix

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1))

def suffixDisplacement (t : ℝ) : Pt :=
  rotateAt (C.disk i).center t (C.pos .sink) - C.pos .source

def suffixDistance (t : ℝ) : ℝ :=
  dist (C.pos .source) (rotateAt (C.disk i).center t (C.pos .sink))

@[simp] theorem suffixDisplacement_zero : suffixDisplacement C i 0 = !₂[C.L, 0] := by
  apply complexCoord.injective
  rw [suffixDisplacement, rotateAt_zero, complexCoord_terminals]
  apply Complex.ext <;> simp [x, y]

@[simp] theorem suffixDistance_zero : suffixDistance C i 0 = C.L := by
  rw [suffixDistance, rotateAt_zero, DiskChain.L]

theorem suffixDistance_eq_norm : suffixDistance C i = fun t => ‖suffixDisplacement C i t‖ := by
  funext t
  rw [suffixDistance, suffixDisplacement, dist_comm, dist_eq_norm]

theorem hasDerivAt_suffixDisplacement (t : ℝ) :
    HasDerivAt (suffixDisplacement C i) (rotationVelocity (C.disk i).center (C.pos .sink) t) t :=
  (hasDerivAt_rotateAt _ _ _).sub_const _

theorem suffixDisplacement_velocity :
    deriv (suffixDisplacement C i) 0 =
      !₂[y (C.disk i).center, x (C.pos .sink) - x (C.disk i).center] := by
  rw [(hasDerivAt_suffixDisplacement C i 0).deriv, rotationVelocity_zero, C.sink_axis, sub_zero]

theorem suffixDistance_derivatives :
    HasDerivAt (suffixDistance C i) (y (C.disk i).center) 0 ∧
      HasDerivAt (deriv (suffixDistance C i))
        (-(x (C.disk i).center - x (C.pos .source)) *
          (x (C.pos .sink) - x (C.disk i).center) / C.L) 0 := by
  have h := displacement_derivatives C.L_pos (suffixDisplacement_zero C i)
    (Eventually.of_forall (hasDerivAt_suffixDisplacement C i))
    (hasDerivAt_rotationVelocity_zero _ _)
  rw [rotationVelocity_zero, C.sink_axis, sub_zero] at h
  rw [suffixDistance_eq_norm]
  refine ⟨h.1, h.2.congr_deriv ?_⟩
  change x (C.disk i).center - x (C.pos .sink) +
    (x (C.pos .sink) - x (C.disk i).center) ^ 2 / C.L = _
  have hL := C.L_pos
  field_simp
  rw [C.L_eq]
  ring

theorem suffixDistance_derivatives_unit (hu : x (C.pos .source) = 0) (hv : x (C.pos .sink) = 1) :
    HasDerivAt (suffixDistance C i) (y (C.disk i).center) 0 ∧
      HasDerivAt (deriv (suffixDistance C i))
        (-x (C.disk i).center * (1 - x (C.disk i).center)) 0 := by
  simpa only [C.L_eq, hu, hv, sub_zero, div_one] using suffixDistance_derivatives C i

theorem suffixDistance_second_neg : deriv (deriv (suffixDistance C i)) 0 < 0 := by
  obtain ⟨hl, hr⟩ := center_between_terminals C i
  rw [(suffixDistance_derivatives C i).2.deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hl)) (sub_pos.mpr hr)) C.L_pos

end Suffix

section Maximality

theorem not_isLocalMax_of_second_pos {f : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt f t)
    (h : 0 < deriv (deriv f) t) : ¬IsLocalMax f t := by
  intro hm
  have hl := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 t] fun _ => f t := eventuallyEq_of_isMinFilter_of_isMaxFilter hl hm
  rw [he.deriv.deriv_eq, deriv_const', deriv_const] at h
  exact lt_irrefl _ h

theorem no_affine_bound_of_second_neg {D : ℝ → ℝ} {P K : ℝ}
    (hd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ D t) (h₂ : deriv (deriv D) 0 < 0)
    (hK : 0 < K) (hp : P = K * D 0) (m : ℝ) :
    ¬ (∀ᶠ t in 𝓝 0, P + m * t ≤ K * D t) := by
  let f := fun t => P + m * t - K * D t
  have hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (m - K * deriv D t) t := by
    filter_upwards [hd] with t ht
    have ha := ((hasDerivAt_id' t).const_mul m).const_add P
    simpa only [mul_one] using ha.fun_sub (ht.hasDerivAt.const_mul K)
  have he : deriv f =ᶠ[𝓝 0] fun t => m - K * deriv D t := hf.mono fun _ ht => ht.deriv
  have hpos : 0 < deriv (deriv f) 0 := by
    rw [he.deriv_eq, deriv_const_sub, deriv_const_mul_field, neg_pos]
    exact mul_neg_of_pos_of_neg hK h₂
  intro hb
  apply not_isLocalMax_of_second_pos hf.self_of_nhds.continuousAt hpos
  have h0 : f 0 = 0 := by simp [f, hp]
  change ∀ᶠ t in 𝓝 0, f t ≤ f 0
  rw [h0]
  exact hb.mono fun _ ht => sub_nonpos.mpr ht

theorem suffixDistance_no_affine_bound {n : ℕ} (C : DiskChain n) (i : Fin (n + 1))
    {K : ℝ} (hK : 0 < K) (hp : C.P = K * C.L) (m : ℝ) :
    ¬ (∀ᶠ t in 𝓝 0, C.P + m * t ≤ K * suffixDistance C i t) := by
  refine no_affine_bound_of_second_neg ?_ (suffixDistance_second_neg C i) hK
    (by rw [suffixDistance_zero, hp]) m
  have hn : suffixDisplacement C i 0 ≠ 0 := by
    have h := suffixDistance_zero C i
    rw [suffixDistance_eq_norm] at h
    exact norm_ne_zero_iff.mp (h.trans_ne C.L_pos.ne')
  rw [suffixDistance_eq_norm]
  filter_upwards [(hasDerivAt_suffixDisplacement C i 0).continuousAt.eventually_ne hn] with t ht
  exact (hasDerivAt_suffixDisplacement C i t).differentiableAt.norm ℝ ht

end Maximality

end DelaunayChains.SaturatedGates
