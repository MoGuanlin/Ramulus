module

public import DelaunayStretch.NumericInterface.Contact
public import DelaunayStretch.NumericInterface.Continuation
public import DelaunayStretch.NumericInterface.CentralOpening
public import DelaunayStretch.NumericInterface.CentralCells
public import DelaunayStretch.NumericInterface.OutwardCells
public import DelaunayStretch.NumericInterface.RailState
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Calibration

def InRootBox (U σ₀ p s t : ℝ) : Prop :=
  |U - 1.5934986018461821| ≤ 1 / 10 ^ 11 ∧
  |σ₀ - 0.87683692369486865| ≤ 1 / 10 ^ 11 ∧
  |p - (-0.28390762454509216)| ≤ 1 / 10 ^ 11 ∧
  |s - 0.65354083008355601| ≤ 1 / 10 ^ 11 ∧
  |t - 0.029354059313043454| ≤ 1 / 10 ^ 11

structure ODERootData where
  D : ℝ
  D_mem : D ∈ Set.Ioo (0 : ℝ) 1
  cos_D : cos D = D
  U_star : ℝ
  sigma_0 : ℝ
  p : ℝ
  s : ℝ
  t : ℝ
  box : InRootBox U_star sigma_0 p s t
  U_bracket : 1.59349860184618 < U_star ∧ U_star < 1.59349860184619
  sigma : ℝ → ℝ
  initial : sigma (-D) = sigma_0
  ode : ∀ θ ∈ Set.Icc (-D) p, SolvesAt U_star sigma θ
  J_zero : J s t = 0
  N_zero : N U_star (f U_star sigma) p s t = 0
  Np_zero : Np U_star (f U_star sigma) p s t = 0
  stationary : Ns U_star (f U_star sigma) p s t * Jt s t -
    Nt U_star (f U_star sigma) p s t * Js s t = 0
  matching : f U_star sigma (-D) + 1 - U_star * sin D = 0

namespace Calibration

def Q (v : ℝ) : ℝ :=
  1.23426 * v + 0.00289 * v ^ 2 - 0.08949 * v ^ 3 - 0.00161 * v ^ 4 - 0.05408 * v ^ 5

def Qd (v : ℝ) : ℝ :=
  1.23426 + 2 * 0.00289 * v - 3 * 0.08949 * v ^ 2 - 4 * 0.00161 * v ^ 3 - 5 * 0.05408 * v ^ 4

def Qdd (v : ℝ) : ℝ :=
  2 * 0.00289 - v * (6 * 0.08949 + v * (12 * 0.00161 + v * 20 * 0.05408))

def differentialT (v c g m : ℝ) : ℝ := 1 + c * (v * m - g - c * m)

def differentialR (U v c g m : ℝ) : ℝ :=
  differentialT v c g m ^ 2 - (1 - c ^ 2) * (1 - c * v) ^ 2 * (U ^ 2 - m ^ 2)

def differentialRv (U v c g m n : ℝ) : ℝ :=
  2 * (differentialT v c g m * c * (v - c) * n +
    (1 - c ^ 2) * (1 - c * v) * (c * (U ^ 2 - m ^ 2) + (1 - c * v) * m * n))

def differentialRc (U v c g m : ℝ) : ℝ :=
  2 * (differentialT v c g m * (v * m - g - 2 * c * m) +
    (1 - c * v) * (U ^ 2 - m ^ 2) * (c * (1 - c * v) + v * (1 - c ^ 2)))

def DifferentialBox (U : ℝ) (P M N : ℝ → ℝ) (v c a b : ℝ) : Prop :=
  ∀ x ∈ Set.uIcc a v, ∀ y ∈ Set.uIcc b c,
    differentialR U a b (P a) (M a) +
      differentialRv U x y (P x) (M x) (N x) * (v - a) +
      differentialRc U x y (P x) (M x) * (c - b) < 0

def cellPoint (lo hi : ℝ) (n i : ℕ) : ℝ := lo + (hi - lo) * i / n

def centralSecondEdge : ℕ → ℝ := cellPoint (1 / 7) (1 / 5) 32

def InCenterHull (a b u : ℝ) : Prop :=
  2 * u ∈ Set.Icc (1.45 : ℝ) 1.49 ∧ openingB (2 * u) ∈ Set.Icc (1 - b ^ 2) (1 - a ^ 2)

def Ajet (U z x : ℝ) : ℝ × ℝ :=
  let l := lambdaAt U (-z) x
  (-U * cos z * (1 + l), U * (sin z * (1 + l) + cos z * lamd (-z) x l))

def angleVelocity (i : ℝ × ℝ) : ℝ := 14 * i.1 + 27 * i.2

def outwardEntry (U l y v ngpp wy wyy ap app : ℝ) (i j : ℝ × ℝ) : ℝ :=
  let ζi := angleVelocity i
  let ζj := angleVelocity j
  let δi := wy * i.2 - ζi
  let δj := wy * j.2 - ζj
  ngpp * i.1 * j.1 + U * cos v * (i.1 * δj + j.1 * δi) +
    U * (1 - l) * (sin v * δi * δj - cos v * wyy * i.2 * j.2) +
    ap * (i.2 * ζj + j.2 * ζi) + y * app * ζi * ζj

def ContactTest (entry : ℝ × ℝ → ℝ × ℝ → ℝ) : Prop :=
  let aa := entry (1, 0) (1, 0)
  let ab := entry (1, 0) (-2, 1)
  let bb := entry (-2, 1) (-2, 1)
  aa < 0 ∧ 0 < aa * bb - ab * ab

def outwardAngle (n : ℤ) : ℝ := n / 100000000

def ValidOutwardAngle (n : ℤ) : Prop :=
  outwardAngle n ∈ Set.Ioo (-(π / 2)) (π / 2) ∧ n ≤ 80600000

def wboxSlope (w v r : ℝ) : ℝ := (geomJet w v).1 / r / (1 + r) / (1 + r)

def blockErrors : Set ℝ := Set.Icc (-0.0000000024 : ℝ) 0.0000000024

def terminalControls : Set ℝ := Set.Icc 0.712665 0.712667

def terminalT (θ a : ℝ) : ℝ := (sin (θ + a) - d a * sin θ) / a

def terminalA (a : ℝ) : ℝ := arcsin a / a

def terminalB (θ a : ℝ) : ℝ := (cos a - d a) / (a * cos θ)

def terminalW (θ a : ℝ) : ℝ := cos (θ + a) - d a * cos θ

def terminalJ (θ a : ℝ) : ℝ := terminalW θ a / a

def terminalK (U θ a : ℝ) : ℝ := terminalA a - U * terminalJ θ a

end Calibration

namespace ODERootData

variable (R : ODERootData)

def q : ℝ := Calibration.q R.p R.s R.t
def f : ℝ → ℝ := Calibration.f R.U_star R.sigma

def queryHeightAt (θ x : ℝ) : ℝ := -Fx R.U_star θ x / R.U_star

def queryHeight (θ : ℝ) : ℝ := R.queryHeightAt θ (R.sigma θ)

def railPrefix : RailState := railFlow R.sigma (-R.D) 1 R.q

def railInitial : RailState := railFlow R.sigma (-R.D) 1 R.p

def railRepeat : RailState := railFlow R.sigma R.q 1 R.p

def Λ : ℝ → ℝ := Calibration.Λ R.U_star R.sigma
def b_star : ℝ := R.Λ (-0.81)

def analyticRange : Set ℝ := Set.Icc R.b_star (R.Λ 0.31)

def phaseOf : ℝ → ℝ := Function.invFunOn R.Λ phaseGrid

def a_star : ℝ := R.f (-0.81) - R.U_star * R.b_star * sin (-0.81) - Q R.b_star

def linePrice (v : ℝ) : ℝ := R.a_star + Q (-0.42) + 1.18 * (v + 0.42)

def polyPrice (v : ℝ) : ℝ := R.a_star + Q v

def smoothA (z : ℝ) : ℝ := 1 + R.f (-z) - R.U_star * sin z

def centralFirstTerm (r u η : ℝ) : ℝ :=
  let (up, upp) := centerJet r u
  let z := u + η * r / 2
  let zp := up + η / 2
  let (p₁, p₂) := Ajet R.U_star z (R.sigma (-z))
  2 * η * p₁ * zp + (1 + η * r) * (p₂ * zp * zp + p₁ * upp)

def pointLambda (θ : ℝ) : ℝ := lambdaAt R.U_star θ (R.sigma θ)

def localAngle (θ w : ℝ) : ℝ :=
  -R.q + 14 * (R.pointLambda θ - R.pointLambda R.p) + 27 * (openingY w - R.t / R.s)

def localEntry (θ w : ℝ) : ℝ × ℝ → ℝ × ℝ → ℝ :=
  let l := R.pointLambda θ
  let ngpp := R.U_star * cos θ / lamd θ (R.sigma θ) l
  let (yp, ypp) := outwardJet w
  let wy := 1 / yp
  let z := R.localAngle θ w
  let (ap, app) := Ajet R.U_star z (R.sigma (-z))
  outwardEntry R.U_star l (openingY w) (w - z) ngpp wy (-ypp * wy ^ 3) ap app

def AjetSlope (z : ℝ) : ℝ := (Ajet R.U_star z (R.sigma (-z))).1

def centralValue (l g r zp am : ℝ) : ℝ :=
  1 + g - R.U_star * (1 + l) * sin zp + openingRatio r * am

def centralDl (d zp : ℝ) : ℝ := d - R.U_star * sin zp

def centralDr (l r zp up am ap : ℝ) : ℝ :=
  -R.U_star * (1 + l) * cos zp * (up + 1 / 2) +
    (-2 / (1 + r) ^ 2) * am + openingRatio r * ap * (up - 1 / 2)

def CentralSecondBox (a b lo hi lm gm : ℝ) (slopes : Set ℝ) : Prop :=
  let rm := (a + b) / 2
  ∀ um, InCenterHull rm rm um →
  ∀ l ∈ Set.Icc lo hi, ∀ r ∈ Set.Icc a b,
  ∀ x ∈ Set.Icc lo hi, ∀ d ∈ slopes, ∀ s ∈ Set.Icc a b, ∀ u, InCenterHull a b u →
  ∀ t ∈ Set.Icc a b, ∀ v, InCenterHull a b v →
    let am := R.smoothA (um - rm / 2)
    let amrange := am + R.AjetSlope (v - t / 2) * ((u - s / 2) - (um - rm / 2))
    R.centralValue lm gm rm (um + rm / 2) am +
      R.centralDl d (u + s / 2) * (l - lm) +
      R.centralDr x s (u + s / 2) (centerJet s u).1 amrange (R.AjetSlope (u - s / 2)) *
        (r - rm) < 0

def outwardEnvelope (n : ℤ) : ℝ :=
  let z := outwardAngle n
  if -31000000 ≤ n then R.smoothA z
  else R.smoothA (-0.31) + 2 * R.U_star * (sin (-0.31) - sin z)

def outwardValue (l g w z av : ℝ) : ℝ :=
  1 - g - R.U_star * (1 - l) * sin (w - z) + openingY w * av

def outwardDl (d w z : ℝ) : ℝ := R.U_star * sin (w - z) - d

def outwardDw (l w z yp av : ℝ) : ℝ :=
  yp * av - R.U_star * (1 - l) * cos (w - z)

def OutwardBox (lo hi lm gm : ℝ) (slopes : Set ℝ) (a b : ℝ) (n : ℤ) : Prop :=
  ValidOutwardAngle n ∧
  ∀ l ∈ Set.Icc lo hi, ∀ w ∈ Set.Icc a b,
  ∀ x ∈ Set.Icc lo hi, ∀ d ∈ slopes, ∀ s ∈ Set.Icc a b,
  ∀ v ∈ Set.Icc (openingB a) (openingB b), ∀ r ∈ Set.Icc (openingR b) (openingR a),
    let wm := (a + b) / 2
    let z := outwardAngle n
    let av := R.outwardEnvelope n
    R.outwardValue lm gm wm z av + R.outwardDl d s z * (l - lm) +
      R.outwardDw x s z (wboxSlope s v r) av * (w - wm) < 0

def OutwardLineBox (p q : ℝ) : ℝ → ℝ → ℤ → Prop :=
  let m := (p + q) / 2
  R.OutwardBox p q m (R.linePrice m) {1.18}

def OutwardPolyBox (p q : ℝ) : ℝ → ℝ → ℤ → Prop :=
  let m := (p + q) / 2
  R.OutwardBox p q m (R.polyPrice m) (Qd '' Set.Icc p q)

def OutwardAnalyticBox (p q : ℝ) : ℝ → ℝ → ℤ → Prop :=
  let m := (p + q) / 2
  R.OutwardBox (R.pointLambda p) (R.pointLambda q) (R.pointLambda m)
    (R.f m - R.U_star * R.pointLambda m * sin m) (Set.Icc (-R.U_star * sin q) (-R.U_star * sin p))

theorem one_lt_U_star : 1 < R.U_star := by linarith [R.U_bracket.1]

theorem U_star_pos : 0 < R.U_star := zero_lt_one.trans R.one_lt_U_star

theorem normalizer_pos {θ : ℝ} (h : θ ∈ phaseGrid) : 0 < R.U_star * cos θ :=
  mul_pos R.U_star_pos (cos_pos_on_grid h)

private theorem angle_strictAnti :
    StrictAntiOn (fun x => cos x - x) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  exact sub_lt_sub (cos_lt_cos_of_nonneg_of_le_pi_div_two hx.1.le
    (hy.2.le.trans one_le_pi_div_two) hxy) hxy

theorem D_bounds : 7 / 10 < R.D ∧ R.D < 3 / 4 := by
  constructor
  · apply (angle_strictAnti.lt_iff_gt R.D_mem (b := 7 / 10) (by norm_num)).mp
    simp only [R.cos_D, sub_self]
    exact sub_pos.mpr (lt_of_lt_of_le (by norm_num) one_sub_sq_div_two_le_cos)
  · apply (angle_strictAnti.lt_iff_gt (a := 3 / 4) (by norm_num) R.D_mem).mp
    simp only [R.cos_D, sub_self]
    exact sub_neg.mpr ((cos_le_one_sub_sq_div_two_add_pow_four _).trans_lt (by norm_num))

theorem two_mul_D_mem : 2 * R.D ∈ Set.Ioo 0 (π / 2) :=
  ⟨mul_pos zero_lt_two R.D_mem.1, by linarith [R.D_bounds.2, pi_gt_three]⟩

theorem opening_one : opening 1 = 2 * R.D :=
  opening_one_of_cos_eq (Set.Ioo_subset_Icc_self R.two_mul_D_mem) R.cos_D

theorem centerU_zero : centerU 0 = R.D := by
  rw [centerU_zero_eq, R.opening_one, mul_div_cancel_left₀ _ two_ne_zero]

theorem phase_order : -R.D < R.q ∧ R.q < R.p ∧ R.p < 0 := by
  obtain ⟨_, _, hp, hs, ht⟩ := R.box
  unfold q Calibration.q
  refine ⟨?_, ?_, ?_⟩ <;> linarith [R.D_bounds.1, abs_le.mp hp, abs_le.mp hs, abs_le.mp ht]

theorem controls : 0 < R.t ∧ R.t < R.s ∧ R.s < 1 := by
  obtain ⟨_, _, _, hs, ht⟩ := R.box
  refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_le.mp hs, abs_le.mp ht]

theorem s_mem : R.s ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨R.controls.1.trans R.controls.2.1, R.controls.2.2⟩

theorem t_mem : R.t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨R.controls.1, R.controls.2.1.trans R.controls.2.2⟩

theorem ratio_mem : R.t / R.s ∈ Set.Ioo (0 : ℝ) (1 / 20) := by
  obtain ⟨_, _, _, hs, ht⟩ := R.box
  refine ⟨div_pos R.t_mem.1 R.s_mem.1, (div_lt_iff₀ R.s_mem.1).mpr ?_⟩
  linarith [abs_le.mp hs, abs_le.mp ht]

theorem q_mem : R.q ∈ Set.Icc (-R.D) R.p := ⟨R.phase_order.1.le, R.phase_order.2.1.le⟩

theorem neg_D_le_p : -R.D ≤ R.p := R.q_mem.1.trans R.q_mem.2

theorem rootPhases_subset : Set.Icc (-R.D) R.p ⊆ pricePhases :=
  Set.Icc_subset_Icc (by linarith [R.D_bounds.2]) (by linarith [R.phase_order.2.2])

theorem hasDerivAt_f {θ : ℝ} (h : θ ∈ Set.Icc (-R.D) R.p) :
    HasDerivAt R.f (-Fx R.U_star θ (R.sigma θ)) θ := (R.ode θ h).hasDerivAt_f

theorem f_start : R.f (-R.D) = R.U_star * sin R.D - 1 :=
  eq_sub_of_add_eq (sub_eq_zero.mp R.matching)

theorem arcsin_sub : arcsin R.s - arcsin R.t = R.s + R.t := by
  rw [← sub_eq_zero, ← sub_sub]
  exact R.J_zero

theorem switch_balance : R.s * R.f R.p - R.t * R.f R.q =
    R.s + R.t - R.U_star * (d R.t * cos R.q - d R.s * cos R.p) := by
  have h := R.N_zero
  rw [N, R.arcsin_sub] at h
  unfold f q
  linarith only [h]

theorem contact_stationary {P S T : ℝ → ℝ} {p' s' t' z : ℝ}
    (hP : HasDerivAt P p' z) (hS : HasDerivAt S s' z) (hT : HasDerivAt T t' z)
    (hp : P z = R.p) (hs : S z = R.s) (ht : T z = R.t)
    (hJ : HasDerivAt (fun u => J (S u) (T u)) 0 z) :
    HasDerivAt (fun u => N R.U_star R.f (P u) (S u) (T u)) 0 z := by
  have hsm : S z ∈ Set.Ioo (0 : ℝ) 1 := hs.symm ▸ R.s_mem
  have htm : T z ∈ Set.Ioo (0 : ℝ) 1 := ht.symm ▸ R.t_mem
  have hfp : DifferentiableAt ℝ R.f (P z) := by
    rw [hp]
    exact (R.hasDerivAt_f ⟨R.neg_D_le_p, le_rfl⟩).differentiableAt
  have hfq : DifferentiableAt ℝ R.f (Calibration.q (P z) (S z) (T z)) := by
    rw [hp, hs, ht]
    exact (R.hasDerivAt_f R.q_mem).differentiableAt
  have dJ := (hasDerivAt_J hS hT hsm htm).unique hJ
  rw [hs, ht] at dJ
  refine (hasDerivAt_N hP hS hT hsm htm R.U_star hfp hfq).congr_deriv ?_
  rw [hp, hs, ht, f, R.Np_zero, zero_mul, zero_add]
  apply mul_right_cancel₀ (Jt_neg R.s R.t_mem).ne
  linear_combination s' * R.stationary +
    Nt R.U_star (Calibration.f R.U_star R.sigma) R.p R.s R.t * dJ

end ODERootData

structure UpperNumericCertificate (R : ODERootData) : Prop where
  ode : ∀ θ ∈ phaseGrid, SolvesAt R.U_star R.sigma θ
  G_neg : ∀ θ ∈ phaseGrid, G R.U_star θ (R.sigma θ) < 0
  lamd_pos : ∀ θ ∈ phaseGrid,
    0 < lamd θ (R.sigma θ) (lambdaAt R.U_star θ (R.sigma θ))
  margin : ∀ θ ∈ phaseGrid, 0.005 < R.f θ - 1 - R.U_star * sin θ
  leading_pos : ∀ θ ∈ phaseGrid, 0 < 2 + R.U_star * sin θ
  H_zero_pos : ∀ θ ∈ phaseGrid, 0 < H R.U_star θ 0
  H_one_neg : ∀ θ ∈ phaseGrid, H R.U_star θ 1 < 0
  left_check : lambdaAt R.U_star (-0.81) (R.sigma (-0.81)) ∈ Set.Ioo (0.499 : ℝ) 0.5
  right_check : 1 < lambdaAt R.U_star 0.31 (R.sigma 0.31)
  line_slope_check : -R.U_star * sin (-0.81) < 1.18 ∧ 1.18 < R.U_star ∧
    R.U_star * sin 0.806 < 1.18
  poly_slope_tip_check : ∀ v ∈ Set.Icc (-0.42 : ℝ) 0.5,
    R.U_star * sin 0.806 < Qd v ∧ Qd v < R.U_star ∧
    1 - R.polyPrice v + (v - 1) * Qd v < -0.001
  line_tip_check : 1 - R.linePrice (-0.42) + (-0.42 - 1) * 1.18 < -0.001
  even_check : ∀ v ∈ Set.Icc (0 : ℝ) 0.42,
    2 * (R.a_star + v * v * (0.00289 + v * v * (-0.00161))) < -0.0005
  mixed_check : ∀ v ∈ Set.Icc (0.42 : ℝ) 0.5,
    2 * R.a_star + Q (-0.42) + Q v + 1.18 * (-v - (-0.42)) < -0.0005
  poly_box_check : ∀ v ∈ Set.Icc (-0.42 : ℝ) 0.5, ∀ c ∈ Set.Icc (0 : ℝ) 1,
    differentialT v c (R.polyPrice v) (Qd v) < 0 ∨
      ∃ a ∈ Set.Icc (-0.42 : ℝ) 0.5, ∃ b ∈ Set.Icc (0 : ℝ) 1,
        DifferentialBox R.U_star R.polyPrice Qd Qdd v c a b
  line_box_check : ∀ c ∈ Set.Icc (0 : ℝ) 1,
    differentialT (-0.42) c (R.linePrice (-0.42)) 1.18 < 0 ∨
      ∃ b ∈ Set.Icc (0 : ℝ) 1, DifferentialBox R.U_star R.linePrice (fun _ => 1.18)
        (fun _ => 0) (-0.42) c (-0.42) b
  small_y_check : R.smoothA (-0.31) + 2 * R.U_star * (sin (-0.31) + 1) < 6
  central_first_check : ∀ i : Fin 512,
    let edge := cellPoint 0 (1 / 7) 512
    ∀ r ∈ Set.Icc (edge i.val) (edge (i.val + 1)),
    ∀ u, InCenterHull (edge i.val) (edge (i.val + 1)) u →
      u + r / 2 ∈ Set.Ioo (-0.31 : ℝ) 0.806 ∧ u - r / 2 ∈ Set.Ioo (-0.31 : ℝ) 0.806 ∧
      R.centralFirstTerm r u (-1) + R.centralFirstTerm r u 1 < 0
  central_second_angle_check : ∀ i : Fin 32,
    let a := centralSecondEdge i.val
    let b := centralSecondEdge (i.val + 1)
    ∀ r ∈ Set.Icc a b, ∀ u, InCenterHull a b u →
      u + r / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) ∧ u - r / 2 ∈ Set.Ioo (-0.31 : ℝ) 0.806
  central_second_box_check : ∀ i : Fin 32,
    let test := R.CentralSecondBox (centralSecondEdge i.val) (centralSecondEdge (i.val + 1))
    let m := (-1 + -0.42 : ℝ) / 2
    test (-1) (-0.42) m (R.linePrice m) {1.18} ∧
    (PriceSplit.centralPolyTree i.val).All (fun p q =>
      let v := (p + q) / 2
      test p q v (R.polyPrice v) (Qd '' Set.Icc p q)) (-0.42) 0.5 ∧
    (PriceSplit.centralAnalyticTree i.val).All (fun p q =>
      let θ := (p + q) / 2
      test (R.pointLambda p) (R.pointLambda q) (R.pointLambda θ)
        (R.f θ - R.U_star * R.pointLambda θ * sin θ)
        (Set.Icc (-R.U_star * sin q) (-R.U_star * sin p))) (-0.81) 0.31
  local_right_check : R.pointLambda (-0.2823) < 1
  local_cell_check : ∀ i j : Fin 32,
    let phase := cellPoint (-0.2855) (-0.2823) 32
    let angle := cellPoint 0.6816 0.6842 32
    ∀ θ ∈ Set.Icc (phase i.val) (phase (i.val + 1)),
    ∀ w ∈ Set.Icc (angle j.val) (angle (j.val + 1)),
      R.localAngle θ w ∈ Set.Ioo (-0.31 : ℝ) 0.806 ∧ ContactTest (R.localEntry θ w)
  outward_min_check : openingY 0.077 < 1 / 2000
  outward_max_check : 2 / 3 < openingY 1.4566
  outward_line_check : OutwardSplit.LineChecks R.OutwardLineBox
  outward_poly_check : OutwardSplit.PolyChecks R.OutwardPolyBox
  outward_analytic_check : OutwardSplit.AnalyticChecks R.OutwardAnalyticBox

namespace UpperNumericCertificate
open scoped Topology

variable {R : ODERootData} (C : UpperNumericCertificate R) {θ v : ℝ}
include C

theorem Λ_eq (h : θ ∈ phaseGrid) : R.Λ θ = lambdaAt R.U_star θ (R.sigma θ) :=
  (C.ode θ h).Λ_eq

theorem b_star_mem : R.b_star ∈ Set.Ioo (0.499 : ℝ) 0.5 := by
  rw [ODERootData.b_star, C.Λ_eq (by norm_num [phaseGrid] : (-0.81 : ℝ) ∈ phaseGrid)]
  exact C.left_check

theorem one_lt_Λ_right : 1 < R.Λ 0.31 := by
  rw [C.Λ_eq (by norm_num [phaseGrid] : (0.31 : ℝ) ∈ phaseGrid)]
  exact C.right_check

theorem price_subset_analyticRange : Set.Icc R.b_star 1 ⊆ R.analyticRange :=
  Set.Icc_subset_Icc le_rfl C.one_lt_Λ_right.le

theorem hasDerivAt_f (h : θ ∈ phaseGrid) :
    HasDerivAt R.f (R.U_star * cos θ * R.Λ θ) θ :=
  (C.ode θ h).hasDerivAt_f_Λ (R.normalizer_pos h).ne'

theorem continuousOn_Λ_grid : ContinuousOn R.Λ phaseGrid :=
  Calibration.continuousOn_Λ C.ode fun _ h => (R.normalizer_pos h).ne'

theorem hasDerivAt_Λ_interior (h : θ ∈ interior phaseGrid) :
    HasDerivAt R.Λ (lamd θ (R.sigma θ) (R.Λ θ)) θ :=
  Calibration.hasDerivAt_Λ (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp h) C.ode)
    R.U_star_pos.ne' (cos_pos_on_grid (interior_subset h)).ne'

theorem hasDerivAt_Λ (h : θ ∈ pricePhases) :
    HasDerivAt R.Λ (lamd θ (R.sigma θ) (R.Λ θ)) θ :=
  C.hasDerivAt_Λ_interior (pricePhases_subset_interior h)

theorem deriv_Λ_pos_interior (h : θ ∈ interior phaseGrid) : 0 < deriv R.Λ θ := by
  rw [(C.hasDerivAt_Λ_interior h).deriv, C.Λ_eq (interior_subset h)]
  exact C.lamd_pos θ (interior_subset h)

theorem deriv_Λ_pos (h : θ ∈ pricePhases) : 0 < deriv R.Λ θ :=
  C.deriv_Λ_pos_interior (pricePhases_subset_interior h)

theorem strictMonoOn_Λ_grid : StrictMonoOn R.Λ phaseGrid :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) C.continuousOn_Λ_grid
    fun _ h => C.deriv_Λ_pos_interior h

theorem strictAntiOn_sigma_grid : StrictAntiOn R.sigma phaseGrid := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun θ h => (C.ode θ h).2.2.continuousAt.continuousWithinAt) ?_
  intro θ h
  rw [(C.ode θ (interior_subset h)).2.2.deriv]
  exact C.G_neg θ (interior_subset h)

theorem strictMonoOn_Λ : StrictMonoOn R.Λ pricePhases :=
  C.strictMonoOn_Λ_grid.mono pricePhases_subset_grid

theorem along {a b : ℝ} (ha : a ∈ phaseGrid) (hb : b ∈ phaseGrid) (h : θ ∈ Set.Icc a b) :
    R.sigma θ ∈ Set.Icc (R.sigma b) (R.sigma a) ∧ R.Λ θ ∈ Set.Icc (R.Λ a) (R.Λ b) := by
  have hθ : θ ∈ phaseGrid := ⟨ha.1.trans h.1, h.2.trans hb.2⟩
  have hs := C.strictAntiOn_sigma_grid.antitoneOn
  have hl := C.strictMonoOn_Λ_grid.monotoneOn
  exact ⟨⟨hs hθ hb h.2, hs ha hθ h.1⟩, ⟨hl ha hθ h.1, hl hθ hb h.2⟩⟩

theorem Λ_image : R.Λ '' pricePhases = R.analyticRange :=
  (C.continuousOn_Λ_grid.mono pricePhases_subset_grid).image_Icc_of_monotoneOn
    (by norm_num) C.strictMonoOn_Λ.monotoneOn

theorem phaseOf_Λ (h : θ ∈ pricePhases) : R.phaseOf (R.Λ θ) = θ :=
  C.strictMonoOn_Λ_grid.injOn.leftInvOn_invFunOn (pricePhases_subset_grid h)

theorem phaseOf_mem (h : v ∈ R.analyticRange) : R.phaseOf v ∈ pricePhases := by
  rw [← C.Λ_image] at h
  obtain ⟨θ, hθ, rfl⟩ := h
  rwa [C.phaseOf_Λ hθ]

theorem Λ_phaseOf (h : v ∈ R.analyticRange) : R.Λ (R.phaseOf v) = v := by
  rw [← C.Λ_image] at h
  obtain ⟨θ, hθ, rfl⟩ := h
  rw [C.phaseOf_Λ hθ]

theorem eventually_phaseOf (h : v ∈ R.analyticRange) :
    ∀ᶠ w in 𝓝 v, R.phaseOf w ∈ interior phaseGrid ∧ R.Λ (R.phaseOf w) = w ∧
      HasDerivAt R.phaseOf (deriv R.Λ (R.phaseOf w))⁻¹ w := by
  have hopen : IsOpen (R.Λ '' interior phaseGrid) := by
    rw [phaseGrid, interior_Icc, C.continuousOn_Λ_grid.image_Ioo_of_strictMonoOn
      (by norm_num) C.strictMonoOn_Λ_grid]
    exact isOpen_Ioo
  have hv : v ∈ R.Λ '' interior phaseGrid :=
    ⟨_, pricePhases_subset_interior (C.phaseOf_mem h), C.Λ_phaseOf h⟩
  refine Filter.eventually_of_mem (hopen.mem_nhds hv) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have heq : R.phaseOf (R.Λ θ) = θ :=
    C.strictMonoOn_Λ_grid.injOn.leftInvOn_invFunOn (interior_subset hθ)
  rw [heq]
  refine ⟨hθ, rfl, hasDerivAt_invFunOn_Icc C.continuousOn_Λ_grid C.strictMonoOn_Λ_grid
    ?_ (C.hasDerivAt_Λ_interior hθ).differentiableAt.hasDerivAt (C.deriv_Λ_pos_interior hθ).ne'⟩
  rwa [phaseGrid, interior_Icc] at hθ

theorem hasDerivAt_phaseOf (h : v ∈ R.analyticRange) :
    HasDerivAt R.phaseOf (deriv R.Λ (R.phaseOf v))⁻¹ v :=
  (C.eventually_phaseOf h).self_of_nhds.2.2

end UpperNumericCertificate

structure LowerNumericCertificate (R : ODERootData) : Prop where
  rail_control_check : ∀ θ ∈ Set.Icc (-R.D) R.p, R.sigma θ ∈ Set.Ioo (0 : ℝ) 0.9
  rail_G_check : ∀ θ ∈ Set.Icc (-R.D) R.p, G R.U_star θ (R.sigma θ) ∈ Set.Ioo (-1 : ℝ) 0
  initial_angle_check : ∀ θ ∈ Set.Icc (-R.D) R.p, ∀ e ∈ Set.Icc (-0.001 : ℝ) 0.001,
    arcsin (R.sigma θ) + θ + e ∈ Set.Ioo (0.27 : ℝ) 0.34 ∧
    arcsin (R.sigma θ) - θ + e ∈ Set.Ioo (0.87 : ℝ) 1.82
  repeat_angle_check : ∀ θ ∈ Set.Icc R.q R.p, ∀ e ∈ Set.Icc (-0.001 : ℝ) 0.001,
    arcsin (R.sigma θ) + θ + e ∈ Set.Ioo (0.27 : ℝ) 0.34 ∧
    arcsin (R.sigma θ) - θ + e ∈ Set.Ioo (0.87 : ℝ) 1.10
  initial_short_length_check : ∀ e ∈ blockErrors,
    R.D * R.railInitial.shortLength 1 + e ∈ Set.Ioo (0.175 : ℝ) 0.177
  initial_long_length_check : ∀ e ∈ blockErrors,
    R.D * R.railInitial.longLength 1 + e ∈ Set.Ioo (0 : ℝ) 0.89
  initial_long_x_check : ∀ e ∈ blockErrors,
    R.D * R.railInitial.longX 1 (-R.D) R.p + e ∈ Set.Ioo (0.830 : ℝ) 0.831
  initial_switch_radius_check : R.D * R.railInitial.switchRadius R.s ∈ Set.Ioo (0.590 : ℝ) 0.593
  initial_next_width_check : R.D * R.railInitial.nextWidth R.s R.t ∈ Set.Ioo (0 : ℝ) 0.018
  repeat_short_length_check : ∀ e ∈ blockErrors, 0.0435 < R.railRepeat.shortLength 1 + e
  repeat_long_length_check : ∀ e ∈ blockErrors,
    R.railRepeat.longLength 1 + e ∈ Set.Ioo (0 : ℝ) 0.395
  repeat_long_projection_check : ∀ x ∈ blockErrors, ∀ y ∈ blockErrors,
    0.263 < (R.railRepeat.longX 1 R.q R.p + x) * sin 0.15 +
      (R.railRepeat.longY 1 R.q R.p + y) * cos 0.15
  repeat_switch_radius_check : R.railRepeat.switchRadius R.s ∈ Set.Ioo (1.260 : ℝ) 1.263
  repeat_next_width_check : R.railRepeat.nextWidth R.s R.t ∈ Set.Ioo (0 : ℝ) 0.0372
  query_margin_check : ∀ θ ∈ Set.Icc (-R.D) R.p, 0.05 < cos θ - |R.queryHeight θ|
  restart_height_check : R.queryHeight R.q ∈ Set.Ioo (0.814 + 0.0001 : ℝ) (0.817 - 0.0001)
  terminal_trial_check : ∀ z : ℝ, |z - R.queryHeight R.q| ≤ 3 / 1250000000 →
    z < terminalT R.q 0.712665 ∧ terminalT R.q 0.712667 < z
  terminal_residual_check : ∀ U ∈ Set.Icc (1.59349860184618 : ℝ) 1.59349860184619,
    ∀ a ∈ terminalControls,
      let x := R.sigma R.q
      terminalA a - (F U R.q x - x * Fx U R.q x) - U * terminalJ R.q a ∈
        Set.Ioo (-3 / 1000 : ℝ) (-1 / 400)

end DelaunayStretch
