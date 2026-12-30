module

public import DelaunayChains.SaturatedGates.PairedCompetitor
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology

variable {n : ℕ} (C : DiskChain n) (i j : Fin (n + 1))

def pairedDisplacement (t : ℝ) : Pt :=
  rotateAt (C.disk j).center (t / (C.disk j).radius) (C.pos .sink) -
    rotateAt (C.disk i).center (t / (C.disk i).radius) (C.pos .source)

@[simp] theorem pairedDisplacement_zero : pairedDisplacement C i j 0 = !₂[C.L, 0] := by
  simpa only [pairedDisplacement, suffixDisplacement, zero_div, rotateAt_zero] using
    suffixDisplacement_zero C j

theorem pairedDistance_eq_norm : pairedDistance C i j = fun t => ‖pairedDisplacement C i j t‖ := by
  funext t
  rw [pairedDistance, pairedDisplacement, dist_comm, dist_eq_norm]

def pairedVelocity (t : ℝ) : Pt :=
  (1 / (C.disk j).radius) •
      rotationVelocity (C.disk j).center (C.pos .sink) (t / (C.disk j).radius) -
    (1 / (C.disk i).radius) •
      rotationVelocity (C.disk i).center (C.pos .source) (t / (C.disk i).radius)

theorem hasDerivAt_pairedDisplacement (t : ℝ) :
    HasDerivAt (pairedDisplacement C i j) (pairedVelocity C i j t) t := by
  have turn (O : Disk) (p : Pt) :=
    (hasDerivAt_rotateAt O.center p (t / O.radius)).scomp t
      ((hasDerivAt_id' t).div_const O.radius)
  exact (turn (C.disk j) (C.pos .sink)).sub (turn (C.disk i) (C.pos .source))

theorem pairedVelocity_zero :
    pairedVelocity C i j 0 =
      !₂[y (C.disk j).center / (C.disk j).radius - y (C.disk i).center / (C.disk i).radius,
        (x (C.disk i).center - x (C.pos .source)) / (C.disk i).radius +
          (x (C.pos .sink) - x (C.disk j).center) / (C.disk j).radius] := by
  simp only [pairedVelocity, zero_div, rotationVelocity_zero, C.sink_axis, C.source_axis, sub_zero]
  apply PiLp.ext
  simp [Fin.forall_fin_two, x, y]
  constructor <;> ring

private theorem turn_acceleration (O : Disk) (p : Pt) :
    HasDerivAt (fun t => (1 / O.radius) • rotationVelocity O.center p (t / O.radius))
      ((1 / O.radius ^ 2) • (O.center - p)) 0 := by
  have h := (hasDerivAt_rotationVelocity_zero O.center p).scomp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).div_const O.radius) (zero_div _).symm
  refine (h.const_smul (1 / O.radius)).congr_deriv ?_
  rw [smul_smul, ← sq, div_pow, one_pow]

theorem hasDerivAt_pairedVelocity_zero :
    HasDerivAt (pairedVelocity C i j)
      ((1 / (C.disk j).radius ^ 2) • ((C.disk j).center - C.pos .sink) -
        (1 / (C.disk i).radius ^ 2) • ((C.disk i).center - C.pos .source)) 0 :=
  (turn_acceleration (C.disk j) (C.pos .sink)).sub (turn_acceleration (C.disk i) (C.pos .source))

theorem pairedDistance_derivatives :
    let a := x (C.disk i).center - x (C.pos .source)
    let b := x (C.pos .sink) - x (C.disk j).center
    let r := (C.disk i).radius
    let s := (C.disk j).radius
    HasDerivAt (pairedDistance C i j) (y (C.disk j).center / s - y (C.disk i).center / r) 0 ∧
      HasDerivAt (deriv (pairedDistance C i j))
        ((a / r + b / s) ^ 2 / C.L - a / r ^ 2 - b / s ^ 2) 0 := by
  have h := displacement_derivatives C.L_pos (pairedDisplacement_zero C i j)
    (Eventually.of_forall (hasDerivAt_pairedDisplacement C i j))
    (hasDerivAt_pairedVelocity_zero C i j)
  rw [pairedVelocity_zero] at h
  rw [pairedDistance_eq_norm]
  refine ⟨h.1, h.2.congr_deriv ?_⟩
  simp [x, y]
  ring

theorem pairedDistance_derivatives_unit (hu : x (C.pos .source) = 0) (hv : x (C.pos .sink) = 1) :
    let a := x (C.disk i).center
    let b := 1 - x (C.disk j).center
    let r := (C.disk i).radius
    let s := (C.disk j).radius
    HasDerivAt (pairedDistance C i j) (y (C.disk j).center / s - y (C.disk i).center / r) 0 ∧
      HasDerivAt (deriv (pairedDistance C i j))
        ((a / r + b / s) ^ 2 - a / r ^ 2 - b / s ^ 2) 0 := by
  simpa only [C.L_eq, hu, hv, sub_zero, div_one] using pairedDistance_derivatives C i j

theorem paired_cauchySchwarz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r s : ℝ) :
    (a / r + b / s) ^ 2 ≤ (a + b) * (a / r ^ 2 + b / s ^ 2) := by
  apply sub_nonneg.mp
  calc
    0 ≤ a * b * (1 / r - 1 / s) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    _ = (a + b) * (a / r ^ 2 + b / s ^ 2) - (a / r + b / s) ^ 2 := by ring

variable {i j}

theorem pairedDistance_second_neg (hij : i < j) :
    deriv (deriv (pairedDistance C i j)) 0 < 0 := by
  obtain ⟨ha, hb, hab⟩ := paired_rotation_bounds C hij
  rw [(pairedDistance_derivatives C i j).2.deriv, sub_sub, sub_neg, div_lt_iff₀ C.L_pos,
    mul_comm _ C.L]
  exact (paired_cauchySchwarz ha.le hb.le _ _).trans_lt (mul_lt_mul_of_pos_right hab
    (add_pos (div_pos ha (pow_pos (C.disk i).radius_pos 2))
      (div_pos hb (pow_pos (C.disk j).radius_pos 2))))

theorem pairedDistance_not_isLocalMin (hij : i < j) : ¬IsLocalMin (pairedDistance C i j) 0 := by
  have hd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (pairedDistance C i j) t := by
    have h := pairedDistance_zero C i j
    rw [pairedDistance_eq_norm] at h ⊢
    have hn := norm_ne_zero_iff.mp (h.trans_ne C.L_pos.ne')
    filter_upwards [(hasDerivAt_pairedDisplacement C i j 0).continuousAt.eventually_ne hn] with t ht
    exact (hasDerivAt_pairedDisplacement C i j t).differentiableAt.norm ℝ ht
  intro hmin
  apply no_affine_bound_of_second_neg hd (pairedDistance_second_neg C hij) zero_lt_one
    (one_mul _).symm 0
  simp only [zero_mul, add_zero, one_mul]
  exact hmin

end DelaunayChains.SaturatedGates
