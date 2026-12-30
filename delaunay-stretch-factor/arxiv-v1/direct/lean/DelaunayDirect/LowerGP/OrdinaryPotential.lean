module

public import DelaunayDirect.LowerGP.OrdinaryMidpoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

def phaseBound (R : ODERootData) (g : ℝ → ℝ) : ℝ :=
  max 1 (sSup ((fun z => |g z|) '' Icc (-R.D) R.p))

theorem phaseBound_pos (R : ODERootData) (g : ℝ → ℝ) : 0 < phaseBound R g :=
  zero_lt_one.trans_le (le_max_left _ _)

variable {R : ODERootData} {z y : ℝ}

theorem abs_le_phaseBound {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-R.D) R.p))
    (hz : z ∈ Icc (-R.D) R.p) : |g z| ≤ phaseBound R g :=
  (le_csSup (isCompact_Icc.bddAbove_image hg.abs) (mem_image_of_mem _ hz)).trans (le_max_right _ _)

theorem abs_sub_le_phaseBound {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc (-R.D) R.p, HasDerivAt g (g' t) t)
    (hc : ContinuousOn g' (Icc (-R.D) R.p))
    (hz : z ∈ Icc (-R.D) R.p) (hy : y ∈ Icc (-R.D) R.p) :
    |g y - g z| ≤ phaseBound R g' * |y - z| := by
  simp only [← Real.norm_eq_abs]
  refine (convex_Icc (-R.D) R.p).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := g')
    (fun t ht => (hg t ht).hasDerivWithinAt) ?_ hz hy
  intro t ht
  rw [Real.norm_eq_abs]
  exact abs_le_phaseBound hc ht

theorem continuousOn_slope (R : ODERootData) : ContinuousOn R.slope (Icc (-R.D) R.p) :=
  fun _ ht => (R.hasDerivAt_slope ht).continuousAt.continuousWithinAt

theorem continuousOn_fSecond (R : ODERootData) : ContinuousOn R.fSecond (Icc (-R.D) R.p) := by
  have hσ : ContinuousOn R.sigma (Icc (-R.D) R.p) :=
    fun t ht => (R.ode t ht).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun t => ODE.c (R.sigma t)) (Icc (-R.D) R.p) :=
    (continuousOn_const.sub (hσ.pow 2)).sqrt
  have hFz : ContinuousOn (fun t => ODE.Fz R.U_star t (R.sigma t)) (Icc (-R.D) R.p) :=
    continuousOn_const.mul (((hσ.mul continuous_sin.continuousOn).div hc
      (fun _ ht => (ODE.c_pos (R.abs_sigma_lt ht)).ne')).add (hc.mul continuous_cos.continuousOn))
  exact ((continuousOn_slope R).sub hFz).div hσ fun t ht => (R.state t ht).1.ne'

theorem abs_f_sub_le (hz : z ∈ Icc (-R.D) R.p) (hy : y ∈ Icc (-R.D) R.p) :
    |R.f y - R.f z| ≤ phaseBound R R.slope * |y - z| :=
  abs_sub_le_phaseBound (fun _ ht => R.hasDerivAt_f ht) (continuousOn_slope R) hz hy

theorem abs_slope_sub_le (hz : z ∈ Icc (-R.D) R.p) (hy : y ∈ Icc (-R.D) R.p) :
    |R.slope y - R.slope z| ≤ phaseBound R R.fSecond * |y - z| :=
  abs_sub_le_phaseBound (fun _ ht => R.hasDerivAt_slope ht) (continuousOn_fSecond R) hz hy

theorem abs_F_le_phaseBound (hz : z ∈ Icc (-R.D) R.p) :
    |ODE.F R.U_star z (R.sigma z)| ≤ phaseBound R (fun t => ODE.F R.U_star t (R.sigma t)) := by
  refine abs_le_phaseBound (g := fun t => ODE.F R.U_star t (R.sigma t)) ?_ hz
  exact fun t ht => (ODE.hasDerivAt_F_path R.U_star (hasDerivAt_id' t) (R.ode t ht)
    (R.abs_sigma_lt ht)).continuousAt.continuousWithinAt

def potentialErrorBound (R : ODERootData) : ℝ :=
  (phaseBound R R.fSecond + phaseBound R R.slope +
    phaseBound R (fun t => ODE.F R.U_star t (R.sigma t))) / 2

theorem potentialErrorBound_pos (R : ODERootData) : 0 < potentialErrorBound R :=
  half_pos (add_pos (add_pos (phaseBound_pos _ _) (phaseBound_pos _ _)) (phaseBound_pos _ _))

namespace OrdinaryStep

variable {h ℓ L : ℝ} (S : OrdinaryStep R h ℓ L z)
local notation "x" => R.sigma z
local notation "a" => param R z
local notation "Δz" => phaseInc R h L z
local notation "Δf" => R.f (z + Δz) - R.f z
local notation "ΔP" => nextLength h L a / 2 * R.f (z + Δz) - L / 2 * R.f z
local notation "F" => ODE.F R.U_star z x
local notation "η" => h / ℓ
include S

theorem exists_potential_inc_error_eq (hp : Accepts R h L z) :
    ∃ y ∈ Ioo z (z + Δz), ΔP + loss h L a / 2 * F =
      loss h L a / 2 * (x * (R.slope y - R.slope z) - Δf) := by
  have hs := S.phaseInterval_subset hp
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope R.f R.slope
    (lt_add_of_pos_right z S.phaseInc_pos)
    (fun _ ht => (R.hasDerivAt_f (hs ht)).continuousAt.continuousWithinAt)
    (fun _ ht => R.hasDerivAt_f (hs (Ioo_subset_Icc_self ht)))
  rw [add_sub_cancel_left] at he
  have hsec : L * Δf = x * loss h L a * R.slope y := by
    rw [← (eq_div_iff S.phaseInc_pos.ne').mp he, mul_comm (R.slope y), ← mul_assoc,
      S.mul_phaseInc]
  have ht := R.tangent S.phase
  rw [(R.hasDerivAt_f S.phase).deriv] at ht
  refine ⟨y, hy, ?_⟩
  rw [← ht]
  unfold loss at hsec ⊢
  linear_combination hsec / 2

private theorem abs_potential_remainder_le (hp : Accepts R h L z) (hy : y ∈ Ioo z (z + Δz)) :
    |x * (R.slope y - R.slope z) - Δf| ≤
      (phaseBound R R.fSecond + phaseBound R R.slope) * η := by
  have hy' := S.phaseInterval_subset hp (Ioo_subset_Icc_self hy)
  have hyz : |y - z| ≤ η := by
    rw [abs_of_pos (sub_pos.mpr hy.1)]
    exact (sub_lt_iff_lt_add'.mpr hy.2).le.trans S.phaseInc_le
  rw [add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (R.abs_sigma_lt S.phase).le).trans
      ((abs_slope_sub_le S.phase hy').trans (mul_le_mul_of_nonneg_left hyz (phaseBound_pos _ _).le))
  · refine (abs_f_sub_le S.phase (S.next_phase_mem hp)).trans ?_
    rw [add_sub_cancel_left, abs_of_pos S.phaseInc_pos]
    exact mul_le_mul_of_nonneg_left S.phaseInc_le (phaseBound_pos _ _).le

theorem abs_potential_inc_error_le_of_loss (hp : Accepts R h L z) {u : ℝ}
    (hu : |loss h L a - u| ≤ h * η) :
    |ΔP + u / 2 * F| ≤ potentialErrorBound R * h ^ 2 / ℓ := by
  obtain ⟨y, hy, he⟩ := S.exists_potential_inc_error_eq hp
  have hu' : ΔP + u / 2 * F = (ΔP + loss h L a / 2 * F) - (loss h L a - u) / 2 * F := by
    ring
  rw [hu', he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (half_pos S.step.loss_mem.1), abs_mul, abs_div,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have h₁ := mul_le_mul (div_le_div_of_nonneg_right S.step.loss_mem.2.le zero_le_two)
    (S.abs_potential_remainder_le hp hy) (abs_nonneg _) (half_pos S.mesh.1).le
  have h₂ := mul_le_mul (div_le_div_of_nonneg_right hu zero_le_two) (abs_F_le_phaseBound S.phase)
    (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans hu) zero_le_two)
  exact (add_le_add h₁ h₂).trans_eq (by unfold potentialErrorBound; ring)

theorem abs_potential_inc_error_le (hp : Accepts R h L z) :
    |ΔP + h * ODE.c x / 2 * F| ≤ potentialErrorBound R * h ^ 2 / ℓ :=
  S.abs_potential_inc_error_le_of_loss hp S.abs_loss_error_le

end OrdinaryStep

namespace OrdinaryRun.Valid

variable {B : OrdinaryRun R} {ℓ₀ : ℝ} (V : B.Valid ℓ₀) {i : ℕ}
local notation "ℓ₁" => scale R ℓ₀ B.z₀
local notation "x" => R.sigma (B.phase i)
local notation "F" => ODE.F R.U_star (B.phase i) x
local notation "ΔP" => B.length (i + 1) / 2 * R.f (B.phase (i + 1)) -
  B.length i / 2 * R.f (B.phase i)
include V

theorem abs_potential_inc_error_le (hi : i < B.stop) :
    |ΔP + B.h * ODE.c x / 2 * F| ≤ potentialErrorBound R * B.h ^ 2 / ℓ₁ :=
  (V.ordinaryStep hi.le).abs_potential_inc_error_le (V.accepts_of_lt_stop hi)

end OrdinaryRun.Valid

end DelaunayDirect.LowerGP
