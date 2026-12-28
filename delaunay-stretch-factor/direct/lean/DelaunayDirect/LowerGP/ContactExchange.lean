module

public import DelaunayDirect.LowerGP.ContactEstimates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

namespace Ends

variable {α : Type*} (P : Ends α) {ν : ℝ}

def exchange : Ends α := ⟨P.B, P.A⟩

@[simp] theorem exchange_A : P.exchange.A = P.B := rfl

@[simp] theorem exchange_B : P.exchange.B = P.A := rfl

@[simp] theorem exchange_exchange : P.exchange.exchange = P := rfl

theorem upper_exchange (hν : ν = 1 ∨ ν = -1) :
    P.exchange.upper (-ν) = P.upper ν := by
  rcases hν with rfl | rfl <;> norm_num [upper]

theorem lower_exchange (hν : ν = 1 ∨ ν = -1) :
    P.exchange.lower (-ν) = P.lower ν := by
  rcases hν with rfl | rfl <;> norm_num [lower]

@[simp] theorem mean_exchange (H : Ends ℝ) : H.exchange.mean = H.mean := by
  rw [mean, mean, exchange_A, exchange_B, add_comm]

@[simp] theorem midX_exchange (Q : Ends Point) : Q.exchange.midX = Q.midX := by
  rw [midX_eq, midX_eq, exchange_A, exchange_B, add_comm]

@[simp] theorem oppositeAngle_exchange (Q : Ends Point) (p : Point) :
    Q.exchange.oppositeAngle p = Q.oppositeAngle p :=
  EuclideanGeometry.angle_comm ..

theorem Active.exchange {Q : Ends Point} {L θ : ℝ} (E : Q.Active L θ ν) :
    Q.exchange.Active L (-θ) (-ν) := by
  refine ⟨E.length_pos, ?_, ?_⟩
  · rcases E.sign with h | h <;> simp [h]
  rw [exchange_A, exchange_B, ← neg_sub, E.vector, sin_neg, cos_neg]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp

end Ends

namespace ContactFan

variable {R : ODERootData} {B : OrdinaryRun R} (W : OrdinaryPath B) {ℓ₀ : ℝ}
local notation "j" => stop W
local notation "a" => arcsin R.s
local notation "L" => B.length B.stop
local notation "ℓ₁" => OrdinaryRun.scale R ℓ₀ B.z₀
local notation "η" => B.h / ℓ₁

def outPoints : Ends Point := (points W j).exchange

def outLabels : Ends ℝ := (labels W j).exchange

def outAngle : ℝ := -(W.angle B.stop + j * d B)

def precedingAngle : ℝ := (outPoints W).oppositeAngle (points W (j - 1)).B

def nextRun : OrdinaryRun R := ⟨B.h, length B j, R.q⟩

def nextScale (R : ODERootData) (ℓ₀ z₀ : ℝ) : ℝ :=
  OrdinaryRun.scale R ℓ₀ z₀ / (2 * R.s) * R.t_star

theorem nextScale_pos (R : ODERootData) (h₀ : 0 < ℓ₀) (z₀ : ℝ) :
    0 < nextScale R ℓ₀ z₀ := by
  have hs := R.control_order.1.trans R.control_order.2.1
  exact mul_pos (div_pos (OrdinaryRun.scale_pos R h₀ z₀) (mul_pos zero_lt_two hs))
    R.control_order.1

theorem outAngle_sub_q :
    outAngle W - R.q = -((W.angle B.stop - R.p) + (j * d B - (R.s + R.t_star))) := by
  unfold outAngle ODERootData.q ODE.q
  ring

section

variable (V : B.Valid ℓ₀)
include V

theorem out_active : (outPoints W).Active (length B j) (outAngle W) (-W.ν) :=
  (active W V le_rfl).exchange

theorem precedingAngle_eq : precedingAngle W = a - j * d B := by
  rw [precedingAngle, outPoints, Ends.oppositeAngle_exchange, last_angle W V]

variable (hsmall : 3 * (B.h / OrdinaryRun.scale R ℓ₀ B.z₀) ≤ arcsin R.t_star)
include hsmall

theorem out_slack_bounds :
    let r := (outLabels W).slack (length B j)
    0 ≤ r ∧ r < B.h + length B j - length B (j + 1) ∧
      B.h + length B j - length B (j + 1) < 2 * B.h := by
  have hf := next_label_fails_of_small W V hsmall
  rw [labels_succ, Ends.advance] at hf
  have hl : length B j - B.h < length B (j + 1) :=
    ((step V).fanLength_succ_mem (next_angle_lt W V hsmall)).1
  dsimp only [outLabels, Ends.slack, Ends.exchange_A, Ends.exchange_B]
  exact ⟨sub_nonneg.mpr (stop_greatest W V).1.2, by linarith only [hf], by linarith only [hl]⟩

theorem out_slack_mem : (outLabels W).slack (length B j) ∈ Ico 0 (2 * B.h) := by
  obtain ⟨hl, hm, hu⟩ := out_slack_bounds W V hsmall
  exact ⟨hl, hm.trans hu⟩

def nextPath : OrdinaryPath (nextRun W) where
  P₀ := outPoints W
  H₀ := outLabels W
  θ₀ := outAngle W
  ν := -W.ν
  active₀ := out_active W V
  slack₀ := out_slack_mem W V hsmall

theorem abs_outAngle_sub_q_lt {A : ℝ} (h₀ : |W.θ₀ - B.z₀| ≤ A * B.h) :
    |outAngle W - R.q| < (A + OrdinaryRun.angleDriftBound R ℓ₀ B.z₀ + 6 / ℓ₁) * B.h := by
  rw [outAngle_sub_q, abs_neg]
  refine (abs_add_le _ _).trans_lt ((add_lt_add (W.abs_angle_stop_sub_p_lt V h₀)
    (abs_angle_sub_root_lt W V hsmall)).trans_eq ?_)
  ring

theorem abs_precedingAngle_sub_lt : |precedingAngle W - arcsin R.t_star| < 5 * η := by
  rw [precedingAngle_eq W V, ← param_sub_root R, sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_angle_sub_root_lt W V hsmall

theorem abs_sin_sub_t_lt : |sin (a - j * d B) - R.t_star| < 5 * η := by
  have he := abs_precedingAngle_sub_lt W V hsmall
  rw [precedingAngle_eq W V] at he
  have hs := (abs_sin_sub_sin_le _ _).trans_lt he
  rwa [sin_arcsin' (mem_Icc_of_Ioo (abs_lt.mp R.controls_abs.2))] at hs

theorem abs_length_sub_lt :
    |length B j - L * (R.t_star / R.s)| < 10 / (R.s * ℓ₁) * B.h := by
  have hp := mul_pos zero_lt_two (radius_pos V)
  have he : L * (R.t_star / R.s) = 2 * radius B * R.t_star := by
    rw [two_mul_radius, div_mul_eq_mul_div, mul_div_assoc]
  calc
    _ = 2 * radius B * |sin (a - j * d B) - R.t_star| := by
      rw [length_eq_radius_mul_sin, he, ← mul_sub, abs_mul, abs_of_pos hp]
    _ < 2 * radius B * (5 * η) :=
      mul_lt_mul_of_pos_left (abs_sin_sub_t_lt W V hsmall) hp
    _ ≤ 2 * (1 / R.s) * (5 * η) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (radius_mem V).2 zero_le_two)
      (mul_nonneg (by norm_num) (div_pos V.mesh.1 V.initial.scale_pos).le)
    _ = _ := by ring

theorem next_length_mem (ht : 5 * η ≤ R.t_star / 2) :
    length B j ∈ Icc (nextScale R ℓ₀ B.z₀) 2 := by
  have he := (abs_lt.mp (abs_sin_sub_t_lt W V hsmall)).1
  refine ⟨?_, (length_mem W V le_rfl).2.trans (V.length_mem le_rfl).2⟩
  rw [length_eq_radius_mul_sin, mul_comm 2, mul_assoc]
  exact mul_le_mul (radius_mem V).1 (by linarith only [he, ht])
    R.control_order.1.le (radius_pos V).le

theorem precedingAngle_lt {b : ℝ} (hgap : 5 * η ≤ b - arcsin R.t_star) :
    precedingAngle W < b :=
  (sub_lt_sub_iff_right _).mp ((abs_lt.mp (abs_precedingAngle_sub_lt W V hsmall)).2.trans_le hgap)

theorem next_hinge_strict {ℓ : ℝ} (V' : (nextRun W).Valid ℓ) (hne : 1 ≤ (nextRun W).stop)
    (ha : precedingAngle W < arcsin (R.sigma R.q)) :
    precedingAngle W + (outPoints W).oppositeAngle ((nextPath W V hsmall).points 1).B < π := by
  have ho := (nextPath W V hsmall).oppositeAngle_old V' (show 0 < (nextRun W).stop from hne)
  rw [OrdinaryPath.move_zero, OrdinaryPath.points_zero, OrdinaryRun.phase_zero] at ho
  change (outPoints W).oppositeAngle ((nextPath W V hsmall).points 1).B =
    π - arcsin (R.sigma R.q) at ho
  rw [ho, ← lt_sub_iff_add_lt, sub_sub_cancel]
  exact ha

end

private theorem eventually_ratio_le {ℓ c b : ℝ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, c * (h / ℓ) ≤ b := by
  filter_upwards [Ioc_mem_nhdsGT (div_pos (mul_pos hb hℓ) hc)] with h hh
  rw [← mul_div_assoc, div_le_iff₀ hℓ]
  exact (le_div_iff₀' hc).mp hh.2

theorem eventually_exchange (C : DirectLowerNumericCert R) {z₀ ℓ₀ : ℝ}
    (hz : z₀ ∈ Ico (-R.D) R.p) (h₀ : 0 < ℓ₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L₀ ∈ Icc ℓ₀ 2,
      let B : OrdinaryRun R := ⟨h, L₀, z₀⟩
      ∃ (V : B.Valid ℓ₀) (hsmall : 3 * (h / OrdinaryRun.scale R ℓ₀ z₀) ≤ arcsin R.t_star),
        1 ≤ B.stop ∧ ∀ W : OrdinaryPath B,
          let T := nextRun W
          let Y := nextPath W V hsmall
          entryAngleSum W < π ∧ T.Valid (nextScale R ℓ₀ z₀) ∧ 1 ≤ T.stop ∧
            precedingAngle W < arcsin (R.sigma R.q) ∧ precedingAngle W < 0.68 ∧
            precedingAngle W + (outPoints W).oppositeAngle (Y.points 1).B < π := by
  have hs := OrdinaryRun.scale_pos R h₀ z₀
  have hq : R.q ∈ Ico (-R.D) R.p := ⟨R.phase_order.1.le, R.phase_order.2.1⟩
  have hgap := sub_pos.mpr (lt_min C.exchange_lt_ordinary R.lower_entry_angles.2.1)
  have h₃ : (0 : ℝ) < 3 := by norm_num
  have h₅ : (0 : ℝ) < 5 := by norm_num
  filter_upwards [eventually_entry C hz h₀,
    OrdinaryRun.eventually_valid C hq (nextScale_pos R h₀ z₀),
    eventually_ratio_le hs h₃ (arcsin_pos.mpr R.control_order.1),
    eventually_ratio_le hs h₅ (half_pos R.control_order.1),
    eventually_ratio_le hs h₅ hgap] with h he hn hsmall ht hg
  intro L₀ hL
  obtain ⟨V, hne, _, hw⟩ := he L₀ hL
  refine ⟨V, hsmall, hne, ?_⟩
  intro W
  obtain ⟨V', hne'⟩ := hn _ (next_length_mem W V hsmall ht)
  obtain ⟨ho, hc⟩ := lt_min_iff.mp (precedingAngle_lt W V hsmall hg)
  exact ⟨(hw W).1, V', hne', ho, hc, next_hinge_strict W V hsmall V' hne' ho⟩

end ContactFan

end DelaunayDirect.LowerGP
