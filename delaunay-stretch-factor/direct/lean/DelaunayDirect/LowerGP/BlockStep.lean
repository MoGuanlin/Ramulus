module

public import DelaunayDirect.LowerGP.ContactEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

variable {R : ODERootData}

structure BlockBounds (R : ODERootData) where
  z₀ : ℝ
  phase_mem : z₀ ∈ Ico (-R.D) R.p
  ℓ₀ : ℝ
  scale_pos : 0 < ℓ₀
  angleCoeff : ℝ
  energyCoeff : ℝ
  width : ℝ
  widthCoeff : ℝ

namespace BlockBounds

def initial (R : ODERootData) : BlockBounds R where
  z₀ := -R.D
  phase_mem := ⟨le_rfl, R.phase_order.1.trans R.phase_order.2.1⟩
  ℓ₀ := 1
  scale_pos := one_pos
  angleCoeff := 1
  energyCoeff := 1 + R.U_star
  width := R.D
  widthCoeff := 1

variable (b : BlockBounds R)

def next : BlockBounds R where
  z₀ := R.q
  phase_mem := ⟨R.phase_order.1.le, R.phase_order.2.1⟩
  ℓ₀ := ContactFan.nextScale R b.ℓ₀ b.z₀
  scale_pos := ContactFan.nextScale_pos R b.scale_pos b.z₀
  angleCoeff := b.angleCoeff + OrdinaryRun.angleDriftBound R b.ℓ₀ b.z₀ +
    6 / OrdinaryRun.scale R b.ℓ₀ b.z₀
  energyCoeff := b.energyCoeff + (ContactFan.energyDriftBound R b.ℓ₀ b.z₀ b.angleCoeff +
    OrdinaryRun.energyDriftBound R b.ℓ₀ b.z₀ b.angleCoeff)
  width := b.width * (R.t_star / R.s)
  widthCoeff := b.widthCoeff * (R.t_star / R.s) + 5 / (R.s * OrdinaryRun.scale R b.ℓ₀ b.z₀)

abbrev run (h L : ℝ) : OrdinaryRun R := ⟨h, L, b.z₀⟩

structure Entry {h L : ℝ} (W : OrdinaryPath (b.run h L)) : Prop where
  valid : (b.run h L).Valid b.ℓ₀
  nonempty : 1 ≤ (b.run h L).stop
  angle : |W.θ₀ - b.z₀| ≤ b.angleCoeff * h
  energy : |W.energyAt 0| ≤ b.energyCoeff * h
  mean : R.D - h < W.H₀.mean
  width : L / 2 ≤ b.width + b.widthCoeff * h

end BlockBounds

namespace InitialFan

variable (R : ODERootData) {h : ℝ} (hh : h ∈ Ioc 0 (1 / 2))
local notation "m" => stop h

def firstPath : OrdinaryPath ((BlockBounds.initial R).run h (length h m)) where
  P₀ := points h m
  H₀ := labels h m
  θ₀ := -(m * d h)
  ν := 1
  active₀ := active hh le_rfl
  slack₀ := stop_slack hh

@[simp] theorem firstPath_sign : (firstPath R hh).ν = 1 := rfl

theorem firstPath_entry (V : ((BlockBounds.initial R).run h (length h m)).Valid 1)
    (hne : 1 ≤ ((BlockBounds.initial R).run h (length h m)).stop) :
    (BlockBounds.initial R).Entry (firstPath R hh) := by
  refine ⟨V, hne, ?_, abs_energy_le R hh, ?_, ?_⟩
  · exact (abs_phase_error_le R hh).trans_eq (one_mul h).symm
  · change R.D - h < (labels h m).mean
    linarith only [(mean_sub_D_mem R hh).1]
  · change length h m / 2 ≤ R.D + 1 * h
    linarith only [le_of_abs_le (abs_length_sub_le R hh)]

theorem eventually_firstPath (C : DirectLowerNumericCert R) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ hh : h ∈ Ioc 0 (1 / 2),
      let W := firstPath R hh
      (BlockBounds.initial R).Entry W ∧ W.P₀.oppositeAngle (points h (stop h - 1)).A +
        W.P₀.oppositeAngle (W.points 1).B < π := by
  filter_upwards [Ioc_mem_nhdsGT (half_pos (zero_lt_one : (0 : ℝ) < 1)),
    eventually_first_entry R, OrdinaryRun.eventually_valid C (BlockBounds.initial R).phase_mem
      (BlockBounds.initial R).scale_pos] with h hh he hv
  obtain ⟨V, hn⟩ := hv _ (length_mem hh le_rfl)
  refine ⟨hh, firstPath_entry R hh V hn, ?_⟩
  rw [OrdinaryPath.points_succ, OrdinaryPath.move_zero]
  exact he.2.2.2

end InitialFan

namespace ContactFan

variable {B : OrdinaryRun R} (W : OrdinaryPath B) {ℓ₀ : ℝ}
local notation "j" => stop W
local notation "ℓ₁" => OrdinaryRun.scale R ℓ₀ B.z₀

theorem out_mean_eq :
    (outLabels W).mean = W.H₀.mean + (B.stop + j : ℕ) * B.h / 2 := by
  rw [eq_add_of_sub_eq' (mean_inc W), W.mean_eq, Nat.cast_add, add_mul, add_div, add_assoc]

variable (V : B.Valid ℓ₀)
include V

theorem mean_lt_out : W.H₀.mean < (outLabels W).mean := by
  rw [out_mean_eq]
  exact lt_add_of_pos_right _ (half_pos (mul_pos
    (Nat.cast_pos.mpr (Nat.add_pos_right _ (one_le_stop W V))) V.mesh.1))

variable (hsmall : 3 * (B.h / OrdinaryRun.scale R ℓ₀ B.z₀) ≤ arcsin R.t_star)
include hsmall

@[simp] theorem nextPath_sign : (nextPath W V hsmall).ν = -W.ν := rfl

theorem next_length_lt_entry :
    (nextRun W).L₀ < B.L₀ * (R.t_star / R.s) + 10 / (R.s * ℓ₁) * B.h := by
  have hL : B.length B.stop ≤ B.L₀ :=
    V.length_strictAntiOn.antitoneOn (show 0 ∈ Iic B.stop from Nat.zero_le _)
      self_mem_Iic (Nat.zero_le _)
  have ht := R.lower_controls.2.2.2.2.1
  exact (sub_lt_iff_lt_add'.mp (abs_lt.mp (abs_length_sub_lt W V hsmall)).2).trans_le
    (add_le_add (mul_le_mul_of_nonneg_right hL ht.le) le_rfl)

end ContactFan

namespace BlockBounds

open ContactFan

variable {b : BlockBounds R} {h L : ℝ} {W : OrdinaryPath (b.run h L)}
local notation "ℓ₁" => OrdinaryRun.scale R b.ℓ₀ b.z₀
local notation "ρ" => (R.t_star / R.s)

namespace Entry

variable (H : b.Entry W) (hsmall : 3 * (h / OrdinaryRun.scale R b.ℓ₀ b.z₀) ≤ arcsin R.t_star)
include H hsmall

theorem next_width : (nextRun W).L₀ / 2 ≤ b.next.width + b.next.widthCoeff * h := by
  calc
    _ ≤ (L * ρ + 10 / (R.s * ℓ₁) * h) / 2 :=
      div_le_div_of_nonneg_right (next_length_lt_entry W H.valid hsmall).le zero_le_two
    _ = L / 2 * ρ + 5 / (R.s * ℓ₁) * h := by ring
    _ ≤ (b.width + b.widthCoeff * h) * ρ + 5 / (R.s * ℓ₁) * h :=
      add_le_add (mul_le_mul_of_nonneg_right H.width R.lower_controls.2.2.2.2.1.le) le_rfl
    _ = _ := by unfold next; ring

theorem exchange (V' : (nextRun W).Valid b.next.ℓ₀) (hne : 1 ≤ (nextRun W).stop) :
    b.next.Entry (nextPath W H.valid hsmall) := by
  refine ⟨V', hne, (abs_outAngle_sub_q_lt W H.valid hsmall H.angle).le, ?_,
    H.mean.trans (mean_lt_out W H.valid), H.next_width hsmall⟩
  have he := abs_outEnergy_sub_entry_le W H.valid hsmall H.angle
  change |(nextPath W H.valid hsmall).energyAt 0| ≤ b.next.energyCoeff * h
  rw [nextPath_energyAt_zero W H.valid hsmall]
  exact (sub_le_iff_le_add'.mp (abs_sub_abs_le_abs_sub _ _)).trans
    ((add_le_add H.energy he).trans_eq (add_mul ..).symm)

end Entry

structure Transition (H : b.Entry W) : Prop where
  small : 3 * (h / ℓ₁) ≤ arcsin R.t_star
  contact_strict : entryAngleSum W < π
  below_limit : precedingAngle W < 0.68
  next_strict : precedingAngle W +
    (outPoints W).oppositeAngle ((nextPath W H.valid small).points 1).B < π
  entry : b.next.Entry (nextPath W H.valid small)

theorem eventually_transition (C : DirectLowerNumericCert R) (b : BlockBounds R) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {L : ℝ} {W : OrdinaryPath (b.run h L)}
      (H : b.Entry W), Transition H := by
  filter_upwards [eventually_exchange C b.phase_mem b.scale_pos] with h he
  intro L W H
  obtain ⟨_, hs, _, hw⟩ := he L H.valid.length₀
  obtain ⟨hc, V', hn, _, hb, hg⟩ := hw W
  exact ⟨hs, hc, hb, hg, H.exchange hs V' hn⟩

end BlockBounds

end DelaunayDirect.LowerGP
