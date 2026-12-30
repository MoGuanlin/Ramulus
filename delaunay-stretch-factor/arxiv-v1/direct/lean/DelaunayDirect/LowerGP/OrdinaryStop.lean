module

public import DelaunayDirect.LowerGP.OrdinaryStep
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology OrdinaryStep

structure OrdinaryRun (R : ODERootData) where
  h : ℝ
  L₀ : ℝ
  z₀ : ℝ

namespace OrdinaryRun

def scale (R : ODERootData) (ℓ₀ z₀ : ℝ) : ℝ :=
  ℓ₀ * exp (-(2 * (R.p - z₀) / 0.55))

theorem scale_pos (R : ODERootData) {ℓ₀ : ℝ} (h₀ : 0 < ℓ₀) (z₀ : ℝ) :
    0 < scale R ℓ₀ z₀ := mul_pos h₀ (exp_pos _)

def gain (h : ℝ) : ℝ := 0.55 * √(1 - 0.89 ^ 2) * h / 2

theorem gain_pos {h : ℝ} (hh : 0 < h) : 0 < gain h :=
  half_pos (mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr (by norm_num))) hh)

variable {R : ODERootData} (B : OrdinaryRun R)

def state : ℕ → ℝ × ℝ
  | 0 => (B.L₀, B.z₀)
  | i + 1 =>
    let s := state i
    (nextLength B.h s.1 (param R s.2), s.2 + phaseInc R B.h s.1 s.2)

def length (i : ℕ) : ℝ := (B.state i).1

def phase (i : ℕ) : ℝ := (B.state i).2

@[simp] theorem length_zero : B.length 0 = B.L₀ := rfl

@[simp] theorem phase_zero : B.phase 0 = B.z₀ := rfl

theorem length_succ (i : ℕ) :
    B.length (i + 1) = nextLength B.h (B.length i) (param R (B.phase i)) := rfl

theorem phase_succ (i : ℕ) :
    B.phase (i + 1) = B.phase i + phaseInc R B.h (B.length i) (B.phase i) := rfl

def accepted : Set ℕ := {n | ∀ i < n, Accepts R B.h (B.length i) (B.phase i)}

def stop : ℕ := sSup B.accepted

variable {i j : ℕ}

theorem zero_mem : 0 ∈ B.accepted := fun _ hi => (Nat.not_lt_zero _ hi).elim

theorem mem_of_le (hj : j ∈ B.accepted) (hij : i ≤ j) : i ∈ B.accepted :=
  fun k hk => hj k (hk.trans_le hij)

theorem succ_mem_iff :
    i + 1 ∈ B.accepted ↔ i ∈ B.accepted ∧ Accepts R B.h (B.length i) (B.phase i) := by
  refine ⟨fun hi => ⟨B.mem_of_le hi (Nat.le_succ i), hi i (Nat.lt_succ_self i)⟩, ?_⟩
  rintro ⟨hi, ha⟩ j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
  · exact hi j h
  · exact ha

structure Valid (ℓ₀ : ℝ) : Prop where
  cert : DirectLowerNumericCert R
  phase₀ : B.z₀ ∈ Ico (-R.D) R.p
  base_pos : 0 < ℓ₀
  length₀ : B.L₀ ∈ Icc ℓ₀ 2
  mesh : B.h ∈ Ioo 0 (scale R ℓ₀ B.z₀ / 4)

namespace Valid

variable {B} {ℓ₀ : ℝ} (V : B.Valid ℓ₀)
local notation "ℓ₁" => scale R ℓ₀ B.z₀
include V

theorem length₀_pos : 0 < B.L₀ := V.base_pos.trans_le V.length₀.1

private theorem scale_le_of_log {L z : ℝ} (hL : 0 < L) (hz : z ≤ R.p)
    (hl : log (B.L₀ / L) ≤ 2 * (z - B.z₀) / 0.55) : ℓ₁ ≤ L := by
  have hu : log (B.L₀ / L) ≤ 2 * (R.p - B.z₀) / 0.55 :=
    hl.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub hz le_rfl) zero_le_two) (by norm_num))
  have he := (log_le_iff_le_exp (div_pos V.length₀_pos hL)).mp hu
  rw [scale, exp_neg, ← div_eq_mul_inv, div_le_comm₀ (exp_pos _) hL]
  exact (div_le_div_of_nonneg_right V.length₀.1 hL.le).trans he

theorem initial : OrdinaryStep R B.h ℓ₁ B.L₀ B.z₀ :=
  ⟨Ico_subset_Icc_self V.phase₀, ⟨V.scale_le_of_log V.length₀_pos V.phase₀.2.le
    (by simp), V.length₀.2⟩, V.mesh⟩

private theorem log_succ (S : OrdinaryStep R B.h ℓ₁ (B.length i) (B.phase i))
    (hl : log (B.L₀ / B.length i) ≤ 2 * (B.phase i - B.z₀) / 0.55) :
    log (B.L₀ / B.length (i + 1)) ≤ 2 * (B.phase (i + 1) - B.z₀) / 0.55 := by
  have hd := S.log_le V.cert
  rw [log_div V.length₀_pos.ne' S.step.length_pos.ne'] at hl
  rw [log_div S.step.length_pos.ne' S.step.nextLength_pos.ne'] at hd
  rw [length_succ, phase_succ, log_div V.length₀_pos.ne' S.step.nextLength_pos.ne']
  have hsum := add_le_add hl hd
  rw [sub_add_sub_cancel, ← add_div, ← mul_add, ← add_sub_right_comm] at hsum
  exact hsum

theorem prefix_bounds (hi : i ∈ B.accepted) :
    OrdinaryStep R B.h ℓ₁ (B.length i) (B.phase i) ∧
      log (B.L₀ / B.length i) ≤ 2 * (B.phase i - B.z₀) / 0.55 := by
  induction i with
  | zero => exact ⟨V.initial, by simp⟩
  | succ i ih =>
    obtain ⟨hp, ha⟩ := B.succ_mem_iff.mp hi
    obtain ⟨S, hl⟩ := ih hp
    have hz := S.next_phase_mem ha
    have hl' := V.log_succ S hl
    have hlo := V.scale_le_of_log S.step.nextLength_pos hz.2 hl'
    have hhi := S.step.nextLength_mem.2.le.trans S.length.2
    exact ⟨⟨hz, ⟨hlo, hhi⟩, V.mesh⟩, hl'⟩

theorem phase_gain (hi : i ∈ B.accepted) : i * gain B.h ≤ B.phase i - B.z₀ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp := B.mem_of_le hi (Nat.le_succ i)
    have hd := (V.prefix_bounds hp).1.phaseInc_lower V.cert
    rw [Nat.cast_succ, add_mul, one_mul, phase_succ, add_sub_right_comm]
    exact add_le_add (ih hp) hd

theorem count_le (hi : i ∈ B.accepted) : (i : ℝ) ≤ (R.p - B.z₀) / gain B.h :=
  (le_div_iff₀ (gain_pos V.mesh.1)).mpr ((V.phase_gain hi).trans
    (sub_le_sub (V.prefix_bounds hi).1.phase.2 le_rfl))

theorem accepted_finite : B.accepted.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((R.p - B.z₀) / gain B.h)
  exact (finite_Iic n).subset fun _ hi => Nat.cast_le.mp ((V.count_le hi).trans hn)

theorem stop_greatest : IsGreatest B.accepted B.stop :=
  Set.Nonempty.isGreatest_csSup ⟨0, B.zero_mem⟩ V.accepted_finite

theorem mem_iff_le_stop : i ∈ B.accepted ↔ i ≤ B.stop :=
  ⟨fun hi => V.stop_greatest.2 hi, B.mem_of_le V.stop_greatest.1⟩

theorem ordinaryStep (hi : i ≤ B.stop) :
    OrdinaryStep R B.h ℓ₁ (B.length i) (B.phase i) :=
  (V.prefix_bounds (V.mem_iff_le_stop.mpr hi)).1

theorem length_mem (hi : i ≤ B.stop) : B.length i ∈ Icc ℓ₁ 2 :=
  (V.ordinaryStep hi).length

theorem phase_strictMonoOn : StrictMonoOn B.phase (Iic B.stop) :=
  strictMonoOn_Iic_of_lt_succ fun i hi =>
    lt_add_of_pos_right (B.phase i) (V.ordinaryStep hi.le).phaseInc_pos

theorem length_strictAntiOn : StrictAntiOn B.length (Iic B.stop) :=
  strictAntiOn_Iic_of_succ_lt fun _ hi => (V.ordinaryStep hi.le).step.nextLength_mem.2

theorem phase_mem (hi : i ≤ B.stop) : B.phase i ∈ Icc B.z₀ R.p :=
  ⟨V.phase_strictMonoOn.monotoneOn (show 0 ∈ Iic B.stop from Nat.zero_le _) hi
    (Nat.zero_le i), (V.ordinaryStep hi).phase.2⟩

theorem accepts_of_lt_stop (hi : i < B.stop) :
    Accepts R B.h (B.length i) (B.phase i) := V.stop_greatest.1 i hi

theorem reject_stop : ¬ Accepts R B.h (B.length B.stop) (B.phase B.stop) := by
  intro ha
  exact Nat.not_succ_le_self _ (V.stop_greatest.2 (B.succ_mem_iff.mpr ⟨V.stop_greatest.1, ha⟩))

theorem gap_mem : R.p - B.phase B.stop ∈ Ico 0 (B.h / ℓ₁) :=
  (V.ordinaryStep le_rfl).gap_of_reject V.reject_stop

theorem one_le_stop (hh : B.h / ℓ₁ ≤ R.p - B.z₀) : 1 ≤ B.stop := by
  apply V.stop_greatest.2
  apply B.succ_mem_iff.mpr
  exact ⟨B.zero_mem, V.initial.accepts_iff.mpr
    (le_sub_iff_add_le'.mp (V.initial.phaseInc_le.trans hh))⟩

end Valid

theorem eventually_valid (C : DirectLowerNumericCert R) {z₀ ℓ₀ : ℝ}
    (hz : z₀ ∈ Ico (-R.D) R.p) (h₀ : 0 < ℓ₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L₀ ∈ Icc ℓ₀ 2,
      let B : OrdinaryRun R := ⟨h, L₀, z₀⟩
      B.Valid ℓ₀ ∧ 1 ≤ B.stop := by
  have hs := scale_pos R h₀ z₀
  filter_upwards [Ioo_mem_nhdsGT (div_pos hs (by norm_num : (0 : ℝ) < 4)),
    Ioc_mem_nhdsGT (mul_pos (sub_pos.mpr hz.2) hs)] with h hh hp
  intro L₀ hL
  have V : Valid (R := R) ⟨h, L₀, z₀⟩ ℓ₀ := ⟨C, hz, h₀, hL, hh⟩
  exact ⟨V, V.one_le_stop ((div_le_iff₀ hs).mpr hp.2)⟩

end OrdinaryRun

end DelaunayDirect.LowerGP
