module

public import DelaunayDirect.LowerGP.Fan
public import DelaunayDirect.LowerGP.OrdinaryPath
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

variable {R : ODERootData} {B : OrdinaryRun R} {ℓ₀ : ℝ}

namespace OrdinaryRun.Valid

variable (V : B.Valid ℓ₀)
local notation "ℓ₁" => scale R ℓ₀ B.z₀
include V

theorem last_phase_gap_mem (hne : 1 ≤ B.stop) :
    R.p - B.phase (B.stop - 1) ∈ Ioo 0 (2 * B.h / ℓ₁) := by
  have hi := Nat.sub_lt hne Nat.one_pos
  have he := B.phase_succ (B.stop - 1)
  rw [Nat.sub_add_cancel hne] at he
  refine ⟨sub_pos.mpr (V.accepts_of_lt_stop hi).1, ?_⟩
  rw [← sub_add_sub_cancel R.p (B.phase B.stop) (B.phase (B.stop - 1)), two_mul, add_div]
  refine add_lt_add_of_lt_of_le V.gap_mem.2 ?_
  rw [he, add_sub_cancel_left]
  exact (V.ordinaryStep hi.le).phaseInc_le

theorem last_phase_mem_late (hne : 1 ≤ B.stop) (hq : 2 * B.h / ℓ₁ ≤ R.p - R.q) :
    B.phase (B.stop - 1) ∈ Ioo R.q R.p := by
  have hg := V.last_phase_gap_mem hne
  exact ⟨(sub_lt_sub_iff_left R.p).mp (hg.2.trans_le hq), sub_pos.mp hg.1⟩

theorem last_param_lt_contact (hne : 1 ≤ B.stop) (hq : 2 * B.h / ℓ₁ ≤ R.p - R.q) :
    OrdinaryStep.param R (B.phase (B.stop - 1)) < arcsin R.s :=
  V.cert.ordinary_lt_contact (mem_Icc_of_Ioo (V.last_phase_mem_late hne hq))

end OrdinaryRun.Valid

namespace ContactFan

open OrdinaryRun

variable (B)
local notation "a" => arcsin R.s
local notation "L" => B.length B.stop
local notation "ℓ₁" => scale R ℓ₀ B.z₀

def d : ℝ := turn B.h L a

def length (i : ℕ) : ℝ := fanLength L a (d B) i

theorem sin_param (R : ODERootData) : sin (arcsin R.s) = R.s :=
  sin_arcsin' (mem_Icc_of_Ioo (abs_lt.mp R.controls_abs.1))

theorem length_eq (i : ℕ) : length B i = L * sin (a - i * d B) / R.s := by
  rw [length, fanLength, fanParam, sin_param]

variable {B} (W : OrdinaryPath B)

def points : ℕ → Ends Point := (W.points B.stop).fan .B B.h L a (W.angle B.stop) W.ν

def labels (i : ℕ) : Ends ℝ := ⟨(W.labels B.stop).A, (W.labels B.stop).B + i * B.h⟩

def admissible : Set ℕ :=
  {i | i * d B < a ∧ (labels W i).B - (labels W i).A ≤ length B i}

@[simp] theorem points_zero : points W 0 = W.points B.stop := rfl

@[simp] theorem fixed_A (i : ℕ) : (points W i).A = (W.points B.stop).A :=
  (W.points B.stop).fixed_fan .B B.h L a (W.angle B.stop) W.ν i

@[simp] theorem labels_zero : labels W 0 = W.labels B.stop := by simp [labels]

theorem labels_succ (i : ℕ) : labels W (i + 1) = (labels W i).advance .B B.h := by
  simp [labels, Ends.advance, add_mul, add_assoc]

def entryAngleSum : ℝ :=
  let j := B.stop - 1
  (W.points B.stop).oppositeAngle ((W.points j).moving (W.move j)) +
    (W.points B.stop).oppositeAngle (points W 1).B

section

variable (V : B.Valid ℓ₀)
include V

theorem step : Step B.h L a :=
  ⟨V.mesh.1, (V.ordinaryStep le_rfl).step.h_lt,
    arcsin_pos.mpr (R.control_order.1.trans R.control_order.2.1), arcsin_le_pi_div_two _⟩

theorem d_mem : d B ∈ Ioo 0 a := ⟨(step V).turn_pos, (step V).turn_lt⟩

theorem length_zero : length B 0 = L := (step V).fanLength_zero

theorem points_one : points W 1 = (W.points B.stop).step .B B.h L a (W.angle B.stop) W.ν := by
  rw [points, Ends.fan_succ, Ends.fan_zero, (step V).fanLength_zero, fanParam_zero,
    Nat.cast_zero, zero_mul, mul_zero, add_zero]

theorem entry_hinge_strict (hne : 1 ≤ B.stop) (hq : 2 * B.h / ℓ₁ ≤ R.p - R.q) :
    entryAngleSum W < π := by
  have ht := (V.ordinaryStep (Nat.sub_le B.stop 1)).step.turn_pos
  have hf : (W.points B.stop).oppositeAngle (points W 1).B = π - a := by
    rw [points_one W V]
    exact (W.active V le_rfl).oppositeAngle_old (step V) .B
  dsimp only [entryAngleSum]
  rw [W.last_angle V hne, hf, ← lt_sub_iff_add_lt, sub_sub_cancel]
  exact (sub_lt_self _ ht).trans (V.last_param_lt_contact hne hq)

theorem mem_of_le {i j : ℕ} (hj : j ∈ admissible W) (hij : i ≤ j) : i ∈ admissible W := by
  have hb : (labels W i).B ≤ (labels W j).B :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) V.mesh.1.le)
  exact ⟨(step V).fan_prefix hj.1 hij,
    (sub_le_sub hb le_rfl).trans (hj.2.trans ((step V).fanLength_le hj.1 hij))⟩

theorem one_label_lt : (labels W 1).B - (labels W 1).A < length B 1 := by
  have hl : length B 0 - B.h < length B 1 :=
    ((step V).fanLength_succ_mem (i := 0) (by simpa using (step V).turn_lt)).1
  rw [length_zero V] at hl
  simp only [labels, Nat.cast_one, one_mul]
  linarith only [hl, (W.label_bounds V le_rfl).1, V.mesh.1, V.mesh.2, (V.length_mem le_rfl).1]

theorem one_mem : 1 ∈ admissible W :=
  ⟨by simpa using (d_mem V).2, (one_label_lt W V).le⟩

end

theorem eventually_entry (C : DirectLowerNumericCert R) {z₀ ℓ₀ : ℝ}
    (hz : z₀ ∈ Ico (-R.D) R.p) (h₀ : 0 < ℓ₀) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ L₀ ∈ Icc ℓ₀ 2,
      let B : OrdinaryRun R := ⟨h, L₀, z₀⟩
      B.Valid ℓ₀ ∧ 1 ≤ B.stop ∧ Step h (B.length B.stop) (arcsin R.s) ∧
        ∀ W : OrdinaryPath B, entryAngleSum W < π ∧ 1 ∈ admissible W := by
  have hs := scale_pos R h₀ z₀
  filter_upwards [eventually_valid C hz h₀,
    Ioc_mem_nhdsGT (half_pos (mul_pos (sub_pos.mpr R.phase_order.2.1) hs))] with h hv hh
  intro L₀ hL
  obtain ⟨V, hne⟩ := hv L₀ hL
  have hq : 2 * h / scale R ℓ₀ z₀ ≤ R.p - R.q :=
    (div_le_iff₀ hs).mpr ((le_div_iff₀' zero_lt_two).mp hh.2)
  exact ⟨V, hne, step V, fun W => ⟨entry_hinge_strict W V hne hq, one_mem W V⟩⟩

end ContactFan

end DelaunayDirect.LowerGP
