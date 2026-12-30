import DelaunayDirect.StripConstruction.SwitchReturn

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set Filter Topology DirectModel
open scoped EuclideanGeometry

structure SwitchSchedule (b : ℝ) (n : ℕ) : Prop where
  hb : 0 < b
  h1 : b ≤ 1
  hn : 0 < n
  small : 1 / (n : ℝ) ^ 2 ≤ R_b b / 2

namespace SwitchSchedule

variable {b η : ℝ} {n : ℕ}

theorem eventually_valid (hb : 0 < b) (h1 : b ≤ 1) :
    ∀ᶠ n : ℕ in atTop, SwitchSchedule b n := by
  have hs : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [one_div_pow, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  filter_upwards [eventually_gt_atTop 0,
    hs.eventually_lt_const (half_pos (return_angles hb h1).1)] with n hn hsmall
  exact ⟨hb, h1, hn, hsmall.le⟩

def angleRange (b : ℝ) : Set ℝ := Icc (R_b b / 2) (T_b b)

theorem angleRange_compact (b : ℝ) : IsCompact (angleRange b) := isCompact_Icc

theorem angleRange_subset (hb : 0 < b) (h1 : b ≤ 1) :
    angleRange b ⊆ Ioo 0 (π / 2) := by
  obtain ⟨hr, _, ht, _⟩ := return_angles hb h1
  exact Icc_subset_Ioo (half_pos hr) ht

def gap (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 5

theorem gap_pos (hn : 0 < n) : 0 < gap n := by unfold gap; positivity

theorem perturbation_mem (hη : η ∈ Icc 0 (gap n)) (i : Fin n) :
    (i.val : ℝ) * η ∈ Icc 0 (1 / (n : ℝ) ^ 4) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le i.val).trans_lt i.isLt)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hη.1, ?_⟩
  calc
    _ ≤ (n : ℝ) * gap n :=
      mul_le_mul (by exact_mod_cast i.isLt.le) hη.2 hη.1 (Nat.cast_nonneg _)
    _ = _ := by unfold gap; field_simp

def baseAngle (b : ℝ) (n j : ℕ) : ℝ := T_b b - 1 / (n : ℝ) ^ 2 - j * (b / n)

theorem baseAngle_zero (b : ℝ) (n : ℕ) :
    baseAngle b n 0 = T_b b - 1 / (n : ℝ) ^ 2 := by simp [baseAngle]

theorem baseAngle_succ (b : ℝ) (n j : ℕ) :
    baseAngle b n (j + 1) = baseAngle b n j - b / n := by
  rw [baseAngle, baseAngle, Nat.cast_add, Nat.cast_one]
  ring

variable (h : SwitchSchedule b n)

include h in
theorem n_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr h.hn

include h in
theorem delta_pos : 0 < b / n := div_pos h.hb h.n_pos

include h in
theorem baseAngle_last : baseAngle b n n = R_b b - 1 / (n : ℝ) ^ 2 := by
  rw [baseAngle, mul_div_cancel₀ _ h.n_pos.ne', T_b]
  ring

include h in
theorem angle_mem {j : ℕ} (hj : j ≤ n) {z : ℝ} (hz : z ∈ Icc 0 (1 / (n : ℝ) ^ 4)) :
    baseAngle b n j + z ∈ angleRange b := by
  have ht : (j : ℝ) * (b / n) ≤ b :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) h.delta_pos.le).trans_eq
      (mul_div_cancel₀ _ h.n_pos.ne')
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast h.hn
  have hu := one_div_pow_le_one_div_pow_of_le hn (by decide : 2 ≤ 4)
  unfold angleRange baseAngle T_b
  constructor
  · linarith [hz.1, h.small]
  · linarith [hz.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h.delta_pos.le]

variable (hη : η ∈ Icc 0 (gap n))

def control (i : Fin n) : SwitchControl where
  δ := b / n
  θ := baseAngle b n i.val + i.val * η
  hδ := h.delta_pos
  hδθ := by
    rw [← sub_pos, add_sub_right_comm, ← baseAngle_succ]
    exact (angleRange_subset h.hb h.h1 (h.angle_mem i.isLt (perturbation_mem hη i))).1
  hθ := (angleRange_subset h.hb h.h1
    (h.angle_mem i.isLt.le (perturbation_mem hη i))).2.le

private theorem control_gap (i j : Fin n) (hij : i.succ = j.castSucc) :
    (h.control hη j).θ - ((h.control hη i).θ - (h.control hη i).δ) = η := by
  have hv : i.val + 1 = j.val := congrArg Fin.val hij
  simp only [control, ← hv, baseAngle_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem sum_delta :
    (∑ i : Fin n, (h.control hη i).δ) = b := by
  simp only [control, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ h.n_pos.ne'

def run : SwitchRun n where
  hm := h.hn
  q := h.control hη
  fold i j hij := sub_nonneg.mp ((h.control_gap hη i j hij).symm ▸ hη.1)
  turn_le := (h.sum_delta hη).trans_le h.h1

theorem turn : (h.run hη).b = b := h.sum_delta hη

theorem delta (i : Fin n) : ((h.run hη).q i).δ = b / n := rfl

theorem prefix_turn (e : ActiveEdge) (i : Fin (n + 1)) :
    ((h.run hη).state e i).u = i.val * (b / n) := by
  induction i using Fin.induction with
  | zero => simp [SwitchRun.state_zero, SwitchState.start]
  | succ i ih =>
    rw [SwitchRun.state_succ, SwitchState.step, ih, h.delta, Fin.val_succ, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem incoming (i : Fin n) :
    ((h.run hη).q i).θ = baseAngle b n i.val + i.val * η := rfl

theorem outgoing (i : Fin n) :
    ((h.run hη).q i).θ - ((h.run hη).q i).δ =
      baseAngle b n (i.val + 1) + i.val * η := by
  rw [h.incoming, h.delta, add_sub_right_comm, baseAngle_succ]

theorem angles_mem (i : Fin n) :
    ((h.run hη).q i).θ ∈ angleRange b ∧
      ((h.run hη).q i).θ - ((h.run hη).q i).δ ∈ angleRange b := by
  rw [h.outgoing, h.incoming]
  exact ⟨h.angle_mem i.isLt.le (perturbation_mem hη i),
    h.angle_mem i.isLt (perturbation_mem hη i)⟩

theorem first_incoming :
    ((h.run hη).q ⟨0, h.hn⟩).θ = T_b b - 1 / (n : ℝ) ^ 2 := by
  simp [h.incoming, baseAngle_zero]

theorem last_outgoing (i : Fin n) (hi : i.succ = Fin.last n) :
    ((h.run hη).q i).θ - ((h.run hη).q i).δ =
      R_b b - 1 / (n : ℝ) ^ 2 + ((n : ℝ) - 1) * η := by
  have hv : i.val + 1 = n := congrArg Fin.val hi
  have he : (i.val : ℝ) + 1 = n := by exact_mod_cast hv
  rw [h.outgoing, hv, h.baseAngle_last, ← he, add_sub_cancel_right]

theorem fold_gap (i j : Fin n) (hij : i.succ = j.castSucc) :
    ((h.run hη).q j).θ - (((h.run hη).q i).θ - ((h.run hη).q i).δ) = η :=
  h.control_gap hη i j hij

theorem opposite_sum_eq (e : ActiveEdge) (i j : Fin n) (hij : i.succ = j.castSucc) :
    ∠ ((h.run hη).state e i.succ).B ((h.run hη).state e i.castSucc).B e.A +
      ∠ ((h.run hη).state e i.succ).B ((h.run hη).state e j.succ).B e.A = π - η := by
  rw [SwitchRun.state_succ _ _ j, ← hij, SwitchRun.state_succ _ _ i,
    SwitchState.outgoing_angle, SwitchState.incoming_angle]
  linarith only [h.fold_gap hη i j hij]

def tied : SwitchRun n := h.run (left_mem_Icc.mpr (gap_pos h.hn).le)

def perturbed : SwitchRun n := h.run (right_mem_Icc.mpr (gap_pos h.hn).le)

theorem strict_fold (i j : Fin n) (hij : i.succ = j.castSucc) :
    (h.perturbed.q i).θ - (h.perturbed.q i).δ < (h.perturbed.q j).θ := by
  rw [perturbed, ← sub_pos, h.fold_gap _ i j hij]
  exact gap_pos h.hn

end SwitchSchedule
end DelaunayDirect.StripConstruction
