module

public import DelaunayChains.MaximalChain.CapBounds
public import DelaunayChains.MaximalChain.Normalization
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Choose

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Set

variable {n : ℕ}

theorem exists_normalized_of_lt_ratio {r : ℝ} (hr : r ∈ chainRatios (n + 1))
    (hlt : R_n n < r) : ∃ A : DiskChain n, IsNormalized A ∧ A.P = r := by
  obtain ⟨m, A, hm, rfl⟩ := hr
  have he : m = n := by
    have hne : ¬m + 1 ≤ n := fun h =>
      hlt.not_ge ((div_le_iff₀ A.L_pos).mpr (P_le_R_mul_L A h))
    omega
  subst m
  exact ⟨normalizedChain A, normalizedChain_isNormalized A, normalizedChain_P A⟩

structure IsMaximizingSequence (C : ℕ → DiskChain n) (ε : ℝ) : Prop where
  one_le : 1 ≤ n
  epsilon_pos : 0 < ε
  normalized : ∀ k, IsNormalized (C k)
  gap : ∀ k, R_n n + ε ≤ (C k).P
  tendsto : Tendsto (fun k => (C k).P) atTop (𝓝 (R_n (n + 1)))

theorem exists_maximizingSequence (hn : 1 ≤ n) (h : R_n n < R_n (n + 1)) :
    ∃ ε : ℝ, ∃ C : ℕ → DiskChain n, IsMaximizingSequence C ε := by
  have hne : (chainRatios (n + 1)).Nonempty :=
    ⟨_, 0, DiskChain.unitDiameter, Nat.succ_pos _, rfl⟩
  obtain ⟨r, -, hr, hmem⟩ := exists_seq_tendsto_sSup hne (chainRatios_bddAbove _)
  obtain ⟨b, hb, hb'⟩ := exists_between h
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hr.eventually_const_lt hb')
  have htail (k : ℕ) : b < r (k + m) := hm _ (Nat.le_add_left m k)
  choose C hC hP using fun k =>
    exists_normalized_of_lt_ratio (hmem (k + m)) (hb.trans (htail k))
  refine ⟨b - R_n n, C, hn, sub_pos.mpr hb, hC, ?_, ?_⟩
  · intro k
    rw [hP k, add_comm (R_n n), sub_add_cancel]
    exact (htail k).le
  · rw [show (fun k => (C k).P) = r ∘ (fun k => k + m) from funext hP]
    exact hr.comp (tendsto_add_atTop_nat m)

namespace IsNormalized

variable {A : DiskChain n} (h : IsNormalized A)
include h

theorem contact_x_mem (i : Fin (n + 2)) : x (A.contact i) ∈ Icc (0 : ℝ) 1 := by
  simpa only [A.start, A.finish, h.source_x, h.sink_x, mem_Icc] using
    And.intro (A.contacts.monotone (Fin.zero_le i)) (A.contacts.monotone (Fin.le_last i))

theorem contact_mem_closedBall (i : Fin (n + 2)) : A.contact i ∈ Metric.closedBall 0 1 := by
  obtain ⟨hl, hr⟩ := h.contact_x_mem i
  refine Metric.mem_closedBall.mpr (le_trans (le_of_eq ?_) hr)
  apply (sq_eq_sq₀ dist_nonneg hl).mp
  rw [dist_sq_coordinates, A.axis]
  simp [x, y]

theorem axis_ends_mem (i : Fin (n + 1)) :
    leftX A i ∈ Icc (0 : ℝ) 1 ∧ rightX A i ∈ Icc (0 : ℝ) 1 := by
  have hb := axis_bounds A i
  rw [h.source_x, h.sink_x] at hb
  obtain ⟨hl, hw, hr⟩ := hb
  exact ⟨⟨hl, hw.le.trans hr⟩, ⟨hl.trans hw.le, hr⟩⟩

end IsNormalized

def gateDistLowerBound (n : ℕ) (ε : ℝ) : ℝ := ε / (2 * R_n n)

namespace IsMaximizingSequence

variable {C : ℕ → DiskChain n} {ε : ℝ} (h : IsMaximizingSequence C ε)
include h

theorem subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsMaximizingSequence (C ∘ φ) ε :=
  ⟨h.one_le, h.epsilon_pos, fun k => h.normalized (φ k), fun k => h.gap (φ k),
    h.tendsto.comp hφ.tendsto_atTop⟩

theorem lowerBound_pos : 0 < gateDistLowerBound n ε :=
  div_pos h.epsilon_pos (mul_pos zero_lt_two (R_pos h.one_le))

variable (k : ℕ)

private theorem lower (j : Fin n) (s : Side) :
    gateDistLowerBound n ε * (C k).L ≤ gateDist (C k) j s := by
  apply gateDist_ge_of_gap (ε := ε)
  rw [(h.normalized k).L_eq_one, mul_one]
  exact h.gap k

theorem gateDist_mem (j : Fin n) (s : Side) :
    gateDist (C k) j s ∈ Icc (gateDistLowerBound n ε) (1 / (4 * gateDistLowerBound n ε)) := by
  simpa only [(h.normalized k).L_eq_one, mul_one, mem_Icc] using
    And.intro (h.lower k j s) (gateDist_le_of_lower h.lowerBound_pos (h.lower k) j s)

theorem gateX_mem (j : Fin n) :
    gateX (C k) j ∈ Icc (gateDistLowerBound n ε ^ 2) (1 - gateDistLowerBound n ε ^ 2) := by
  have hn := h.normalized k
  simpa only [hn.source_x, hn.sink_x, hn.L_eq_one, mul_one, zero_add, mem_Icc] using
    gateX_bounds_of_lower h.lowerBound_pos (h.lower k) j

theorem axis_width_ge (i : Fin (n + 1)) :
    2 * gateDistLowerBound n ε ≤ rightX (C k) i - leftX (C k) i := by
  simpa only [(h.normalized k).L_eq_one, mul_one] using
    axis_width_ge_of_lower h.lowerBound_pos (h.lower k) h.one_le i

theorem pos_mem_closedBall (v : Tag n) :
    (C k).pos v ∈ Metric.closedBall 0 (1 + 1 / (4 * gateDistLowerBound n ε)) := by
  have hc := (h.normalized k).contact_mem_closedBall
  have hr : (1 : ℝ) ≤ 1 + 1 / (4 * gateDistLowerBound n ε) :=
    le_add_of_nonneg_right (div_nonneg zero_le_one (mul_nonneg (by norm_num) h.lowerBound_pos.le))
  cases v with
  | source => rw [← (C k).start]; exact Metric.closedBall_subset_closedBall hr (hc _)
  | sink => rw [← (C k).finish]; exact Metric.closedBall_subset_closedBall hr (hc _)
  | gate j s =>
    apply Metric.mem_closedBall.mpr
    refine (dist_triangle _ ((C k).contact j.castSucc.succ) _).trans ?_
    rw [add_comm]
    exact add_le_add (Metric.mem_closedBall.mp (hc _)) (h.gateDist_mem k j s).2

end IsMaximizingSequence
end DelaunayChains.MaximalChain
