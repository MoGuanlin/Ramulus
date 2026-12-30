module

public import DelaunayChains.MaximalChain.GateReflection
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain.wedgeVariation
open Filter Topology Ladder Side

variable {n : ℕ} (C : DiskChain (n + 1)) (j : Fin n)

section Fixed

variable (s : ℝ) {i : Fin (n + 2)}

theorem entrance_eq (hm : i ≠ j.castSucc.succ) (hr : i ≠ j.succ.succ) (b : Side) :
    (wedgeVariation C j s).pos (tag i.castSucc b) = C.pos (tag i.castSucc b) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ k =>
    rw [Fin.castSucc_succ, tag_gate]
    exact gate_eq C j s (fun e => hm (congrArg Fin.succ e)) (fun e => hr (congrArg Fin.succ e)) b

theorem exit_eq (hl : i ≠ j.castSucc.castSucc) (hm : i ≠ j.castSucc.succ) (b : Side) :
    (wedgeVariation C j s).pos (tag i.succ b) = C.pos (tag i.succ b) := by
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, tag_last]; rfl
  | cast k =>
    rw [tag_gate]
    exact gate_eq C j s (fun e => hl (congrArg Fin.castSucc e))
      (fun e => hm (congrArg Fin.castSucc e)) b

theorem rail_eq (hl : i ≠ j.castSucc.castSucc) (hm : i ≠ j.castSucc.succ)
    (hr : i ≠ j.succ.succ) (b : Side) :
    (wedgeVariation C j s).rail i b = C.rail i b := by
  rw [VariationData.rail, disk_eq C j s hm, entrance_eq C j s hm hr, exit_eq C j s hl hm]
  rfl

theorem weight_rung_eq {k : Fin (n + 1)} (hl : k ≠ j.castSucc) (hr : k ≠ j.succ) :
    (wedgeVariation C j s).weight (.rung k) = C.weight (.rung k) := by
  rw [VariationData.weight, gate_eq C j s hl hr, gate_eq C j s hl hr, DiskChain.weight,
    DiskChain.g, tag_gate, tag_gate]

theorem left_increment :
    (wedgeVariation C j s).rail j.castSucc.castSucc lower - C.rail j.castSucc.castSucc lower =
      (C.disk j.castSucc.castSucc).radius *
        ((C.disk j.castSucc.castSucc).arcPos lower
          ((wedgeVariation C j s).pos (.gate j.castSucc lower)) -
          (C.disk j.castSucc.castSucc).arcPos lower (C.pos (.gate j.castSucc lower))) := by
  have hl := j.castSucc.castSucc_lt_succ
  rw [VariationData.rail, DiskChain.rail, disk_eq C j s hl.ne,
    entrance_eq C j s hl.ne (hl.trans j.succ.castSucc_lt_succ).ne, tag_gate,
    ← mul_sub, sub_sub_sub_cancel_right]

theorem right_increment :
    (wedgeVariation C j s).rail j.succ.succ lower - C.rail j.succ.succ lower =
      (C.disk j.succ.succ).radius *
        ((C.disk j.succ.succ).arcPos lower (C.pos (.gate j.succ lower)) -
          (C.disk j.succ.succ).arcPos lower ((wedgeVariation C j s).pos (.gate j.succ lower))) := by
  have hr := j.succ.castSucc_lt_succ
  rw [VariationData.rail, DiskChain.rail, disk_eq C j s hr.ne',
    exit_eq C j s (j.castSucc.castSucc_lt_succ.trans hr).ne' hr.ne',
    Fin.castSucc_succ, tag_gate, ← mul_sub, sub_sub_sub_cancel_left]

end Fixed

variable {C j} (h : UpperWedge C j)
include h

theorem eventually_lower_increments :
    ∀ᶠ s in 𝓝[>] 0,
      (wedgeVariation C j s).rail j.castSucc.castSucc lower - C.rail j.castSucc.castSucc lower =
        2 * (C.disk j.castSucc.castSucc).radius * angleChange C j j.castSucc s ∧
      (wedgeVariation C j s).rail j.succ.succ lower - C.rail j.succ.succ lower =
        -(2 * (C.disk j.succ.succ).radius * angleChange C j j.succ s) := by
  filter_upwards [eventually_lower_arcPos h] with s ha
  rw [left_increment, right_increment,
    ha j.castSucc _ (.inl rfl) j.castSucc.castSucc_lt_succ.ne,
    ha j.succ _ (.inr rfl) j.succ.castSucc_lt_succ.ne']
  constructor <;> ring

theorem eventually_lower_increase :
    ∀ᶠ s in 𝓝[>] 0,
      C.rail j.castSucc.castSucc lower < (wedgeVariation C j s).rail j.castSucc.castSucc lower ∧
      C.rail j.succ.succ lower < (wedgeVariation C j s).rail j.succ.succ lower := by
  filter_upwards [eventually_lower_increments h, eventually_mem_nhdsWithin] with s he hs
  obtain ⟨hl, hr⟩ := angleChange_signs C j hs
  constructor
  · rw [← sub_pos, he.1]
    exact mul_pos (mul_pos zero_lt_two (C.disk _).radius_pos) hl
  · rw [← sub_pos, he.2]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos zero_lt_two (C.disk _).radius_pos) hr)

theorem eventually_arcOrdered :
    ∀ᶠ s in 𝓝[>] 0, (wedgeVariation C j s).ArcOrdered := by
  filter_upwards [eventually_upper_rail h, eventually_lower_pos h, eventually_lower_increase h]
    with s hu hm hn i b
  apply ((wedgeVariation C j s).rail_nonneg_iff i b).mp
  cases b with
  | upper =>
    rw [hu]
    exact C.weight_nonneg (.rail _ upper)
  | lower =>
    have h₀ : 0 ≤ C.rail i lower := C.weight_nonneg (.rail i lower)
    by_cases hl : i = j.castSucc.castSucc
    · subst i
      exact h₀.trans hn.1.le
    by_cases hi : i = j.castSucc.succ
    · subst i
      exact hm.le
    by_cases hr : i = j.succ.succ
    · subst i
      exact h₀.trans hn.2.le
    rwa [rail_eq C j s hl hi hr]

theorem eventually_competitor (hn : IsNormalized C) :
    ∀ᶠ s in 𝓝[>] 0, ∃ D : DiskChain (n + 1), IsNormalized D ∧
      D.weight = (wedgeVariation C j s).weight := by
  filter_upwards [eventually_contacts C j, eventually_arcOrdered h] with s hc ho
  exact ⟨hc.toDiskChain ho, ⟨hn.source, hn.sink⟩, hc.toDiskChain_weight ho⟩

end DelaunayChains.MaximalChain.wedgeVariation
