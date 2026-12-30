import DelaunayChains.SaturatedGates.GateGap
import DelaunayChains.SaturatedGates.Reflection
import DelaunayChains.SaturatedGates.SlackGate

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side

variable {n : ℕ} (C : DiskChain n)

theorem reflect_maximal_iff (K : ℝ) :
    (reflect C).P = K * (reflect C).L ↔ C.P = K * C.L := by
  rw [reflect_P, reflect_L]

@[simp] theorem reflect_balanced_iff : Balanced (reflect C) ↔ Balanced C := by
  constructor <;> intro h <;>
    exact ⟨by simpa using h.end_eq, fun j => by simpa using h.gate_le j⟩

@[simp] theorem reflect_slack_iff (k : Fin (n + 2)) :
    |(reflect C).d k| < (reflect C).g k ↔ |C.d k| < C.g k := by
  rw [reflect_d, abs_neg, reflect_g]

@[simp] theorem reflect_isSigned_iff : (reflect C).IsSigned ↔ C.IsSigned := by
  simp [DiskChain.IsSigned]

@[simp] theorem reflect_wedge_iff (i : Fin (n + 1)) (s : Side) :
    Wedge (reflect C) i s ↔ Wedge C i (opposite s) := by
  rw [wedge_iff, wedge_iff, reflect_rail]

@[simp] theorem reflect_positivePair_iff (i : Fin (n + 1)) :
    PositivePair (reflect C) i ↔ PositivePair C i := by
  constructor
  · intro h s
    simpa using h (opposite s)
  · intro h s
    rw [reflect_rail]
    exact h (opposite s)

@[simp] theorem reflect_isCut_iff (k : Fin (n + 2)) :
    IsCut (reflect C) k ↔ IsCut C k := by
  simp [IsCut]

@[simp] theorem reflect_isBlock_iff (p q : Fin (n + 2)) :
    IsBlock (reflect C) p q ↔ IsBlock C p q := by
  constructor <;> intro h <;>
    exact ⟨by simpa using h.left, by simpa using h.right, h.lt,
      fun k hp hq => by simpa using h.interior k hp hq⟩

theorem reflect_blockCondition_iff : BlockCondition (reflect C) ↔ BlockCondition C := by
  simp only [BlockCondition, reflect_isBlock_iff, strictBox_iff, reflect_positivePair_iff]

def WedgeCases (j : Fin n) (s : Side) : Prop :=
  (Wedge C j.castSucc s ∧ PositivePair C j.succ) ∨
  (PositivePair C j.castSucc ∧ Wedge C j.succ s) ∨
  (Wedge C j.castSucc s ∧ Wedge C j.succ (opposite s))

theorem reflect_wedgeCases_iff (j : Fin n) (s : Side) :
    WedgeCases (reflect C) j s ↔ WedgeCases C j (opposite s) := by
  simp only [WedgeCases, reflect_wedge_iff, reflect_positivePair_iff]

theorem orient_slack_gate {K : ℝ} (j : Fin n) (hK : C.P = K * C.L) (h : Balanced C)
    (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ) (hb : BlockCondition C)
    (ha : 0 < C.rail j.castSucc upper + C.rail j.succ upper ∧
          0 < C.rail j.castSucc lower + C.rail j.succ lower) :
    ∃ A : DiskChain n, (A = C ∨ A = reflect C) ∧ A.P = K * A.L ∧ Balanced A ∧
      |A.d j.castSucc.succ| < A.g j.castSucc.succ ∧ ¬Critical A.weight (.rung j) ∧
      WedgeCases A j upper := by
  have hw : ∃ s, WedgeCases C j s := by
    simpa only [WedgeCases, exists_or, SingleWedge, OppositeWedges, or_assoc] using
      slack_gate_cases j hs hb ha
  have hn : ¬Critical C.weight (.rung j) := fun hc => hs.ne ((h.critical_iff j).mp hc)
  obtain ⟨s, hw⟩ := hw
  cases s with
  | upper => exact ⟨C, .inl rfl, hK, h, hs, hn, hw⟩
  | lower =>
    exact ⟨reflect C, .inr rfl, (reflect_maximal_iff C K).mpr hK,
      (reflect_balanced_iff C).mpr h, (reflect_slack_iff C _).mpr hs,
      fun hc => hn ((reflect_critical_iff C _).mp hc), (reflect_wedgeCases_iff C j upper).mpr hw⟩

end DelaunayChains.SaturatedGates
