module

public import DelaunayDirect.LowerGP.BoundaryDirections
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.FixedBlocks

open Real Set Filter Topology

variable {R : ODERootData} {h : ℝ} {K : ℕ}
    (F : FixedBlocks R h K) (he : Even K)
    (V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B))

theorem upperBearings_head : F.upperBearings.head? = some (-InitialFan.d h) := by
  rw [upperBearings, InitialFan.bearings, ← Nat.sub_add_cancel (InitialFan.one_le_stop F.mesh),
    List.range_succ_eq_map]
  simp [InitialFan.bearing]

theorem rightWord_head : (F.rightWord he V).head? = some (-InitialFan.d h) := by
  rw [rightWord, List.head?_append, F.upperBearings_head, Option.some_or]

theorem boundaryWord_head : (F.boundaryWord he V).head? = some (-InitialFan.d h) := by
  rw [boundaryWord, List.head?_append, F.rightWord_head, Option.some_or]

theorem boundaryWord_last :
    (F.boundaryWord he V).getLast? = some (-(2 * π) + InitialFan.d h) := by
  rw [boundaryWord, List.getLast?_append, leftWord, List.getLast?_map, List.getLast?_reverse,
    F.rightWord_head, Option.map_some, Option.some_or, sub_neg_eq_add]

theorem top_turn {α β : ℝ} (ha : α ∈ (F.boundaryWord he V).getLast?)
    (hb : β ∈ (F.boundaryWord he V).head?) :
    β - 2 * π - α = -2 * InitialFan.d h ∧ β - 2 * π - α ∈ Ioo (-π) 0 := by
  rw [F.boundaryWord_last, Option.mem_some_iff] at ha
  rw [F.boundaryWord_head, Option.mem_some_iff] at hb
  rw [← ha, ← hb]
  obtain ⟨hl, hu⟩ := InitialFan.d_mem F.mesh
  exact ⟨by ring, by linarith only [hu], by linarith only [hl]⟩

end DelaunayDirect.LowerGP.FixedBlocks
