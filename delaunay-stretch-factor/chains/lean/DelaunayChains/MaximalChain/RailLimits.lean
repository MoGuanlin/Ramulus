module

public import DelaunayChains.MaximalChain.ChordLimits

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

variable {n : ℕ}

theorem arcFromLeft_sub (O : Disk) (s : Side) (p q : Pt) :
    arcFromLeft O s q - arcFromLeft O s p = O.radius * (O.arcPos s q - O.arcPos s p) := by
  rw [arcFromLeft, arcFromLeft, ← mul_sub, sub_sub_sub_cancel_right]

namespace GateData

variable (D : GateData n) (O : Fin (n + 1) → Disk)

def rail (i : Fin (n + 1)) (s : Side) : ℝ :=
  (O i).radius * ((O i).arcPos s (D.pos (tag i.succ s)) -
    (O i).arcPos s (D.pos (tag i.castSucc s)))

def g (i : Fin (n + 2)) : ℝ := dist (D.pos (tag i upper)) (D.pos (tag i lower))

def weight : Edge n → ℝ
  | .rail i s => D.rail O i s
  | .rung j => D.g j.castSucc.succ

def P : ℝ := Ladder.P (D.weight O)

theorem rail_eq_sub (i : Fin (n + 1)) (s : Side) :
    D.rail O i s = arcFromLeft (O i) s (D.pos (tag i.succ s)) -
      arcFromLeft (O i) s (D.pos (tag i.castSucc s)) :=
  (arcFromLeft_sub _ _ _ _).symm

theorem rail_nonneg_iff (i : Fin (n + 1)) (s : Side) :
    0 ≤ D.rail O i s ↔
      (O i).arcPos s (D.pos (tag i.castSucc s)) ≤ (O i).arcPos s (D.pos (tag i.succ s)) := by
  rw [rail, mul_nonneg_iff_of_pos_left (O i).radius_pos, sub_nonneg]

end GateData

variable {C : ℕ → DiskChain n} {ε : ℝ} {D : GateData n} {O : Fin (n + 1) → Disk}

theorem IsGateLimit.tendsto_g (h : IsGateLimit C ε D) (i : Fin (n + 2)) :
    Tendsto (fun k => (C k).g i) atTop (𝓝 (D.g i)) :=
  (h.tendsto_pos (tag i upper)).dist (h.tendsto_pos (tag i lower))

namespace IsDiskLimit

variable (h : IsDiskLimit C ε D O) (i : Fin (n + 1)) (s : Side)
include h

theorem tendsto_entrance_arcFromLeft :
    Tendsto (fun k => arcFromLeft ((C k).disk i) s ((C k).pos (tag i.castSucc s))) atTop
      (𝓝 (arcFromLeft (O i) s (D.pos (tag i.castSucc s)))) := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, tag_zero, ← h.terminal_ends.1, arcFromLeft_left]
    exact tendsto_const_nhds.congr fun k => by
      rw [← (MaximalChain.axis_terminals (C k)).1, arcFromLeft_left]
  | succ j =>
    rw [Fin.castSucc_succ, tag_gate]
    exact h.tendsto_gate_arcFromLeft _ j (Or.inr rfl) s

theorem tendsto_exit_arcFromLeft :
    Tendsto (fun k => arcFromLeft ((C k).disk i) s ((C k).pos (tag i.succ s))) atTop
      (𝓝 (arcFromLeft (O i) s (D.pos (tag i.succ s)))) := by
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, tag_last, ← h.terminal_ends.2]
    exact (h.tendsto_arcFromLeft_right _ s).congr fun k => by
      rw [(MaximalChain.axis_terminals (C k)).2]
  | cast j =>
    rw [tag_gate]
    exact h.tendsto_gate_arcFromLeft _ j (Or.inl rfl) s

theorem tendsto_rail :
    Tendsto (fun k => (C k).rail i s) atTop (𝓝 (D.rail O i s)) := by
  rw [D.rail_eq_sub]
  exact ((h.tendsto_exit_arcFromLeft i s).sub (h.tendsto_entrance_arcFromLeft i s)).congr
    fun k => arcFromLeft_sub _ _ _ _

theorem tendsto_weight (e : Edge n) :
    Tendsto (fun k => (C k).weight e) atTop (𝓝 (D.weight O e)) := by
  cases e with
  | rail j a => exact h.tendsto_rail j a
  | rung j => exact h.tendsto_g j.castSucc.succ

theorem dist_le_weight (e : Edge n) : dist (D.pos e.left) (D.pos e.right) ≤ D.weight O e :=
  le_of_tendsto_of_tendsto' ((h.tendsto_pos e.left).dist (h.tendsto_pos e.right))
    (h.tendsto_weight e) fun k => (C k).dist_le_weight e

theorem weight_nonneg (e : Edge n) : 0 ≤ D.weight O e :=
  dist_nonneg.trans (h.dist_le_weight e)

theorem rail_nonneg : 0 ≤ D.rail O i s := h.weight_nonneg (.rail i s)

theorem ordered :
    (O i).arcPos s (D.pos (tag i.castSucc s)) ≤ (O i).arcPos s (D.pos (tag i.succ s)) :=
  (D.rail_nonneg_iff O i s).mp (h.rail_nonneg i s)

theorem rail_eq_zero_iff :
    D.rail O i s = 0 ↔ D.pos (tag i.castSucc s) = D.pos (tag i.succ s) := by
  constructor
  · intro hz
    exact dist_le_zero.mp ((h.dist_le_weight (.rail i s)).trans_eq hz)
  · intro he
    rw [GateData.rail, he, sub_self, mul_zero]

end IsDiskLimit
end DelaunayChains.MaximalChain
