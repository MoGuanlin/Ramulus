module

public import DelaunayChains.MaximalChain.LadderLimits

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set

variable {n : ℕ}

structure IsWeakChain (D : GateData n) (O : Fin (n + 1) → Disk) : Prop where
  source : D.pos .source = 0
  sink : D.pos .sink = !₂[1, 0]
  start : D.contact 0 = D.pos .source
  finish : D.contact (Fin.last (n + 1)) = D.pos .sink
  axis : ∀ i, y (D.contact i) = 0
  gateX_interior : ∀ j, D.gateX j ∈ Ioo (0 : ℝ) 1
  straddle : ∀ j, 0 < y (D.pos (.gate j upper)) ∧ y (D.pos (.gate j lower)) < 0
  contact_mem : ∀ j : Fin n, D.contact j.castSucc.succ ∈
    openSegment ℝ (D.pos (.gate j upper)) (D.pos (.gate j lower))
  centers : Monotone fun i => x (O i).center
  contacts : Monotone fun i => x (D.contact i)
  axis_mono : Monotone D.leftX ∧ Monotone D.rightX
  axis_width : ∀ i, |y (O i).center| < (O i).radius
  axis_ends : ∀ i, axisLeft (O i) = !₂[D.leftX i, 0] ∧ axisRight (O i) = !₂[D.rightX i, 0]
  terminal_ends : axisLeft (O 0) = D.pos .source ∧ axisRight (O (Fin.last n)) = D.pos .sink
  entrance_on : ∀ i s, D.pos (tag i.castSucc s) ∈ (O i).circle
  exit_on : ∀ i s, D.pos (tag i.succ s) ∈ (O i).circle
  ordered : ∀ i s, (O i).arcPos s (D.pos (tag i.castSucc s)) ≤
    (O i).arcPos s (D.pos (tag i.succ s))

variable {D : GateData n} {O : Fin (n + 1) → Disk}

theorem IsDiskLimit.isWeakChain {C : ℕ → DiskChain n} {ε : ℝ} (h : IsDiskLimit C ε D O) :
    IsWeakChain D O where
  source := h.source
  sink := h.sink
  start := h.start
  finish := h.finish
  axis := h.axis
  gateX_interior := h.gateX_interior
  straddle := h.straddle
  contact_mem := h.contact_mem
  centers := h.centers
  contacts := h.contacts
  axis_mono := h.axis_mono
  axis_width := h.axis_width
  axis_ends := h.axis_ends
  terminal_ends := h.terminal_ends
  entrance_on := h.entrance_on
  exit_on := h.exit_on
  ordered := h.ordered

theorem exists_weakChain_at_cap (hn : 1 ≤ n) (hlt : R_n n < R_n (n + 1)) :
    ∃ (D : GateData n) (O : Fin (n + 1) → Disk), IsWeakChain D O ∧ D.P O = R_n (n + 1) := by
  obtain ⟨_, _, D, O, h, hp⟩ := exists_diskLimit_at_cap hn hlt
  exact ⟨D, O, h.isWeakChain, hp⟩

namespace IsWeakChain

variable (h : IsWeakChain D O)
include h

theorem source_on : D.pos .source ∈ (O 0).circle :=
  h.terminal_ends.1 ▸ axisLeft_on _

theorem sink_on : D.pos .sink ∈ (O (Fin.last n)).circle :=
  h.terminal_ends.2 ▸ axisRight_on _

theorem gate_on (j : Fin n) (s : Side) :
    D.pos (.gate j s) ∈ (O j.castSucc).circle ∩ (O j.succ).circle := by
  simpa only [mem_inter_iff, Fin.castSucc_succ, tag_gate] using
    And.intro (h.exit_on j.castSucc s) (h.entrance_on j.succ s)

theorem isChord (i : Fin (n + 1)) (j : Fin n) (hi : i = j.castSucc ∨ i = j.succ) :
    IsChord (O i) (D.pos (.gate j upper)) (D.pos (.gate j lower)) := by
  rcases hi with rfl | rfl
  · exact ⟨(h.gate_on j upper).1, (h.gate_on j lower).1, h.straddle j⟩
  · exact ⟨(h.gate_on j upper).2, (h.gate_on j lower).2, h.straddle j⟩

theorem dist_le_weight (e : Edge n) : dist (D.pos e.left) (D.pos e.right) ≤ D.weight O e := by
  cases e with
  | rail i s =>
    exact (O i).chord_le_arc s _ _ (h.entrance_on i s) (h.exit_on i s) (h.ordered i s)
  | rung j => simp only [Edge.left, Edge.right, GateData.weight, GateData.g, tag_gate, le_refl]

theorem weight_nonneg (e : Edge n) : 0 ≤ D.weight O e := dist_nonneg.trans (h.dist_le_weight e)

theorem rail_eq_zero_iff (i : Fin (n + 1)) (s : Side) :
    D.rail O i s = 0 ↔ D.pos (tag i.castSucc s) = D.pos (tag i.succ s) := by
  constructor
  · exact fun hz => dist_le_zero.mp ((h.dist_le_weight (.rail i s)).trans_eq hz)
  · intro he
    rw [GateData.rail, he, sub_self, mul_zero]

end IsWeakChain
end DelaunayChains.MaximalChain
