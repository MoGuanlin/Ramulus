module

public import DelaunayChains.MaximalChain.RailLimits
import Mathlib.Topology.Order.Lattice

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder

variable {n : ℕ}

def terminalPaths (n : ℕ) : Finset ((graph n).Path (.inl .source) (.inl .sink)) := by
  classical
  exact Finset.univ

theorem mem_terminalPaths (p : (graph n).Path (.inl .source) (.inl .sink)) :
    p ∈ terminalPaths n := by
  classical
  exact Finset.mem_univ p

theorem terminalPaths_nonempty (n : ℕ) : (terminalPaths n).Nonempty := by
  obtain ⟨p, -⟩ := Ladder.exists_shortest (n := n) (fun _ => 0) fun _ => le_rfl
  exact ⟨p, mem_terminalPaths p⟩

theorem ladder_P_eq_inf' (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    Ladder.P w = (terminalPaths n).inf' (terminalPaths_nonempty n)
      (fun p => walkCost (cost w) p.val) := by
  refine le_antisymm (Finset.le_inf' _ _ fun p _ =>
    pathDist_le_walkCost _ (cost_nonneg w hw) p.val) ?_
  obtain ⟨p, hp⟩ := Ladder.exists_shortest w hw
  exact (Finset.inf'_le _ (mem_terminalPaths p)).trans_eq hp

theorem continuous_ladder_cost (a b : Node n) :
    Continuous (fun w : Edge n → ℝ => cost w a b) := by
  cases a <;> cases b <;> simp only [cost]
  · exact continuous_const
  · exact (continuous_apply _).div_const 2
  · exact (continuous_apply _).div_const 2
  · exact continuous_const

theorem continuous_ladder_walkCost {a b : Node n} (p : (graph n).Walk a b) :
    Continuous (fun w : Edge n → ℝ => walkCost (cost w) p) := by
  induction p with
  | nil => exact continuous_const
  | cons _ _ ih =>
    simp only [walkCost_cons]
    exact (continuous_ladder_cost _ _).add ih

theorem continuousOn_ladder_P :
    ContinuousOn (Ladder.P (n := n)) {w | ∀ e, 0 ≤ w e} := by
  have hc := Continuous.finset_inf'_apply (terminalPaths_nonempty n)
    (f := fun p w => walkCost (cost w) p.val) fun p _ => continuous_ladder_walkCost p.val
  exact hc.continuousOn.congr fun w hw => ladder_P_eq_inf' w hw

namespace IsDiskLimit

variable {C : ℕ → DiskChain n} {ε : ℝ} {D : GateData n} {O : Fin (n + 1) → Disk}
  (h : IsDiskLimit C ε D O)
include h

theorem tendsto_weights :
    Tendsto (fun k => (C k).weight) atTop (𝓝 (D.weight O)) :=
  tendsto_pi_nhds.mpr h.tendsto_weight

theorem tendsto_P : Tendsto (fun k => (C k).P) atTop (𝓝 (D.P O)) :=
  (continuousOn_ladder_P (D.weight O) h.weight_nonneg).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.tendsto_weights, .of_forall fun k => (C k).weight_nonneg⟩)

theorem P_eq_cap : D.P O = R_n (n + 1) :=
  tendsto_nhds_unique h.tendsto_P h.seq.tendsto

end IsDiskLimit

theorem exists_diskLimit_at_cap (hn : 1 ≤ n) (hlt : R_n n < R_n (n + 1)) :
    ∃ (ε : ℝ) (C : ℕ → DiskChain n) (D : GateData n) (O : Fin (n + 1) → Disk),
      IsDiskLimit C ε D O ∧ D.P O = R_n (n + 1) := by
  obtain ⟨ε, C, h⟩ := exists_maximizingSequence hn hlt
  obtain ⟨φ, D, O, -, hd⟩ := h.exists_diskLimit
  exact ⟨ε, C ∘ φ, D, O, hd, hd.P_eq_cap⟩

end DelaunayChains.MaximalChain
