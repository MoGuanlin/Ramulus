module

public import DelaunayStretch.Criticality.EndpointLimits
import Mathlib.Topology.Order.Lattice

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side
open scoped Topology

variable {n : ℕ}

namespace Ladder

abbrev TerminalPath (n : ℕ) := (graph n).Path (.inl .source) (.inl .sink)

def terminalPaths (n : ℕ) : Finset (TerminalPath n) := by
  classical
  exact Finset.univ

@[simp] theorem mem_terminalPaths (q : TerminalPath n) : q ∈ terminalPaths n := by
  classical
  exact Finset.mem_univ q

theorem terminalPaths_nonempty (n : ℕ) : (terminalPaths n).Nonempty := by
  obtain ⟨q, _⟩ := exists_shortest (n := n) (fun _ => 0) (fun _ => le_rfl)
  exact ⟨q, mem_terminalPaths q⟩

theorem P_eq_inf' {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) :
    P w = (terminalPaths n).inf' (terminalPaths_nonempty n) (fun q => walkCost (cost w) q.val) := by
  obtain ⟨q, hq⟩ := exists_shortest w hw
  refine le_antisymm (Finset.le_inf' _ _ fun r _ => ?_) ?_
  · exact pathDist_le_walkCost _ (cost_nonneg w hw) r.val
  · exact (Finset.inf'_le _ (mem_terminalPaths q)).trans_eq hq

theorem continuous_cost (a b : Node n) :
    Continuous (fun w : Edge n → ℝ => cost w a b) := by
  cases a <;> cases b <;> simp only [cost] <;>
    first | exact continuous_const | exact (continuous_apply _).div_const _

theorem continuous_walkCost {a b : Node n} (q : (graph n).Walk a b) :
    Continuous (fun w : Edge n → ℝ => walkCost (cost w) q) := by
  induction q with
  | nil => exact continuous_const
  | cons _ _ ih =>
    simp only [walkCost_cons]
    exact (continuous_cost _ _).add ih

theorem continuousOn_P (n : ℕ) : ContinuousOn (@P n) {w | ∀ e, 0 ≤ w e} := by
  have hc := Continuous.finset_inf'_apply
    (f := fun (q : TerminalPath n) w => walkCost (cost w) q.val)
    (terminalPaths_nonempty n) (fun q _ => continuous_walkCost q.val)
  exact hc.continuousOn.congr fun _ hw => P_eq_inf' hw

theorem tendsto_P {ι : Type*} {l : Filter ι} {W : ι → Edge n → ℝ} {w : Edge n → ℝ}
    (ht : Tendsto W l (𝓝 w)) (hw : ∀ e, 0 ≤ w e) (hW : ∀ᶠ k in l, ∀ e, 0 ≤ W k e) :
    Tendsto (fun k => P (W k)) l (𝓝 (P w)) :=
  (continuousOn_P n w hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hW⟩)

end Ladder

namespace DiskChain

def formalRail (O : Fin (n + 1) → Disk) (p : Tag n → Pt) (i : Fin (n + 1)) (s : Side) : ℝ :=
  (O i).radius * ((O i).arcPos s (p (tag i.succ s)) - (O i).arcPos s (p (tag i.castSucc s)))

def formalWeight (O : Fin (n + 1) → Disk) (p : Tag n → Pt) : Edge n → ℝ
  | .rail i s => formalRail O p i s
  | .rung j => dist (p (.gate j upper)) (p (.gate j lower))

@[simp] theorem formalRail_eq_rail (D : DiskChain n) (i : Fin (n + 1)) (s : Side) :
    formalRail D.disk D.pos i s = D.rail i s := rfl

@[simp] theorem formalWeight_eq_weight (D : DiskChain n) :
    formalWeight D.disk D.pos = D.weight := by
  funext e
  cases e with
  | rail i s => rfl
  | rung j => simp only [formalWeight, weight, g, tag_gate]

variable {C : ℕ → DiskChain n} {A : AxialData n} {O : Fin (n + 1) → Disk} {p : Tag n → Pt}

namespace HasEndpointLimits

variable (h : HasEndpointLimits C A O p)
include h

theorem tendsto_entranceArcPos (i : Fin (n + 1)) (s : Side) :
    Tendsto (fun k => ((C k).disk i).arcPos s ((C k).pos (tag i.castSucc s))) atTop
      (𝓝 ((O i).arcPos s (p (tag i.castSucc s)))) :=
  (h.finite i).tendsto_arcPos (h.disks.axial_lt i) s (h.tendsto_pos _)
    (h.entrance_on i s) (h.tag_height_nonneg _ s)

theorem tendsto_exitArcPos (i : Fin (n + 1)) (s : Side) :
    Tendsto (fun k => ((C k).disk i).arcPos s ((C k).pos (tag i.succ s))) atTop
      (𝓝 ((O i).arcPos s (p (tag i.succ s)))) :=
  (h.finite i).tendsto_arcPos (h.disks.axial_lt i) s (h.tendsto_pos _)
    (h.exit_on i s) (h.tag_height_nonneg _ s)

theorem ordered (i : Fin (n + 1)) (s : Side) :
    (O i).arcPos s (p (tag i.castSucc s)) ≤ (O i).arcPos s (p (tag i.succ s)) :=
  le_of_tendsto_of_tendsto' (h.tendsto_entranceArcPos i s) (h.tendsto_exitArcPos i s)
    fun k => (C k).ordered i s

theorem tendsto_rail (i : Fin (n + 1)) (s : Side) :
    Tendsto (fun k => (C k).rail i s) atTop (𝓝 (formalRail O p i s)) :=
  (h.disks.tendsto_radius i).mul ((h.tendsto_exitArcPos i s).sub (h.tendsto_entranceArcPos i s))

theorem tendsto_g (l : Fin (n + 2)) :
    Tendsto (fun k => (C k).g l) atTop (𝓝 (dist (p (tag l upper)) (p (tag l lower)))) :=
  (h.tendsto_pos _).dist (h.tendsto_pos _)

theorem tendsto_weight_apply (e : Edge n) :
    Tendsto (fun k => (C k).weight e) atTop (𝓝 (formalWeight O p e)) := by
  cases e with
  | rail i s => exact h.tendsto_rail i s
  | rung j =>
    simpa only [weight, formalWeight, tag_gate] using h.tendsto_g j.castSucc.succ

theorem tendsto_weight : Tendsto (fun k => (C k).weight) atTop (𝓝 (formalWeight O p)) :=
  tendsto_pi_nhds.mpr h.tendsto_weight_apply

theorem dist_le_weight (e : Edge n) : dist (p e.left) (p e.right) ≤ formalWeight O p e :=
  le_of_tendsto_of_tendsto' ((h.tendsto_pos _).dist (h.tendsto_pos _)) (h.tendsto_weight_apply e)
    fun k => (C k).dist_le_weight e

theorem weight_nonneg (e : Edge n) : 0 ≤ formalWeight O p e :=
  dist_nonneg.trans (h.dist_le_weight e)

theorem tendsto_P : Tendsto (fun k => (C k).P) atTop (𝓝 (Ladder.P (formalWeight O p))) :=
  Ladder.tendsto_P h.tendsto_weight h.weight_nonneg
    (Eventually.of_forall fun k => (C k).weight_nonneg)

end HasEndpointLimits

end DiskChain
end DelaunayStretch
