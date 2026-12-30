module

public import DelaunayChains.MaximalChain.ForwardPaths
public import DelaunayChains.MaximalChain.LadderLimits
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder

variable {n : ℕ} {w v : Edge n → ℝ} {i : Fin (n + 1)}

theorem walkCost_sub_eq_rail_sub (p : (graph n).Path (.inl .source) (.inl .sink))
    (hfix : ∀ e ∉ railCut i, v e = w e) :
    walkCost (cost v) p.val - walkCost (cost w) p.val =
      v (.rail i (pathSide p i)) - w (.rail i (pathSide p i)) := by
  rw [walkCost_eq_sum_pathEdges v _ p.property, walkCost_eq_sum_pathEdges w _ p.property,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single_of_mem _ ((mem_pathEdges _).mpr ((path_rail_iff ..).mpr rfl)) ?_
  intro e he hne
  apply sub_eq_zero.mpr
  apply hfix
  intro h
  obtain ⟨s, rfl⟩ := (mem_railCut i e).mp h
  exact hne (congrArg (Edge.rail i) ((path_rail_iff p i s).mp ((mem_pathEdges _).mp he)).symm)

section Variation

variable {α : Type*} {l : Filter α} {W : α → Edge n → ℝ} {e : Edge n}
  (hw : ∀ e, 0 ≤ w e) (hW : Tendsto W l (𝓝 w))
include hw hW

theorem eventually_unused_gap (hu : ¬ Critical w e) {B : α → ℝ}
    (hB : Tendsto B l (𝓝 (Ladder.P w))) :
    ∀ᶠ x in l, ∀ p ∈ terminalPaths n, Sum.inr e ∈ p.val.support →
      B x < walkCost (cost (W x)) p.val := by
  refine (eventually_all_finset _).mpr fun p _ => ?_
  by_cases he : Sum.inr e ∈ p.val.support
  · have hlt : Ladder.P w < walkCost (cost w) p.val :=
      lt_of_le_of_ne (pathDist_le_walkCost _ (cost_nonneg _ hw) p.val)
        (fun h => hu ⟨p, h.symm, he⟩)
    exact (hB.eventually_lt (((continuous_ladder_walkCost p.val).tendsto w).comp hW) hlt).mono
      fun _ h _ => h
  · exact .of_forall fun _ h => (he h).elim

variable (hn : ∀ᶠ x in l, ∀ e, 0 ≤ W x e)
include hn

theorem eventually_not_critical (hu : ¬ Critical w e) : ∀ᶠ x in l, ¬ Critical (W x) e := by
  have hP : Tendsto (fun x => Ladder.P (W x)) l (𝓝 (Ladder.P w)) :=
    (continuousOn_ladder_P w hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hW, hn⟩)
  filter_upwards [eventually_unused_gap hw hW hu hP] with x hx
  rintro ⟨p, hp, he⟩
  exact (hx p (mem_terminalPaths p) he).ne hp.symm

theorem eventually_P_sub_eq_rail_sub {s t : Side} (hst : s ≠ t)
    (hu : ¬ Critical w (.rail i s)) (hfix : ∀ᶠ x in l, ∀ e ∉ railCut i, W x e = w e) :
    ∀ᶠ x in l, Ladder.P (W x) - Ladder.P w = W x (.rail i t) - w (.rail i t) := by
  have other : ∀ a b c : Side, a ≠ b → c ≠ a → c = b := by decide
  filter_upwards [hn, hfix, eventually_not_critical hw hW hn hu] with x hx hf hux
  have inc (p : (graph n).Path (.inl .source) (.inl .sink))
      (hp : Sum.inr (.rail i s) ∉ p.val.support) :
      walkCost (cost (W x)) p.val - walkCost (cost w) p.val = W x (.rail i t) - w (.rail i t) := by
    rw [walkCost_sub_eq_rail_sub p hf, other s t _ hst (mt (path_rail_iff p i s).mpr hp)]
  apply le_antisymm
  · obtain ⟨p, hp⟩ := Ladder.exists_shortest w hw
    have he := inc p (fun h => hu ⟨p, hp, h⟩)
    rw [hp] at he
    exact (sub_le_sub (pathDist_le_walkCost _ (cost_nonneg _ hx) p.val) le_rfl).trans_eq he
  · obtain ⟨p, hp⟩ := Ladder.exists_shortest (W x) hx
    have he := inc p (fun h => hux ⟨p, hp, h⟩)
    rw [hp] at he
    exact he.symm.trans_le (sub_le_sub le_rfl (pathDist_le_walkCost _ (cost_nonneg _ hw) p.val))

end Variation

theorem eventually_P_affine_of_unused {W : ℝ → Edge n → ℝ} {s t : Side} {m : ℝ}
    (hw : ∀ e, 0 ≤ w e) (hW : Tendsto W (𝓝 0) (𝓝 w))
    (hn : ∀ᶠ x in 𝓝 0, ∀ e, 0 ≤ W x e) (hst : s ≠ t) (hu : ¬ Critical w (.rail i s))
    (hfix : ∀ᶠ x in 𝓝 0, ∀ e ∉ railCut i, W x e = w e)
    (ht : ∀ᶠ x in 𝓝 0, W x (.rail i t) = w (.rail i t) + m * x) :
    ∀ᶠ x in 𝓝 0, Ladder.P (W x) = Ladder.P w + m * x := by
  filter_upwards [eventually_P_sub_eq_rail_sub hw hW hn hst hu hfix, ht] with x hx he
  rwa [he, add_sub_cancel_left, sub_eq_iff_eq_add'] at hx

end DelaunayChains.MaximalChain
