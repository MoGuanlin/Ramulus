module

public import DelaunayChains.MaximalChain.VariationRails
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Set

theorem IsDirectMotion.map_advance {e : Pt ≃ᵃⁱ[ℝ] Pt} (he : IsDirectMotion e)
    {O : Disk} (s : Side) {p q : Pt} (hp : p ∈ O.circle) (hq : q ∈ O.circle) :
    (O.map e).arcPoint s ((O.map e).arcPos s (e p) + (O.arcPos s q - O.arcPos s p)) = e q := by
  have hl : e (O.arcPoint s (O.arcPos s p)) =
      (O.map e).arcPoint s ((O.map e).arcPos s (e p)) := by
    rw [O.arcPoint_arcPos s hp, (O.map e).arcPoint_arcPos s ((O.mem_circle_map e p).mpr hp)]
  rw [← he.arcPoint O s hl, O.arcPoint_arcPos s hq]

variable {n : ℕ} {ι : Type*} {l : Filter ι}

namespace VariationData

theorem motion_direct (D : VariationData n) : IsDirectMotion D.motion :=
  isDirectMotion_directAlign (norm_terminalDir _ _) _

theorem Incident.rail_on {D : VariationData n} (h : D.Incident) (i : Fin (n + 1)) (s : Side) :
    D.pos (tag i.castSucc s) ∈ (D.disk i).circle ∧
      D.pos (tag i.succ s) ∈ (D.disk i).circle := by
  constructor
  · cases i using Fin.cases with
    | zero => exact h.source_on
    | succ j => rw [Fin.castSucc_succ, tag_gate]; exact (h.gate_on j s).2
  · cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; exact h.sink_on
    | cast j => rw [tag_gate]; exact (h.gate_on j s).1

def RigidOnRail (D : VariationData n) (C : DiskChain n) (i : Fin (n + 1)) (s : Side) : Prop :=
  ∃ e : Pt ≃ᵃⁱ[ℝ] Pt, IsDirectMotion e ∧ D.disk i = (C.disk i).map e ∧
    D.pos (tag i.castSucc s) = e (C.pos (tag i.castSucc s)) ∧
    D.pos (tag i.succ s) = e (C.pos (tag i.succ s))

theorem orderedAtTies_of_rigid {D : VariationData n} {C : DiskChain n}
    (hr : ∀ i s, C.rail i s = 0 → D.RigidOnRail C i s) : D.OrderedAtTies C := by
  apply D.orderedAtTies_of_eq
  intro i s he
  obtain ⟨e, -, -, hp, hq⟩ := hr i s ((C.rail_eq_zero_iff i s).mpr he)
  rw [hp, hq, he]

end VariationData

namespace TendstoVariation

variable {D : ι → VariationData n} {C : DiskChain n} (h : TendstoVariation D l C)
include h

theorem eventually_rail_of_advance (i : Fin (n + 1)) (s : Side) {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 ((C.disk i).arcPos s (C.pos (tag i.succ s)) -
      (C.disk i).arcPos s (C.pos (tag i.castSucc s))))) :
    ∀ᶠ t in l, ((D t).disk i).arcPoint s
        (((D t).disk i).arcPos s ((D t).pos (tag i.castSucc s)) + δ t) =
          (D t).pos (tag i.succ s) →
      (D t).rail i s = ((D t).disk i).radius * δ t := by
  have ha := (h.tendsto_entrance_arcPos i s).add hδ
  rw [add_sub_cancel] at ha
  have hb := arcPos_mem_Ioo (axis_width C i) (C.exit_on i s) (tag_height C _ s)
  filter_upwards [ha.eventually_mem (Ioo_mem_nhds hb.1 hb.2)] with t ht he
  rw [VariationData.rail, ← he, Disk.arcPos_arcPoint _ _ (Ioo_subset_Ioc_self ht),
    add_sub_cancel_left]

theorem eventually_rail_eq_of_motion :
    ∀ᶠ t in l, ∀ i s, (D t).RigidOnRail C i s → (D t).rail i s = C.rail i s := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun s => ?_
  filter_upwards [h.eventually_rail_of_advance i s tendsto_const_nhds] with t ht
  rintro ⟨e, he, hd, hp, hq⟩
  have ha := he.map_advance s (C.entrance_on i s) (C.exit_on i s)
  rw [← hd, ← hp, ← hq] at ha
  rw [ht ha, hd]
  rfl

variable (hn : IsNormalized C) (hm : ∀ᶠ t in l, (D t).Incident)
include hn hm

theorem eventually_align_weight : ∀ᶠ t in l, (D t).align.weight = (D t).weight := by
  have hr : ∀ᶠ t in l, ∀ i s, (D t).align.rail i s = (D t).rail i s := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun s => ?_
    have hδ := (h.tendsto_exit_arcPos i s).sub (h.tendsto_entrance_arcPos i s)
    filter_upwards [(h.align hn).eventually_rail_of_advance i s hδ, hm] with t ht hi
    obtain ⟨hp, hq⟩ := hi.rail_on i s
    exact ht ((D t).motion_direct.map_advance s hp hq)
  filter_upwards [hr] with t ht
  funext e
  cases e with
  | rail i s => exact ht i s
  | rung j => exact (D t).align_dist (.gate j .upper) (.gate j .lower)

theorem eventually_aligned_rail_eq_of_motion :
    ∀ᶠ t in l, ∀ i s, (D t).RigidOnRail C i s → (D t).align.rail i s = C.rail i s := by
  filter_upwards [h.eventually_align_weight hn hm, h.eventually_rail_eq_of_motion]
    with t hw hr i s he
  exact (congrFun hw (.rail i s)).trans (hr i s he)

variable (ht : ∀ᶠ t in l, (D t).OrderedAtTies C)
include ht

theorem eventually_aligned_arcOrdered : ∀ᶠ t in l, (D t).align.ArcOrdered := by
  filter_upwards [h.eventually_align_weight hn hm, h.eventually_arcOrdered ht] with t hw ho i s
  have he : (D t).align.rail i s = (D t).rail i s := congrFun hw (.rail i s)
  rw [← (D t).align.rail_nonneg_iff, he, (D t).rail_nonneg_iff]
  exact ho i s

theorem eventually_aligned_chain :
    ∀ᶠ t in l, ∃ B : DiskChain n, B.disk = (D t).align.disk ∧ B.pos = (D t).align.pos ∧
      B.weight = (D t).weight ∧ B.L = dist ((D t).pos .source) ((D t).pos .sink) := by
  filter_upwards [h.eventually_aligned hn hm, h.eventually_aligned_arcOrdered hn hm ht,
    h.eventually_align_weight hn hm] with t hc ho hw
  exact ⟨hc.toDiskChain ho, rfl, rfl, (hc.toDiskChain_weight ho).trans hw,
    (D t).alignedChain_L hc ho⟩

theorem eventually_cap_bound {k : ℕ} (hk : n + 1 ≤ k) :
    ∀ᶠ t in l, (∀ e, 0 ≤ (D t).weight e) ∧
      Ladder.P (D t).weight ≤ R_n k * dist ((D t).pos .source) ((D t).pos .sink) := by
  filter_upwards [h.eventually_aligned_chain hn hm ht] with t hB
  obtain ⟨B, -, -, hw, hL⟩ := hB
  rw [← hw, ← hL]
  exact ⟨B.weight_nonneg, P_le_R_mul_L B hk⟩

end TendstoVariation
end DelaunayChains.MaximalChain
