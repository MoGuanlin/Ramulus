module

public import DelaunayChains.MaximalChain.RadialVariation
public import DelaunayChains.MaximalChain.VariationRails

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain.AdjacentWedges
open Filter Topology Ladder Side

variable {n : ℕ} {C : DiskChain (n + 2)} {j : Fin n} (h : AdjacentWedges C j)

section Fixed

variable (t : ℝ)

theorem tag_eq {l : Fin (n + 4)} (hl : l ≠ j.castSucc.succ.castSucc.succ) (s : Side) :
    (h.radialVariation t).pos (tag l s) = C.pos (tag l s) := by
  apply h.pos_eq
  intro he
  apply hl
  rw [← tagLevel_tag l s, he]
  rfl

theorem upper_tag (l : Fin (n + 4)) :
    (h.radialVariation t).pos (tag l upper) = C.pos (tag l upper) := by
  by_cases hl : l = j.castSucc.succ.castSucc.succ
  · rw [hl, tag_gate, h.gate_upper]
  exact h.tag_eq t hl upper

variable {i : Fin (n + 3)} (hl : i ≠ j.castSucc.succ.castSucc) (hr : i ≠ j.castSucc.succ.succ)
include hl hr

theorem endpoints_eq (s : Side) :
    (h.radialVariation t).pos (tag i.castSucc s) = C.pos (tag i.castSucc s) ∧
    (h.radialVariation t).pos (tag i.succ s) = C.pos (tag i.succ s) :=
  ⟨h.tag_eq t (Fin.strictMono_castSucc.injective.ne hr) s,
    h.tag_eq t (Fin.strictMono_succ.injective.ne hl) s⟩

theorem rail_eq (s : Side) : (h.radialVariation t).rail i s = C.rail i s := by
  obtain ⟨ha, hb⟩ := h.endpoints_eq t hl hr s
  rw [VariationData.rail, h.disk_eq t hl hr, ha, hb]
  rfl

end Fixed

theorem orderedAtTies (t : ℝ) : (h.radialVariation t).OrderedAtTies C := by
  apply VariationData.orderedAtTies_of_eq
  intro i s he
  cases s with
  | upper => rw [h.upper_tag, h.upper_tag, he]
  | lower =>
    have hz := (C.rail_eq_zero_iff i lower).mpr he
    have hl : i ≠ j.castSucc.succ.castSucc := by
      rintro rfl
      exact h.lower_pos.1.ne' hz
    have hr : i ≠ j.castSucc.succ.succ := by
      rintro rfl
      exact h.lower_pos.2.ne' hz
    obtain ⟨ha, hb⟩ := h.endpoints_eq t hl hr lower
    rw [ha, hb, he]

theorem eventually_arcOrdered :
    ∀ᶠ t in 𝓝 ‖B C j - A C j‖, (h.radialVariation t).ArcOrdered :=
  h.tendstoVariation.eventually_arcOrdered (.of_forall h.orderedAtTies)

theorem eventually_lower_pos :
    ∀ᶠ t in 𝓝 ‖B C j - A C j‖,
      0 < (h.radialVariation t).rail j.castSucc.succ.castSucc lower ∧
      0 < (h.radialVariation t).rail j.castSucc.succ.succ lower :=
  ((h.tendstoVariation.tendsto_rail _ _).eventually_const_lt h.lower_pos.1).and
    ((h.tendstoVariation.tendsto_rail _ _).eventually_const_lt h.lower_pos.2)

theorem upper_rail (t : ℝ) (i : Fin (n + 3)) :
    (h.radialVariation t).rail i upper = C.rail i upper := by
  by_cases hz : C.rail i upper = 0
  · rw [hz]
    apply VariationData.rail_eq_zero_of_eq
    rw [h.upper_tag, h.upper_tag, (C.rail_eq_zero_iff i upper).mp hz]
  obtain ⟨hl, hr⟩ := (adjacentWedges_iff C j).mp h
  apply h.rail_eq t
  · rintro rfl
    exact hz hl
  · rintro rfl
    exact hz hr

structure RadialCompetitor (t : ℝ) (D : DiskChain (n + 2)) : Prop where
  parameter_pos : 0 < t
  disk : D.disk = (h.radialVariation t).disk
  pos : D.pos = (h.radialVariation t).pos
  contact : D.contact = C.contact
  weight : D.weight = (h.radialVariation t).weight
  middle : D.weight (.rung j.castSucc.succ) = t
  upper_eq : ∀ i, D.rail i upper = C.rail i upper
  lower_pos : 0 < D.rail j.castSucc.succ.castSucc lower ∧ 0 < D.rail j.castSucc.succ.succ lower

theorem eventually_competitor :
    ∀ᶠ t in 𝓝 ‖B C j - A C j‖, ∃ D, h.RadialCompetitor t D := by
  filter_upwards [h.eventually_redrawn, h.eventually_contacts, h.eventually_arcOrdered,
    h.eventually_lower_pos] with t ht hc ho hp
  refine ⟨hc.toDiskChain ho, ht.1, rfl, rfl, h.contact_eq hc, hc.toDiskChain_weight ho,
    ?_, h.upper_rail t, hp⟩
  rw [hc.toDiskChain_weight ho, VariationData.weight, h.gate_upper, h.moving_lower]
  exact ht.2.1

namespace RadialCompetitor

variable {h} {t : ℝ} {D : DiskChain (n + 2)} (hd : h.RadialCompetitor t D)
include hd

theorem terminals : D.pos .source = C.pos .source ∧ D.pos .sink = C.pos .sink := by
  rw [hd.pos]
  exact ⟨rfl, rfl⟩

theorem L_eq : D.L = C.L := by
  rw [DiskChain.L, hd.terminals.1, hd.terminals.2]
  rfl

theorem normalized (hn : IsNormalized C) : IsNormalized D :=
  ⟨hd.terminals.1.trans hn.source, hd.terminals.2.trans hn.sink⟩

theorem wedges : AdjacentWedges D j := by
  rw [adjacentWedges_iff, hd.upper_eq, hd.upper_eq]
  exact (adjacentWedges_iff C j).mp h

theorem weight_eq {e : Edge (n + 2)} (hm : e ≠ .rung j.castSucc.succ)
    (hl : e ≠ .rail j.castSucc.succ.castSucc lower) (hr : e ≠ .rail j.castSucc.succ.succ lower) :
    D.weight e = C.weight e := by
  cases e with
  | rail i s =>
    cases s with
    | upper => exact hd.upper_eq i
    | lower =>
      rw [hd.weight]
      exact h.rail_eq t (fun he => hl (congrArg (Edge.rail · lower) he))
        (fun he => hr (congrArg (Edge.rail · lower) he)) lower
  | rung k =>
    have hk : k ≠ j.castSucc.succ := fun he => hm (congrArg Edge.rung he)
    rw [hd.weight, VariationData.weight, h.gate_eq t hk, h.gate_eq t hk,
      DiskChain.weight, DiskChain.g, tag_gate, tag_gate]

end RadialCompetitor
end DelaunayChains.MaximalChain.AdjacentWedges
