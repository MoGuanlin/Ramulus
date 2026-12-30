module

public import DelaunayChains.SaturatedGates.RadialVariation

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ}

structure RadialCompetitor (C : DiskChain n) (j : Fin n) (t : ℝ) (A : DiskChain n) : Prop where
  left : Wedge C j.castSucc upper
  right : Wedge C j.succ upper
  disk : A.disk = (radialVariation C j t).disk
  pos : A.pos = (radialVariation C j t).pos
  contact : A.contact = C.contact
  length : A.g j.castSucc.succ = t

variable {C A : DiskChain n} {j : Fin n} {t : ℝ}

namespace RadialCompetitor

theorem initial (h : RadialCompetitor C j (C.g j.castSucc.succ) A) : A = C := by
  have hd : A.disk = C.disk := by rw [h.disk, radialVariation.initial h.left h.right]; rfl
  have hp : A.pos = C.pos := by rw [h.pos, radialVariation.initial h.left h.right]; rfl
  have hc := h.contact
  cases A
  cases C
  congr

variable (h : RadialCompetitor C j t A)
include h

theorem terminals : A.pos .source = C.pos .source ∧ A.pos .sink = C.pos .sink := by
  rw [h.pos]
  exact ⟨rfl, rfl⟩

theorem separation : A.L = C.L := by
  rw [DiskChain.L, h.terminals.1, h.terminals.2, DiskChain.L]

theorem positive : 0 < t := (A.g_pos j).trans_eq h.length

theorem middle : A.pos (.gate j upper) = C.pos (.gate j upper) ∧
    A.pos (.gate j lower) = radialEnd C j t := by
  rw [h.pos, radialVariation.apex, radialVariation.moving]
  exact ⟨rfl, rfl⟩

theorem middle_line : line[ℝ, A.pos (.gate j upper), A.pos (.gate j lower)] =
    line[ℝ, C.pos (.gate j upper), C.pos (.gate j lower)] := by
  have hd := C.g_pos j
  rw [DiskChain.g, tag_gate, tag_gate] at hd
  rw [h.middle.1, h.middle.2]
  exact line_radialPoint (dist_pos.mp hd) h.positive

theorem pos_of_ne {k : Fin (n + 2)} (hk : k ≠ j.castSucc.succ) (s : Side) :
    A.pos (tag k s) = C.pos (tag k s) := by
  rw [h.pos, radialVariation.pos_of_ne C t hk]

theorem gate_of_ne {k : Fin (n + 2)} (hk : k ≠ j.castSucc.succ) :
    A.G k = C.G k ∧ A.g k = C.g k := by
  simp only [DiskChain.G, DiskChain.g, h.pos_of_ne hk, and_self]

theorem wedges : Wedge A j.castSucc upper ∧ Wedge A j.succ upper := by
  have keep (k : Fin (n + 1)) (hw : Wedge C k upper) : Wedge A k upper := by
    rw [wedge_iff, rail_eq_zero_iff, h.pos, radialVariation.upper_pos,
      radialVariation.upper_pos, hw.apex_eq]
  exact ⟨keep _ h.left, keep _ h.right⟩

theorem rail_of_ne {k : Fin (n + 1)} (hl : k ≠ j.castSucc) (hr : k ≠ j.succ) (s : Side) :
    A.rail k s = C.rail k s := by
  rw [DiskChain.rail, h.disk, h.pos, radialVariation.disk_of_ne C t hl hr,
    radialVariation.entrance_of_ne C t hr, radialVariation.exit_of_ne C t hl, DiskChain.rail]

theorem upper_rail (k : Fin (n + 1)) : A.rail k upper = C.rail k upper := by
  rcases eq_or_ne k j.castSucc with rfl | hl
  · exact h.wedges.1.zero.trans h.left.zero.symm
  rcases eq_or_ne k j.succ with rfl | hr
  · exact h.wedges.2.zero.trans h.right.zero.symm
  exact h.rail_of_ne hl hr upper

theorem zeros (k : Fin (n + 1)) (s : Side) : A.rail k s = 0 ↔ C.rail k s = 0 := by
  cases s with
  | upper => rw [h.upper_rail]
  | lower =>
    rcases eq_or_ne k j.castSucc with rfl | hl
    · exact iff_of_false h.wedges.1.pos.ne' h.left.pos.ne'
    rcases eq_or_ne k j.succ with rfl | hr
    · exact iff_of_false h.wedges.2.pos.ne' h.right.pos.ne'
    rw [h.rail_of_ne hl hr]

theorem strict_order {k : Fin (n + 1)} {s : Side} (hp : 0 < C.rail k s) :
    (A.disk k).arcPos s (A.pos (tag k.castSucc s)) <
      (A.disk k).arcPos s (A.pos (tag k.succ s)) := by
  have ha : 0 < A.rail k s := lt_of_le_of_ne (A.weight_nonneg (.rail k s))
    (Ne.symm ((h.zeros k s).not.mpr hp.ne'))
  rwa [DiskChain.rail, mul_pos_iff_of_pos_left (A.disk k).radius_pos, sub_pos] at ha

theorem weight_eq (e : Edge n) (hl : e ≠ .rail j.castSucc lower)
    (hr : e ≠ .rail j.succ lower) (hg : e ≠ .rung j) : A.weight e = C.weight e := by
  cases e with
  | rung i =>
    have hi : i ≠ j := fun he => hg (congrArg Edge.rung he)
    exact (h.gate_of_ne ((Fin.succ_injective _).ne ((Fin.castSucc_injective _).ne hi))).2
  | rail k s =>
    cases s with
    | upper => exact h.upper_rail k
    | lower =>
      simp only [ne_eq, Edge.rail.injEq, and_true] at hl hr
      exact h.rail_of_ne hl hr lower

end RadialCompetitor

theorem exists_radial_competitors (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ upper) :
    ∃ A : ℝ → DiskChain n, A (C.g j.castSucc.succ) = C ∧
      (∀ e, Tendsto (fun t => (A t).weight e) (𝓝 (C.g j.castSucc.succ)) (𝓝 (C.weight e))) ∧
      ∀ᶠ t in 𝓝 (C.g j.castSucc.succ), RadialCompetitor C j t (A t) := by
  classical
  let G := radialVariation C j
  let A t := if h : (G t).IsChain then (G t).toChain h else C
  have hc : ∀ᶠ t in 𝓝 (C.g j.castSucc.succ), (G t).IsChain :=
    radialVariation.eventually_isChain hl hr
  have ha (t) (h : (G t).IsChain) : A t = (G t).toChain h := dite_eq_left h
  have hm : ∀ᶠ t in 𝓝 (C.g j.castSucc.succ), RadialCompetitor C j t (A t) := by
    filter_upwards [hc, radialVariation.eventually_gates hl hr] with t ht ⟨_, hx, hd⟩
    rw [ha t ht]
    exact ⟨hl, hr, rfl, rfl, hx, hd⟩
  refine ⟨A, hm.self_of_nhds.initial, fun e => ?_, hm⟩
  refine ((radialVariation.tendsto hl hr).weight e).congr' ?_
  filter_upwards [hc] with t ht
  rw [ha t ht, GateData.toChain_weight]

end DelaunayChains.SaturatedGates
