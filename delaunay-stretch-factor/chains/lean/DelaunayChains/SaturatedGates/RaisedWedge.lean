module

public import DelaunayChains.SaturatedGates.OpeningRails

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ}

namespace raisedGates

variable (C : DiskChain n) (i : Fin (n + 1))

theorem tendsto : GateTendsto (raisedGates C i) (𝓝 0) C := by
  refine GateTendsto.ofDisks (D := fun s => (raisedGates C i s).disk)
    (u := fun _ => C.pos .source) (v := fun _ => C.pos .sink)
    (fun k => ?_) tendsto_const_nhds tendsto_const_nhds
  rcases eq_or_ne k i with rfl | hk
  · simp only [disk_self]
    exact (raisedDisk_spec C k).1
  · simp only [disk_of_ne C _ hk]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem eventually_order : ∀ᶠ s in 𝓝 0, GateOrder (raisedGates C i s) := by
  have ht := tendsto C i
  filter_upwards [ht.eventually_straddle, ht.eventually_centers, ht.eventually_contacts]
    with s hs hc hx
  exact ⟨C.source_axis, C.sink_axis, hs, hc, hx⟩

variable {C i} {l r : Fin n} {s : ℝ}

theorem eventually_incidence (hw : Wedge C i upper) :
    ∀ᶠ s in 𝓝 0, GateIncidence (raisedGates C i s) := by
  refine eventually_ofDisks_incidence C (D := fun s => (raisedGates C i s).disk)
    (u := fun _ => C.pos .source) (v := fun _ => C.pos .sink)
    (tendsto C i).disk (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_)
  · rw [disk_of_ne C s hw.internal.1.symm]
    exact C.source_on
  · rw [disk_of_ne C s hw.internal.2.symm]
    exact C.sink_on

theorem pos_of_ne (C : DiskChain n) (s : ℝ) {k : Fin (n + 2)}
    (hl : k ≠ i.castSucc) (hr : k ≠ i.succ) (a : Side) :
    (raisedGates C i s).pos (tag k a) = C.pos (tag k a) := by
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    cases k using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; rfl
    | cast j =>
      rw [tag_gate]
      exact gate_of_ne C s (fun he => hr (congrArg Fin.succ he))
        (fun he => hl ((Fin.castSucc_succ j).symm.trans (congrArg Fin.castSucc he))) a

theorem upper_rail (hw : Wedge C i upper)
    (hin : (raisedGates C i s).pos (tag i.castSucc upper) = C.pos (tag i.castSucc upper))
    (hout : (raisedGates C i s).pos (tag i.succ upper) = C.pos (tag i.succ upper))
    (k : Fin (n + 1)) : (raisedGates C i s).rail k upper = C.rail k upper := by
  have fixed (j : Fin (n + 2)) : (raisedGates C i s).pos (tag j upper) = C.pos (tag j upper) := by
    rcases eq_or_ne j i.castSucc with rfl | hl
    · exact hin
    rcases eq_or_ne j i.succ with rfl | hr
    · exact hout
    exact pos_of_ne C s hl hr upper
  rcases eq_or_ne k i with rfl | hk
  · rw [GateData.rail, hin, hout, hw.apex_eq, sub_self, mul_zero, hw.zero]
  · rw [GateData.rail, disk_of_ne C s hk, fixed, fixed, DiskChain.rail]

theorem rail_of_ne (C : DiskChain n) (s : ℝ) (hl : l.succ = i) (hr : r.castSucc = i)
    {k : Fin (n + 1)} (h₁ : k ≠ l.castSucc) (h₂ : k ≠ i) (h₃ : k ≠ r.succ) (a : Side) :
    (raisedGates C i s).rail k a = C.rail k a := by
  have hleft : k.succ ≠ i.castSucc := by
    rw [← hl, Fin.castSucc_succ]
    exact (Fin.succ_injective _).ne h₁
  have hright : k.castSucc ≠ i.succ := by
    rw [← hr, ← Fin.castSucc_succ]
    exact (Fin.castSucc_injective _).ne h₃
  rw [GateData.rail, disk_of_ne C s h₂, pos_of_ne C s hleft ((Fin.succ_injective _).ne h₂),
    pos_of_ne C s ((Fin.castSucc_injective _).ne h₂) hright, DiskChain.rail]

theorem rung_of_ne (C : DiskChain n) (s : ℝ) (hl : l.succ = i) (hr : r.castSucc = i)
    {j : Fin n} (h₁ : j ≠ l) (h₂ : j ≠ r) :
    (raisedGates C i s).weight (.rung j) = C.weight (.rung j) := by
  have hj := gate_of_ne (i := i) (j := j) C s
    (hr ▸ (Fin.castSucc_injective _).ne h₂) (hl ▸ (Fin.succ_injective _).ne h₁)
  simp only [GateData.weight, DiskChain.weight, GateData.g, DiskChain.g, tag_gate, hj]

end raisedGates

variable {C A : DiskChain n} {i : Fin (n + 1)} {l r : Fin n} {s : ℝ}

private theorem ordered_of_rail_eq {G : GateData n} {k : Fin (n + 1)} {a : Side}
    (he : G.rail k a = C.rail k a) :
    (G.disk k).arcPos a (G.pos (tag k.castSucc a)) ≤ (G.disk k).arcPos a (G.pos (tag k.succ a)) := by
  have h : 0 ≤ G.rail k a := (C.weight_nonneg (.rail k a)).trans_eq he.symm
  rwa [GateData.rail, mul_nonneg_iff_of_pos_left (G.disk k).radius_pos, sub_nonneg] at h

theorem Wedge.eventually_raised_isChain (hw : Wedge C i upper) :
    ∀ᶠ s in 𝓝[>] 0, (raisedGates C i s).IsChain := by
  obtain ⟨l, r, hl, hr, ho⟩ := hw.exists_openings
  have ht := raisedGates.tendsto C i
  filter_upwards [ho, (raisedGates.eventually_incidence hw).filter_mono nhdsWithin_le_nhds,
    (raisedGates.eventually_order C i).filter_mono nhdsWithin_le_nhds,
    ht.eventually_strict_order.filter_mono nhdsWithin_le_nhds] with s ⟨hL, hR⟩ hon hord hs
  refine ⟨hon, hord, fun k a => ?_⟩
  cases a with
  | upper => exact ordered_of_rail_eq (raisedGates.upper_rail hw hL.fixed hR.fixed k)
  | lower =>
    rcases eq_or_ne k l.castSucc with rfl | h₁
    · exact hL.strict_order.le
    rcases eq_or_ne k i with rfl | h₂
    · exact (hs k lower hw.pos).le
    rcases eq_or_ne k r.succ with rfl | h₃
    · exact hR.strict_order.le
    exact ordered_of_rail_eq (raisedGates.rail_of_ne C s hl hr h₁ h₂ h₃ lower)

structure RaisedCompetitor (C : DiskChain n) (i : Fin (n + 1)) (l r : Fin n)
    (s : ℝ) (A : DiskChain n) : Prop where
  disk : A.disk = (raisedGates C i s).disk
  pos : A.pos = (raisedGates C i s).pos
  apex : A.pos (tag i.castSucc upper) = C.pos (tag i.castSucc upper)
  upper_rail : ∀ k, A.rail k upper = C.rail k upper
  lower_rail : ∀ k, k ≠ l.castSucc → k ≠ i → k ≠ r.succ → A.rail k lower = C.rail k lower
  rung : ∀ j, j ≠ l → j ≠ r → A.weight (.rung j) = C.weight (.rung j)
  left_lt : C.rail l.castSucc lower < A.rail l.castSucc lower
  right_lt : C.rail r.succ lower < A.rail r.succ lower
  left_pair : C.weight (.rail l.castSucc lower) + C.weight (.rung l) <
    A.weight (.rail l.castSucc lower) + A.weight (.rung l)
  right_pair : C.weight (.rail r.succ lower) + C.weight (.rung r) <
    A.weight (.rail r.succ lower) + A.weight (.rung r)

theorem Wedge.exists_raised_competitors (hw : Wedge C i upper) :
    ∃ l r : Fin n, l.succ = i ∧ r.castSucc = i ∧
      ∃ A : ℝ → DiskChain n, A 0 = C ∧
        (∀ e, Tendsto (fun s => (A s).weight e) (𝓝[>] 0) (𝓝 (C.weight e))) ∧
        ∀ᶠ s in 𝓝[>] 0, RaisedCompetitor C i l r s (A s) := by
  classical
  obtain ⟨l, r, hl, hr, ho⟩ := hw.exists_openings
  let G := raisedGates C i
  let A s := if h : 0 < s ∧ (G s).IsChain then (G s).toChain h.2 else C
  have hc : ∀ᶠ s in 𝓝[>] 0, 0 < s ∧ (G s).IsChain :=
    eventually_mem_nhdsWithin.and hw.eventually_raised_isChain
  have ha (s) (h : 0 < s ∧ (G s).IsChain) : A s = (G s).toChain h.2 := dite_eq_left h
  refine ⟨l, r, hl, hr, A, dite_eq_right (fun h => lt_irrefl _ h.1), fun e => ?_, ?_⟩
  · refine (((raisedGates.tendsto C i).weight e).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hc] with s h
    rw [ha s h, GateData.toChain_weight]
  filter_upwards [hc, ho] with s h ⟨hL, hR⟩
  rw [ha s h]
  refine ⟨rfl, rfl, hL.fixed, raisedGates.upper_rail hw hL.fixed hR.fixed,
    fun _ h₁ h₂ h₃ => raisedGates.rail_of_ne C s hl hr h₁ h₂ h₃ lower,
    fun _ h₁ h₂ => raisedGates.rung_of_ne C s hl hr h₁ h₂, hL.rail_lt, hR.rail_lt, ?_, ?_⟩
  · have he := hL.add_gate_lt
    rw [← congrArg Fin.castSucc hl, Fin.castSucc_succ] at he
    exact he
  · have he := hR.add_gate_lt
    rw [← congrArg Fin.succ hr] at he
    exact he

namespace RaisedCompetitor

variable (h : RaisedCompetitor C i l r s A)
include h

theorem terminals : A.pos .source = C.pos .source ∧ A.pos .sink = C.pos .sink := by
  rw [h.pos]
  exact ⟨rfl, rfl⟩

theorem separation : A.L = C.L := by
  rw [DiskChain.L, h.terminals.1, h.terminals.2, DiskChain.L]

theorem disk_of_ne {k : Fin (n + 1)} (hk : k ≠ i) : A.disk k = C.disk k := by
  rw [h.disk, raisedGates.disk_of_ne C s hk]

theorem raised_disk :
    (A.disk i).center = raiseCenter (C.disk i).center s ∧
      (A.disk i).radius = dist (C.pos (tag i.castSucc upper)) (A.disk i).center := by
  constructor
  · rw [h.disk, raisedGates.disk_self, raisedDisk_center]
  · rw [← h.apex]
    exact (((A.disk i).mem_circle _).mp (A.entrance_on i upper)).symm

theorem wedge (hw : Wedge C i upper) : Wedge A i upper :=
  (wedge_iff A i upper).mpr ((h.upper_rail i).trans hw.zero)

theorem neighbors_pos : 0 < A.rail l.castSucc lower ∧ 0 < A.rail r.succ lower :=
  ⟨(C.weight_nonneg (.rail l.castSucc lower)).trans_lt h.left_lt,
    (C.weight_nonneg (.rail r.succ lower)).trans_lt h.right_lt⟩

theorem weight_eq (e : Edge n) (hi : e ≠ .rail i lower)
    (hl : e ≠ .rail l.castSucc lower) (hr : e ≠ .rail r.succ lower)
    (hlg : e ≠ .rung l) (hrg : e ≠ .rung r) : A.weight e = C.weight e := by
  cases e with
  | rung j =>
    exact h.rung j (fun he => hlg (congrArg Edge.rung he))
      (fun he => hrg (congrArg Edge.rung he))
  | rail k a =>
    cases a with
    | upper => exact h.upper_rail k
    | lower =>
      simp only [ne_eq, Edge.rail.injEq, and_true] at hi hl hr
      exact h.lower_rail k hl hi hr

end RaisedCompetitor

end DelaunayChains.SaturatedGates
