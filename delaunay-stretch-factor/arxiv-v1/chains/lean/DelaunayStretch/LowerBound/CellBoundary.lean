module

public import DelaunayStretch.LowerBound.CellRails

@[expose] public noncomputable section

namespace DelaunayStretch
open Set Ladder Side

namespace DiskChain

variable {n : ℕ} (Q : DiskChain n) {i j : Fin (n + 1)} {k : Fin n} {p : Pt}

theorem mem_gate_iff_power_eq_right (k : Fin n) :
    p ∈ Q.G k.castSucc.succ ↔ p ∈ (Q.disk k.succ).closedDisk ∧
      (Q.disk k.succ).power p = (Q.disk k.castSucc).power p := by
  rw [Q.mem_gate_iff_power_eq, ← Disk.power_nonpos_iff, ← Disk.power_nonpos_iff,
    eq_comm (a := (Q.disk k.succ).power p)]
  exact and_congr_left fun he => by rw [he]

theorem mem_frontier_powerCell_iff :
    p ∈ frontier (Q.powerCell i) ↔ p ∈ Q.powerCell i ∧
      (p ∈ Q.G i.castSucc ∪ Q.G i.succ ∨ p ∈ (Q.disk i).circle) := by
  rw [(Q.isClosed_powerCell i).frontier_eq, mem_sdiff, Q.mem_interior_powerCell_iff]
  refine and_congr_right fun hp => ?_
  obtain ⟨hd, hc⟩ := Q.mem_powerCell_iff.mp hp
  constructor
  · intro hn
    by_cases ho : p ∈ (Q.disk i).openDisk
    · have hn' : ¬ ∀ j, Neighbor i j → (Q.disk i).power p < (Q.disk j).power p :=
        fun h => hn ⟨ho, h⟩
      push Not at hn'
      obtain ⟨j, hj, hjp⟩ := hn'
      have he := (hc j hj).antisymm hjp
      left
      cases hj with
      | next k => exact Or.inr ((Q.mem_gate_iff_power_eq k).mpr ⟨hd, he⟩)
      | prev k => exact Or.inl ((Q.mem_gate_iff_power_eq_right k).mpr ⟨hd, he⟩)
    · right
      rw [Disk.circle, ← Metric.closedBall_sdiff_ball]
      exact ⟨hd, ho⟩
  · rintro (hg | hs) ⟨ho, hlt⟩
    · rcases hg with hg | hg
      · cases i using Fin.cases with
        | zero =>
          simp only [Fin.castSucc_zero, G, tag_zero, segment_same, mem_singleton_iff] at hg
          exact disjoint_left.mp Metric.sphere_disjoint_ball Q.source_on (hg ▸ ho)
        | succ k => exact (hlt _ (.prev k)).ne (Q.power_eq_on_gate k hg).symm
      · cases i using Fin.lastCases with
        | last =>
          simp only [Fin.succ_last, G, tag_last, segment_same, mem_singleton_iff] at hg
          exact disjoint_left.mp Metric.sphere_disjoint_ball Q.sink_on (hg ▸ ho)
        | cast k => exact (hlt _ (.next k)).ne (Q.power_eq_on_gate k hg)
    · exact disjoint_left.mp Metric.sphere_disjoint_ball hs ho

def openGate (k : Fin n) : Set Pt :=
  openSegment ℝ (Q.pos (.gate k upper)) (Q.pos (.gate k lower))

theorem contact_mem_openGate (k : Fin n) : Q.contact k.castSucc.succ ∈ Q.openGate k :=
  Q.contact_mem k

theorem openGate_subset_gate (k : Fin n) : Q.openGate k ⊆ Q.G k.castSucc.succ := by
  rw [G, tag_gate, tag_gate]
  exact openSegment_subset_segment ℝ _ _

theorem mem_G_iff_endpoint_or_openGate {l : Fin (n + 2)} :
    p ∈ Q.G l ↔ (∃ s, p = Q.pos (tag l s)) ∨
      ∃ k : Fin n, l = k.castSucc.succ ∧ p ∈ Q.openGate k := by
  constructor
  · intro hp
    cases l using Fin.cases with
    | zero => exact Or.inl ⟨upper, by simpa [G] using hp⟩
    | succ l =>
      cases l using Fin.lastCases with
      | last => exact Or.inl ⟨upper, by simpa [G] using hp⟩
      | cast k =>
        rw [G, ← insert_endpoints_openSegment] at hp
        rcases hp with h | h | h
        · exact Or.inl ⟨upper, h⟩
        · exact Or.inl ⟨lower, h⟩
        · rw [tag_gate, tag_gate] at h
          exact Or.inr ⟨k, rfl, h⟩
  · rintro (⟨s, rfl⟩ | ⟨k, rfl, hk⟩)
    · cases s
      · exact left_mem_segment ..
      · exact right_mem_segment ..
    · exact Q.openGate_subset_gate k hk

theorem openGate_subset_openDisks (k : Fin n) :
    Q.openGate k ⊆ (Q.disk k.castSucc).openDisk ∩ (Q.disk k.succ).openDisk := by
  have hne : Q.pos (.gate k upper) ≠ Q.pos (.gate k lower) :=
    ne_of_apply_ne y ((Q.straddle k).2.trans (Q.straddle k).1).ne'
  have hu := Q.gate_on k upper
  have hl := Q.gate_on k lower
  exact subset_inter
    (openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall hu.1)
      (Metric.sphere_subset_closedBall hl.1) hne)
    (openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall hu.2)
      (Metric.sphere_subset_closedBall hl.2) hne)

theorem isExposed_powerCell_power_eq (hij : Neighbor i j) :
    IsExposed ℝ (Q.powerCell i)
      (Q.powerCell i ∩ {p | (Q.disk i).power p = (Q.disk j).power p}) := by
  simpa only [Disk.powerDiff_apply, sub_eq_zero] using
    Transfer.isExposed_zero_of_nonpos (A := Q.powerCell i) ((Q.disk i).powerDiff (Q.disk j))
      (fun _ hp => sub_nonpos.mpr ((Q.mem_powerCell_iff.mp hp).2 j hij))

theorem power_lt_on_openGate (hg : Q.G k.castSucc.succ ⊆ Q.powerCell i)
    (hp : p ∈ Q.openGate k) (hij : Neighbor i j) (hl : j ≠ k.castSucc) (hr : j ≠ k.succ) :
    (Q.disk i).power p < (Q.disk j).power p := by
  have hm := hg (Q.openGate_subset_gate k hp)
  refine lt_of_le_of_ne ((Q.mem_powerCell_iff.mp hm).2 j hij) fun he => ?_
  have hx := Q.isExposed_powerCell_power_eq hij
  have hc := Q.contact_mem_G k.castSucc.succ
  rw [G, tag_gate, tag_gate] at hg hc
  have ha := hg (left_mem_segment ..)
  have hb := hg (right_mem_segment ..)
  have hs := (hx.convex (Q.convex_powerCell i)).segment_subset
    (hx.isExtreme.left_mem_of_mem_openSegment ha hb ⟨hm, he⟩ hp)
    (hx.isExtreme.right_mem_of_mem_openSegment ha hb ⟨hm, he⟩ hp)
  have heq : (Q.disk i).power (Q.contact k.castSucc.succ) =
      (Q.disk j).power (Q.contact k.castSucc.succ) := (hs hc).2
  have unique (l : Fin n) (h : (Q.disk l.castSucc).power (Q.contact k.castSucc.succ) =
      (Q.disk l.succ).power (Q.contact k.castSucc.succ)) : k = l :=
    Fin.strictMono_castSucc.injective (Fin.strictMono_succ.injective
      (Q.contacts.injective (congrArg x ((Q.powerCell_power_eq_iff_on_axis l (Q.axis _)).mp h))))
  cases hij with
  | next l => exact hr (congrArg Fin.succ (unique l heq).symm)
  | prev l => exact hl (congrArg Fin.castSucc (unique l heq.symm).symm)

end DiskChain

namespace LowerBound.TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}
  {k : Fin (wingCount R n + wingCount R n)} {p : Pt}

theorem frontier_powerCell (i : Fin (wingCount R n + wingCount R n + 1)) :
    frontier ((twoWingChain C n).powerCell i) =
      (twoWingChain C n).G i.castSucc ∪ (twoWingChain C n).G i.succ ∪ ⋃ s, arc C n i s := by
  have hg := union_subset (entrance_gate_subset_powerCell C i) (exit_gate_subset_powerCell C i)
  rw [← circle_inter_powerCell, inter_comm ((twoWingChain C n).disk i).circle,
    ← inter_eq_self_of_subset_right hg, ← inter_union_distrib_left]
  exact Set.ext fun _ => (twoWingChain C n).mem_frontier_powerCell_iff

theorem iUnion_frontier_powerCell (n : ℕ) :
    (⋃ i, frontier ((twoWingChain C n).powerCell i)) =
      railCurve C n ∪ ⋃ k, (twoWingChain C n).openGate k := by
  let Q := twoWingChain C n
  rw [← iUnion_arcs C n]
  simp_rw [frontier_powerCell]
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, (hg | hg) | ha⟩
    · rcases Q.mem_G_iff_endpoint_or_openGate.mp hg with ⟨s, rfl⟩ | ⟨j, _, hj⟩
      · exact Or.inl ⟨i, s, entrance_mem_arc C i s⟩
      · exact Or.inr ⟨j, hj⟩
    · rcases Q.mem_G_iff_endpoint_or_openGate.mp hg with ⟨s, rfl⟩ | ⟨j, _, hj⟩
      · exact Or.inl ⟨i, s, exit_mem_arc C i s⟩
      · exact Or.inr ⟨j, hj⟩
    · exact Or.inl ⟨i, ha⟩
  · rintro (⟨i, ha⟩ | ⟨j, hj⟩)
    · exact ⟨i, Or.inr ha⟩
    · exact ⟨j.castSucc, Or.inl (Or.inr (Q.openGate_subset_gate j hj))⟩

theorem diskUnion_decomposition (n : ℕ) :
    (twoWingChain C n).diskUnion = (⋃ i, interior ((twoWingChain C n).powerCell i)) ∪
      (railCurve C n ∪ ⋃ k, (twoWingChain C n).openGate k) := by
  rw [← iUnion_frontier_powerCell, ← iUnion_union_distrib]
  simp_rw [← closure_eq_interior_union_frontier, ((twoWingChain C n).isClosed_powerCell _).closure_eq]
  exact (twoWingChain C n).diskUnion_eq_iUnion_powerCell

theorem strict_on_openGate_left (hp : p ∈ (twoWingChain C n).openGate k) :
    let Q := twoWingChain C n
    p ∈ (Q.disk k.castSucc).openDisk ∧ ∀ j, DiskChain.Neighbor k.castSucc j → j ≠ k.succ →
      (Q.disk k.castSucc).power p < (Q.disk j).power p :=
  ⟨((twoWingChain C n).openGate_subset_openDisks k hp).1, fun _ hj hne =>
    (twoWingChain C n).power_lt_on_openGate (exit_gate_subset_powerCell C k.castSucc)
      hp hj hj.ne.symm hne⟩

theorem strict_on_openGate_right (hp : p ∈ (twoWingChain C n).openGate k) :
    let Q := twoWingChain C n
    p ∈ (Q.disk k.succ).openDisk ∧ ∀ j, DiskChain.Neighbor k.succ j → j ≠ k.castSucc →
      (Q.disk k.succ).power p < (Q.disk j).power p :=
  ⟨((twoWingChain C n).openGate_subset_openDisks k hp).2, fun _ hj hne =>
    (twoWingChain C n).power_lt_on_openGate (entrance_gate_subset_powerCell C k.succ)
      hp hj hne hj.ne.symm⟩

end LowerBound.TwoWingChain
end DelaunayStretch
