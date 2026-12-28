module

public import DelaunayStretch.LowerBound.RailExposure

@[expose] public noncomputable section

namespace DelaunayStretch
open Set Ladder
open scoped Function

namespace DiskChain

variable {n : ℕ} (Q : DiskChain n) {p : Pt}

def nonadjacentOverlap : Set Pt :=
  ⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i.succ < j.castSucc), Q.powerCell i ∩ Q.powerCell j

theorem mem_nonadjacentOverlap_iff :
    p ∈ Q.nonadjacentOverlap ↔ ∃ i j : Fin (n + 1),
      i.succ < j.castSucc ∧ p ∈ Q.powerCell i ∧ p ∈ Q.powerCell j := by
  simp only [nonadjacentOverlap, mem_iUnion, mem_inter_iff, exists_prop]

theorem isClosed_nonadjacentOverlap : IsClosed Q.nonadjacentOverlap :=
  isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => (Q.isClosed_powerCell i).inter (Q.isClosed_powerCell j)

theorem nonadjacentOverlap_subset_diskUnion : Q.nonadjacentOverlap ⊆ Q.diskUnion := by
  intro p hp
  obtain ⟨i, _, _, hi, _⟩ := Q.mem_nonadjacentOverlap_iff.mp hp
  exact Q.powerCell_subset_diskUnion i hi

theorem notMem_nonadjacentOverlap_of_axis (hp : y p = 0) : p ∉ Q.nonadjacentOverlap := by
  intro h
  obtain ⟨i, j, hij, hi, hj⟩ := Q.mem_nonadjacentOverlap_iff.mp h
  cases i using Fin.lastCases with
  | last => exact (Fin.le_last _).not_gt hij
  | cast a =>
    cases j using Fin.cases with
    | zero => exact (Fin.zero_le _).not_gt hij
    | succ b =>
      have hl : x p ≤ x (Q.contact a.castSucc.succ) :=
        le_of_not_gt fun hlt => ((Q.powerCell_power_lt_iff_on_axis a hp).2.mpr hlt).not_ge
          ((Q.mem_powerCell_iff.mp hi).2 _ (.next a))
      have hr : x (Q.contact b.castSucc.succ) ≤ x p :=
        le_of_not_gt fun hlt => ((Q.powerCell_power_lt_iff_on_axis b hp).1.mpr hlt).not_ge
          ((Q.mem_powerCell_iff.mp hj).2 _ (.prev b))
      exact (Q.contacts hij).not_ge (hr.trans hl)

end DiskChain

namespace LowerBound.TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}
  {i j : Fin (wingCount R n + wingCount R n + 1)}
  {k : Fin (wingCount R n + wingCount R n)} {p : Pt}

theorem pos_tag_mem_railCurve (l : Fin (wingCount R n + wingCount R n + 2)) (s : Side) :
    (twoWingChain C n).pos (tag l s) ∈ railCurve C n := by
  rw [← iUnion_arcs C n]
  cases l using Fin.cases with
  | zero => exact mem_iUnion₂.mpr ⟨0, s, entrance_mem_arc C 0 s⟩
  | succ i => exact mem_iUnion₂.mpr ⟨i, s, exit_mem_arc C i s⟩

theorem exists_openGate_of_mem_gate {l : Fin (wingCount R n + wingCount R n + 2)}
    (hΓ : p ∉ railCurve C n) (hg : p ∈ (twoWingChain C n).G l) :
    ∃ k, l = k.castSucc.succ ∧ p ∈ (twoWingChain C n).openGate k := by
  refine ((twoWingChain C n).mem_G_iff_endpoint_or_openGate.mp hg).resolve_left ?_
  rintro ⟨s, rfl⟩
  exact hΓ (pos_tag_mem_railCurve C l s)

theorem mem_openGate_of_mem_gate (hΓ : p ∉ railCurve C n)
    (hg : p ∈ (twoWingChain C n).G k.castSucc.succ) : p ∈ (twoWingChain C n).openGate k := by
  obtain ⟨l, he, hl⟩ := exists_openGate_of_mem_gate C hΓ hg
  rwa [Fin.strictMono_castSucc.injective (Fin.strictMono_succ.injective he)]

theorem mem_interior_of_incident_cells {S : Set Pt} (hΓ : p ∉ railCurve C n)
    (hi : p ∈ (twoWingChain C n).powerCell i) (hs : (twoWingChain C n).powerCell i ⊆ S)
    (hj : ∀ j, DiskChain.Neighbor i j → p ∈ (twoWingChain C n).powerCell j →
      (twoWingChain C n).powerCell j ⊆ S) : p ∈ interior S := by
  let Q := twoWingChain C n
  by_cases h : p ∈ interior (Q.powerCell i)
  · exact interior_mono hs h
  have hf : p ∈ frontier (Q.powerCell i) := ⟨subset_closure hi, h⟩
  rw [frontier_powerCell] at hf
  have ha : p ∉ ⋃ s, arc C n i s := fun hp =>
    hΓ ((iUnion_arcs C n).subset (mem_iUnion.mpr ⟨i, hp⟩))
  rcases hf.resolve_right ha with hg | hg
  · obtain ⟨k, he, hk⟩ := exists_openGate_of_mem_gate C hΓ hg
    have heq := Fin.strictMono_castSucc.injective (he.trans (Fin.castSucc_succ k).symm)
    subst i
    have hl := exit_gate_subset_powerCell C k.castSucc (Q.openGate_subset_gate k hk)
    exact interior_mono (union_subset (hj _ (.prev k) hl) hs)
      (openGate_subset_interior_union_powerCell C k hk)
  · obtain ⟨k, he, hk⟩ := exists_openGate_of_mem_gate C hΓ hg
    have heq := Fin.strictMono_succ.injective he
    subst i
    have hr := entrance_gate_subset_powerCell C k.succ (Q.openGate_subset_gate k hk)
    exact interior_mono (union_subset hs (hj _ (.next k) hr))
      (openGate_subset_interior_union_powerCell C k hk)

theorem exists_missing_powerCell (hΓ : p ∉ railCurve C n) (hij : i.succ < j.castSucc)
    (hi : p ∈ (twoWingChain C n).powerCell i) (hj : p ∈ (twoWingChain C n).powerCell j) :
    ∃ l, i < l ∧ l < j ∧ p ∉ (twoWingChain C n).powerCell l := by
  let Q := twoWingChain C n
  cases i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast k =>
    have hkj : k.succ < j := Fin.castSucc_lt_castSucc_iff.mp hij
    by_cases hk : p ∈ Q.powerCell k.succ
    · have hg := Q.powerCell_inter_subset_gate k ⟨hi, hk⟩
      have ha := mem_openGate_of_mem_gate C hΓ hg
      let l : Fin (wingCount R n + wingCount R n + 1) :=
        ⟨k.succ.val + 1, lt_of_le_of_lt hkj j.isLt⟩
      have hlt : k.castSucc < l :=
        k.castSucc_lt_succ.trans (show k.succ < l from Nat.lt_succ_self _)
      have hkl : DiskChain.Neighbor k.succ l := DiskChain.neighbor_iff.mpr (.inl rfl)
      have hl : p ∉ Q.powerCell l := fun hp =>
        ((strict_on_openGate_right C ha).2 l hkl hlt.ne').not_ge
          ((Q.mem_powerCell_iff.mp hp).2 _ hkl.symm)
      have hne : l ≠ j := fun he => hl (he.symm ▸ hj)
      exact ⟨l, hlt, lt_of_le_of_ne hkj hne, hl⟩
    · exact ⟨k.succ, k.castSucc_lt_succ, hkj, hk⟩

theorem mem_interior_nonadjacentOverlap (hΓ : p ∉ railCurve C n)
    (hp : p ∈ (twoWingChain C n).nonadjacentOverlap) :
    p ∈ interior (twoWingChain C n).nonadjacentOverlap := by
  let Q := twoWingChain C n
  obtain ⟨i, j, hij, hi, hj⟩ := Q.mem_nonadjacentOverlap_iff.mp hp
  obtain ⟨l, hil, hlj, hl⟩ := exists_missing_powerCell C hΓ hij hi hj
  have hleft : p ∈ interior (⋃ a < l, Q.powerCell a) := by
    have incl (a) (ha : a < l) : Q.powerCell a ⊆ ⋃ b < l, Q.powerCell b :=
      fun _ h => mem_iUnion₂.mpr ⟨a, ha, h⟩
    refine mem_interior_of_incident_cells C hΓ hi (incl i hil) ?_
    intro a hia ha
    have hne : a ≠ l := fun he => hl (he ▸ ha)
    refine incl a (lt_of_le_of_ne ?_ hne)
    cases hia with
    | next b => exact Fin.castSucc_lt_iff_succ_le.mp hil
    | prev b => exact b.castSucc_lt_succ.le.trans hil.le
  have hright : p ∈ interior (⋃ b > l, Q.powerCell b) := by
    have incl (b) (hb : l < b) : Q.powerCell b ⊆ ⋃ a > l, Q.powerCell a :=
      fun _ h => mem_iUnion₂.mpr ⟨b, hb, h⟩
    refine mem_interior_of_incident_cells C hΓ hj (incl j hlj) ?_
    intro b hjb hb
    have hne : l ≠ b := fun he => hl (he.symm ▸ hb)
    refine incl b (lt_of_le_of_ne ?_ hne)
    cases hjb with
    | next a => exact hlj.le.trans a.castSucc_lt_succ.le
    | prev a => exact Fin.le_castSucc_iff.mpr hlj
  have h : (⋃ a < l, Q.powerCell a) ∩ (⋃ b > l, Q.powerCell b) ⊆ Q.nonadjacentOverlap := by
    rintro q ⟨ha, hb⟩
    obtain ⟨a, hal, hqa⟩ := mem_iUnion₂.mp ha
    obtain ⟨b, hlb, hqb⟩ := mem_iUnion₂.mp hb
    exact Q.mem_nonadjacentOverlap_iff.mpr ⟨a, b,
      (Fin.succ_le_castSucc_iff.mpr hal).trans_lt (Fin.strictMono_castSucc hlb), hqa, hqb⟩
  exact interior_mono h (by rw [interior_inter]; exact ⟨hleft, hright⟩)

theorem disjoint_interior_diskUnion_nonadjacentOverlap (hn : 0 < n) :
    Disjoint (interior (twoWingChain C n).diskUnion) (twoWingChain C n).nonadjacentOverlap := by
  let Q := twoWingChain C n
  let k : Fin (wingCount R n + wingCount R n) := 0
  have hcover : interior Q.diskUnion ⊆ Q.nonadjacentOverlapᶜ ∪ interior Q.nonadjacentOverlap := by
    intro p hp
    by_cases h : p ∈ Q.nonadjacentOverlap
    · exact Or.inr (mem_interior_nonadjacentOverlap C
        ((disjoint_interior_diskUnion_railCurve C hn).notMem_of_mem_left hp) h)
    · exact Or.inl h
  rw [← subset_compl_iff_disjoint_right]
  exact (isPathConnected_interior_diskUnion C n).isConnected.isPreconnected.subset_left_of_subset_union
    Q.isClosed_nonadjacentOverlap.isOpen_compl isOpen_interior
    (disjoint_compl_left.mono_right interior_subset) hcover
    ⟨_, openGate_subset_interior_diskUnion C k (Q.contact_mem_openGate k),
      Q.notMem_nonadjacentOverlap_of_axis (Q.axis _)⟩

theorem nonadjacentOverlap_subset_railCurve (hn : 0 < n) :
    (twoWingChain C n).nonadjacentOverlap ⊆ railCurve C n := by
  let Q := twoWingChain C n
  rw [← frontier_diskUnion C hn, Q.isClosed_diskUnion.frontier_eq]
  exact fun _ hp => ⟨Q.nonadjacentOverlap_subset_diskUnion hp,
    (disjoint_interior_diskUnion_nonadjacentOverlap C hn).symm.notMem_of_mem_left hp⟩

theorem disjoint_interior_powerCell (hn : 0 < n) (hne : i ≠ j) :
    Disjoint (interior ((twoWingChain C n).powerCell i)) ((twoWingChain C n).powerCell j) := by
  let Q := twoWingChain C n
  by_cases hadj : DiskChain.Neighbor i j
  · exact Q.disjoint_interior_powerCell_of_neighbor hadj
  rw [DiskChain.neighbor_iff, not_or] at hadj
  refine disjoint_left.mpr fun p hi hj =>
    (disjoint_interior_diskUnion_nonadjacentOverlap C hn).notMem_of_mem_left
      (interior_mono (Q.powerCell_subset_diskUnion i) hi) (Q.mem_nonadjacentOverlap_iff.mpr ?_)
  rcases hne.lt_or_gt with h | h
  · exact ⟨i, j, lt_of_le_of_ne (Fin.succ_le_castSucc_iff.mpr h) hadj.1, interior_subset hi, hj⟩
  · exact ⟨j, i, lt_of_le_of_ne (Fin.succ_le_castSucc_iff.mpr h) hadj.2, hj, interior_subset hi⟩

theorem pairwise_disjoint_interior_powerCell (hn : 0 < n) :
    Pairwise (Disjoint on fun i => interior ((twoWingChain C n).powerCell i)) :=
  fun _ _ h => (disjoint_interior_powerCell C hn h).mono_right interior_subset

theorem diskUnion_sdiff_iUnion_interior_powerCell (hn : 0 < n) :
    let Q := twoWingChain C n
    Q.diskUnion \ (⋃ i, interior (Q.powerCell i)) = railCurve C n ∪ ⋃ k, Q.openGate k := by
  intro Q
  rw [← iUnion_frontier_powerCell C n]
  ext p
  constructor
  · rintro ⟨hp, h⟩
    rw [Q.diskUnion_eq_iUnion_powerCell] at hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨i, subset_closure hi, fun hi' => h (mem_iUnion.mpr ⟨i, hi'⟩)⟩
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rw [(Q.isClosed_powerCell i).frontier_eq] at hi
    refine ⟨Q.powerCell_subset_diskUnion i hi.1, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    rcases eq_or_ne j i with rfl | hne
    · exact hi.2 hj
    · exact (disjoint_interior_powerCell C hn hne).notMem_of_mem_left hj hi.1

theorem disjoint_gateNeighborhood_powerCell (hn : 0 < n)
    (hl : k.castSucc ≠ i) (hr : k.succ ≠ i) :
    Disjoint ((twoWingChain C n).gateNeighborhood k) ((twoWingChain C n).powerCell i) :=
  (twoWingChain C n).disjoint_gateNeighborhood_powerCell_of_disjoint
    (pairwise_disjoint_interior_powerCell C hn hl) (pairwise_disjoint_interior_powerCell C hn hr)

theorem mem_powerCell_iff_of_mem_openGate (hn : 0 < n) (hp : p ∈ (twoWingChain C n).openGate k) :
    p ∈ (twoWingChain C n).powerCell i ↔ i = k.castSucc ∨ i = k.succ := by
  constructor
  · intro hi
    by_contra h
    rw [not_or] at h
    exact (disjoint_gateNeighborhood_powerCell C hn (Ne.symm h.1) (Ne.symm h.2)).notMem_of_mem_left
      (openGate_subset_gateNeighborhood C k hp) hi
  · have hg := (twoWingChain C n).openGate_subset_gate k hp
    rintro (rfl | rfl)
    · exact exit_gate_subset_powerCell C k.castSucc hg
    · exact entrance_gate_subset_powerCell C k.succ hg

theorem pairwise_disjoint_openGate (hn : 0 < n) :
    Pairwise (Disjoint on (twoWingChain C n).openGate) := by
  intro k l hne
  refine disjoint_left.mpr fun p hk hl => ?_
  have hg := (twoWingChain C n).openGate_subset_gate l hl
  have hleft := (mem_powerCell_iff_of_mem_openGate C hn hk).mp
    (exit_gate_subset_powerCell C l.castSucc hg)
  have hright := (mem_powerCell_iff_of_mem_openGate C hn hk).mp
    (entrance_gate_subset_powerCell C l.succ hg)
  rcases hleft with he | he
  · exact hne (Fin.strictMono_castSucc.injective he.symm)
  · exact (he ▸ l.castSucc_lt_succ : k.succ < l.succ).not_ge
      (hright.elim (fun h => h.le.trans k.castSucc_lt_succ.le) Eq.le)

variable {a b : Fin (wingCount R n + wingCount R n + 2)}

theorem mem_gate_inter_railCurve_iff (hn : 0 < n) :
    p ∈ (twoWingChain C n).G a ∩ railCurve C n ↔
      ∃ s, p = (twoWingChain C n).pos (tag a s) := by
  rw [mem_inter_iff, DiskChain.mem_G_iff_endpoint_or_openGate]
  constructor
  · rintro ⟨he | ⟨k, _, hk⟩, hΓ⟩
    · exact he
    · exact ((disjoint_interior_diskUnion_railCurve C hn).notMem_of_mem_left
        (openGate_subset_interior_diskUnion C k hk) hΓ).elim
  · rintro ⟨s, rfl⟩
    exact ⟨Or.inl ⟨s, rfl⟩, pos_tag_mem_railCurve C a s⟩

theorem gate_inter_gate_subset_railCurve (hn : 0 < n) (hne : a ≠ b) :
    (twoWingChain C n).G a ∩ (twoWingChain C n).G b ⊆ railCurve C n := by
  rintro p ⟨ha, hb⟩
  by_contra hΓ
  obtain ⟨k, rfl, hk⟩ := exists_openGate_of_mem_gate C hΓ ha
  obtain ⟨l, rfl, hl⟩ := exists_openGate_of_mem_gate C hΓ hb
  have hkl : k ≠ l := fun h => hne (h ▸ rfl)
  exact (pairwise_disjoint_openGate C hn hkl).notMem_of_mem_left hk hl

end LowerBound.TwoWingChain
end DelaunayStretch
