module

public import DelaunayStretch.LowerBound.CellBoundary

@[expose] public noncomputable section

namespace DelaunayStretch
open Set

namespace DiskChain

variable {n : ℕ} (Q : DiskChain n) {i j : Fin (n + 1)} {k : Fin n} {p : Pt}

def strictCutsExcept (i j : Fin (n + 1)) : Set Pt :=
  (Q.disk i).openDisk ∩ ⋂ l, ⋂ (_ : Neighbor i l ∧ l ≠ j),
    {p | (Q.disk i).power p < (Q.disk l).power p}

theorem mem_strictCutsExcept_iff :
    p ∈ Q.strictCutsExcept i j ↔ p ∈ (Q.disk i).openDisk ∧
      ∀ l, Neighbor i l → l ≠ j → (Q.disk i).power p < (Q.disk l).power p := by
  simp only [strictCutsExcept, mem_inter_iff, mem_iInter, mem_ofPred, and_imp]

theorem isOpen_strictCutsExcept (i j : Fin (n + 1)) : IsOpen (Q.strictCutsExcept i j) :=
  Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (Q.disk i).continuous_power (Q.disk l).continuous_power)

theorem mem_powerCell_iff_of_strictCutsExcept (hij : Neighbor i j)
    (hp : p ∈ Q.strictCutsExcept i j) :
    p ∈ Q.powerCell i ↔ (Q.disk i).power p ≤ (Q.disk j).power p := by
  obtain ⟨hd, hc⟩ := Q.mem_strictCutsExcept_iff.mp hp
  rw [Q.mem_powerCell_iff]
  refine ⟨fun h => h.2 j hij, fun h => ⟨Metric.ball_subset_closedBall hd, fun l hl => ?_⟩⟩
  rcases eq_or_ne l j with rfl | hne
  · exact h
  · exact (hc l hl hne).le

def gateNeighborhood (k : Fin n) : Set Pt :=
  Q.strictCutsExcept k.castSucc k.succ ∩ Q.strictCutsExcept k.succ k.castSucc

theorem isOpen_gateNeighborhood (k : Fin n) : IsOpen (Q.gateNeighborhood k) :=
  (Q.isOpen_strictCutsExcept _ _).inter (Q.isOpen_strictCutsExcept _ _)

theorem gateNeighborhood_subset_interior_union (k : Fin n) :
    Q.gateNeighborhood k ⊆ interior (Q.powerCell k.castSucc ∪ Q.powerCell k.succ) := by
  refine interior_maximal (fun p hp => ?_) (Q.isOpen_gateNeighborhood k)
  rw [mem_union, Q.mem_powerCell_iff_of_strictCutsExcept (.next k) hp.1,
    Q.mem_powerCell_iff_of_strictCutsExcept (.prev k) hp.2]
  exact le_total _ _

theorem disjoint_gateNeighborhood_powerCell_of_disjoint
    (hl : Disjoint (interior (Q.powerCell k.castSucc)) (interior (Q.powerCell i)))
    (hr : Disjoint (interior (Q.powerCell k.succ)) (interior (Q.powerCell i))) :
    Disjoint (Q.gateNeighborhood k) (Q.powerCell i) := by
  have hd := disjoint_union_left.mpr
    ⟨hl.closure_left isOpen_interior, hr.closure_left isOpen_interior⟩
  rw [Q.closure_interior_powerCell, Q.closure_interior_powerCell] at hd
  have h := hd.mono_left ((Q.gateNeighborhood_subset_interior_union k).trans interior_subset)
  simpa only [Q.closure_interior_powerCell] using h.closure_right (Q.isOpen_gateNeighborhood k)

theorem isPathConnected_of_cellInteriors {S : Set Pt} (hs : S ⊆ Q.diskUnion)
    (hi : ∀ i, interior (Q.powerCell i) ⊆ S)
    (hc : ∀ k : Fin n, Q.contact k.castSucc.succ ∈ S) : IsPathConnected S := by
  have link (i : Fin (n + 1)) {p q : Pt} (hp : p ∈ Q.powerCell i) (hp' : p ∈ S)
      (hq : q ∈ Q.powerCell i) (hq' : q ∈ S) : JoinedIn S p q := by
    obtain ⟨a, ha⟩ := Q.interior_powerCell_nonempty i
    have reach {b : Pt} (hb : b ∈ Q.powerCell i) (hb' : b ∈ S) : JoinedIn S a b := by
      apply JoinedIn.of_segment_subset
      rw [← insert_endpoints_openSegment]
      exact insert_subset (hi i ha) (insert_subset hb'
        (((Q.convex_powerCell i).openSegment_interior_self_subset_interior ha hb).trans (hi i)))
    exact (reach hp hp').symm.trans (reach hq hq')
  obtain ⟨a, ha⟩ := Q.interior_powerCell_nonempty 0
  have visit (i : Fin (n + 1)) : ∀ p ∈ Q.powerCell i, p ∈ S → JoinedIn S a p := by
    induction i using Fin.induction with
    | zero => exact fun _ hp hp' => link 0 (interior_subset ha) (hi 0 ha) hp hp'
    | succ k ih =>
      obtain ⟨hl, hr⟩ := Q.contact_mem_powerCell_inter k
      exact fun _ hp hp' => (ih _ hl (hc k)).trans (link k.succ hr (hc k) hp hp')
  refine ⟨a, hi 0 ha, fun p hp => ?_⟩
  have h := hs hp
  rw [Q.diskUnion_eq_iUnion_powerCell] at h
  obtain ⟨i, hpi⟩ := mem_iUnion.mp h
  exact visit i p hpi hp

end DiskChain

namespace LowerBound.TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}
  {k : Fin (wingCount R n + wingCount R n)} {p : Pt}

theorem openGate_subset_gateNeighborhood (k : Fin (wingCount R n + wingCount R n)) :
    (twoWingChain C n).openGate k ⊆ (twoWingChain C n).gateNeighborhood k := by
  intro p hp
  let Q := twoWingChain C n
  exact ⟨Q.mem_strictCutsExcept_iff.mpr (strict_on_openGate_left C hp),
    Q.mem_strictCutsExcept_iff.mpr (strict_on_openGate_right C hp)⟩

theorem openGate_subset_interior_union_powerCell (k : Fin (wingCount R n + wingCount R n)) :
    let Q := twoWingChain C n
    Q.openGate k ⊆ interior (Q.powerCell k.castSucc ∪ Q.powerCell k.succ) :=
  (openGate_subset_gateNeighborhood C k).trans
    ((twoWingChain C n).gateNeighborhood_subset_interior_union k)

theorem openGate_subset_interior_diskUnion (k : Fin (wingCount R n + wingCount R n)) :
    (twoWingChain C n).openGate k ⊆ interior (twoWingChain C n).diskUnion := by
  let Q := twoWingChain C n
  exact (openGate_subset_interior_union_powerCell C k).trans (interior_mono
    (union_subset (Q.powerCell_subset_diskUnion _) (Q.powerCell_subset_diskUnion _)))

theorem isPathConnected_interior_diskUnion (n : ℕ) :
    IsPathConnected (interior (twoWingChain C n).diskUnion) := by
  let Q := twoWingChain C n
  exact Q.isPathConnected_of_cellInteriors interior_subset
    (fun i => interior_mono (Q.powerCell_subset_diskUnion i))
    (fun k => openGate_subset_interior_diskUnion C k (Q.contact_mem_openGate k))

theorem frontier_diskUnion_subset_railCurve (n : ℕ) :
    frontier (twoWingChain C n).diskUnion ⊆ railCurve C n := by
  let Q := twoWingChain C n
  rw [Q.isClosed_diskUnion.frontier_eq]
  rintro p ⟨hp, hn⟩
  rw [diskUnion_decomposition C n] at hp
  rcases hp with hi | hg | hg
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hi
    exact (hn (interior_mono (Q.powerCell_subset_diskUnion i) hi)).elim
  · exact hg
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hg
    exact (hn (openGate_subset_interior_diskUnion C k hk)).elim

end LowerBound.TwoWingChain
end DelaunayStretch
