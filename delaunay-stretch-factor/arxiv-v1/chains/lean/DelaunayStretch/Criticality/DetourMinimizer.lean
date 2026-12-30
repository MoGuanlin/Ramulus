module

public import DelaunayStretch.Criticality.GateSeparation
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Topology.Order.Compact

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Side Set

variable {n : ℕ} (C : DiskChain n)

def gateVisits : Set (Fin (n + 2) → Pt) := {z | ∀ i, z i ∈ C.G i}

def brokenLength (z : Fin (n + 2) → Pt) : ℝ :=
  ∑ i : Fin (n + 1), dist (z i.castSucc) (z i.succ)

def endpointVisits (z : Fin (n + 2) → Pt) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j : Fin n => ∃ s, z j.castSucc.succ = C.pos (.gate j s)

def endpointCount (z : Fin (n + 2) → Pt) : ℕ := (C.endpointVisits z).card

def fixedVisits (k : Fin n) (s : Side) : Set (Fin (n + 2) → Pt) :=
  C.gateVisits ∩ {z | z k.castSucc.succ = C.pos (.gate k s)}

variable {z : Fin (n + 2) → Pt} {j k : Fin n} {s : Side}

theorem visit_zero (hz : z ∈ C.gateVisits) : z 0 = C.pos .source := by
  simpa [G] using hz 0

theorem visit_last (hz : z ∈ C.gateVisits) : z (Fin.last (n + 1)) = C.pos .sink := by
  simpa [G] using hz (Fin.last (n + 1))

theorem mem_endpointVisits :
    j ∈ C.endpointVisits z ↔ ∃ t, z j.castSucc.succ = C.pos (.gate j t) := by
  simp [endpointVisits]

theorem endpointCount_le (z : Fin (n + 2) → Pt) : C.endpointCount z ≤ n := by
  simpa only [endpointCount, Fintype.card_fin] using (C.endpointVisits z).card_le_univ

theorem fixed_mem_endpointVisits (hz : z ∈ C.fixedVisits k s) : k ∈ C.endpointVisits z :=
  C.mem_endpointVisits.mpr ⟨s, hz.2⟩

theorem notMem_endpointVisits_iff (hz : z ∈ C.gateVisits) (j : Fin n) :
    j ∉ C.endpointVisits z ↔ z j.castSucc.succ ∈
      openSegment ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower)) := by
  rw [C.mem_endpointVisits]
  constructor
  · intro h
    have hg := hz j.castSucc.succ
    rw [G, tag_gate, tag_gate] at hg
    exact mem_openSegment_of_ne_left_right (fun e => h ⟨upper, e.symm⟩)
      (fun e => h ⟨lower, e.symm⟩) hg
  · rintro ho ⟨t, he⟩
    have hne : C.pos (.gate j upper) ≠ C.pos (.gate j lower) := by
      simpa only [g, tag_gate, dist_pos] using C.g_pos j
    rw [he] at ho
    cases t
    · exact hne (left_mem_openSegment_iff.mp ho)
    · exact hne (right_mem_openSegment_iff.mp ho)

theorem incident_dist_pos (hz : z ∈ C.gateVisits)
    (ho : z j.castSucc.succ ∈ openSegment ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower))) :
    0 < dist (z j.castSucc.castSucc) (z j.castSucc.succ) ∧
    0 < dist (z j.castSucc.succ) (z j.succ.succ) := by
  have h := disjoint_left.mp (C.disjoint_open_gate_neighbors j) ho
  exact ⟨dist_pos.mpr fun he => h (Or.inl (he ▸ hz j.castSucc.castSucc)),
    dist_pos.mpr fun he => h (Or.inr (he.symm ▸ hz j.succ.succ))⟩

theorem isCompact_G (i : Fin (n + 2)) : IsCompact (C.G i) := by
  rw [G, ← convexHull_pair]
  exact ((finite_singleton _).insert _).isCompact_convexHull ℝ

theorem isCompact_gateVisits : IsCompact C.gateVisits :=
  isCompact_pi_infinite (s := C.G) C.isCompact_G

theorem isCompact_fixedVisits (k : Fin n) (s : Side) : IsCompact (C.fixedVisits k s) :=
  C.isCompact_gateVisits.inter_right (isClosed_eq (continuous_apply _) continuous_const)

theorem fixedVisits_nonempty (k : Fin n) (s : Side) : (C.fixedVisits k s).Nonempty :=
  ⟨fun i => C.pos (tag i s), fun i => C.tag_mem_G i s, congrArg C.pos (tag_gate k s)⟩

theorem continuous_brokenLength : Continuous (brokenLength (n := n)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i.castSucc).dist (continuous_apply i.succ)

structure IsDetourMinimizer (k : Fin n) (s : Side) (z : Fin (n + 2) → Pt) : Prop where
  mem : z ∈ C.fixedVisits k s
  minimal : IsMinOn brokenLength (C.fixedVisits k s) z
  maximal : ∀ w ∈ C.fixedVisits k s, brokenLength w = brokenLength z →
    C.endpointCount w ≤ C.endpointCount z

theorem exists_detourMinimizer (k : Fin n) (s : Side) : ∃ z, C.IsDetourMinimizer k s z := by
  obtain ⟨u, hu, hmin⟩ := (C.isCompact_fixedVisits k s).exists_isMinOn
    (C.fixedVisits_nonempty k s) continuous_brokenLength.continuousOn
  let S := {w ∈ C.fixedVisits k s | brokenLength w = brokenLength u}
  have hne : S.Nonempty := ⟨u, hu, rfl⟩
  have hb : BddAbove (C.endpointCount '' S) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact C.endpointCount_le w
  obtain ⟨_, ⟨z, ⟨hz, he⟩, rfl⟩, hmax⟩ :=
    hb.exists_isGreatest_of_nonempty (hne.image C.endpointCount)
  refine ⟨z, hz, isMinOn_iff.mpr fun w hw => he.trans_le (isMinOn_iff.mp hmin w hw), ?_⟩
  exact fun w hw hwz => hmax ⟨w, ⟨hw, hwz.trans he⟩, rfl⟩

theorem exists_detourMinimizer_le (hz : z ∈ C.gateVisits) (hk : k ∈ C.endpointVisits z) :
    ∃ s w, z ∈ C.fixedVisits k s ∧ C.IsDetourMinimizer k s w ∧ brokenLength w ≤ brokenLength z := by
  obtain ⟨t, ht⟩ := C.mem_endpointVisits.mp hk
  obtain ⟨w, hw⟩ := C.exists_detourMinimizer k t
  exact ⟨t, w, ⟨hz, ht⟩, hw, isMinOn_iff.mp hw.minimal z ⟨hz, ht⟩⟩

theorem update_mem_gateVisits (hz : z ∈ C.gateVisits) {i : Fin (n + 2)} {p : Pt}
    (hp : p ∈ C.G i) : Function.update z i p ∈ C.gateVisits := by
  intro l
  by_cases h : l = i
  · subst l
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact hz l

theorem update_mem_fixedVisits (hz : z ∈ C.fixedVisits k s) (hj : j ≠ k) {p : Pt}
    (hp : p ∈ C.G j.castSucc.succ) :
    Function.update z j.castSucc.succ p ∈ C.fixedVisits k s := by
  have hne := (Fin.succ_injective _).ne ((Fin.castSucc_injective _).ne hj.symm)
  exact ⟨C.update_mem_gateVisits hz.1 hp, (Function.update_of_ne hne p z).trans hz.2⟩

theorem endpointVisits_update (z : Fin (n + 2) → Pt) (j : Fin n) (t : Side) :
    C.endpointVisits (Function.update z j.castSucc.succ (C.pos (.gate j t))) =
      insert j (C.endpointVisits z) := by
  ext i
  rw [C.mem_endpointVisits, Finset.mem_insert, C.mem_endpointVisits]
  by_cases h : i = j
  · subst i
    rw [Function.update_self]
    exact iff_of_true ⟨t, rfl⟩ (Or.inl rfl)
  · have hne := (Fin.succ_injective _).ne ((Fin.castSucc_injective _).ne h)
    rw [Function.update_of_ne hne, or_iff_right h]

theorem endpointCount_update (hj : j ∉ C.endpointVisits z) (t : Side) :
    C.endpointCount (Function.update z j.castSucc.succ (C.pos (.gate j t))) =
      C.endpointCount z + 1 := by
  rw [endpointCount, C.endpointVisits_update, Finset.card_insert_of_notMem hj, endpointCount]

def incidentLength (z : Fin (n + 2) → Pt) (j : Fin n) (p : Pt) : ℝ :=
  dist (z j.castSucc.castSucc) p + dist p (z j.succ.succ)

theorem brokenLength_update_sub (z : Fin (n + 2) → Pt) (j : Fin n) (p : Pt) :
    brokenLength (Function.update z j.castSucc.succ p) - brokenLength z =
      incidentLength z j p - incidentLength z j (z j.castSucc.succ) := by
  rw [brokenLength, brokenLength, ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ {j.castSucc, j.succ}) ?_]
  · have hr : j.succ.succ ≠ j.castSucc.succ :=
      (Fin.succ_injective _).ne j.castSucc_lt_succ.ne'
    rw [Finset.sum_pair j.castSucc_lt_succ.ne, Fin.castSucc_succ, Function.update_self,
      Function.update_of_ne j.castSucc.castSucc_lt_succ.ne, Function.update_of_ne hr,
      ← add_sub_add_comm]
    rfl
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hl : i.castSucc ≠ j.castSucc.succ := by
      rw [← Fin.castSucc_succ]
      exact (Fin.castSucc_injective _).ne hi.2
    have hr := (Fin.succ_injective _).ne hi.1
    rw [Function.update_of_ne hl, Function.update_of_ne hr, sub_self]

namespace IsDetourMinimizer

variable {C : DiskChain n} (h : C.IsDetourMinimizer k s z)
include h

theorem isMinOn_incidentLength (hj : j ≠ k) :
    IsMinOn (incidentLength z j) (C.G j.castSucc.succ) (z j.castSucc.succ) := by
  refine isMinOn_iff.mpr fun p hp => sub_nonneg.mp ?_
  rw [← brokenLength_update_sub]
  exact sub_nonneg.mpr (isMinOn_iff.mp h.minimal _ (C.update_mem_fixedVisits h.mem hj hp))

theorem ne_fixed_of_interior
    (ho : z j.castSucc.succ ∈ openSegment ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower))) :
    j ≠ k := by
  rintro rfl
  exact (C.notMem_endpointVisits_iff h.mem.1 j).mpr ho (C.fixed_mem_endpointVisits h.mem)

theorem incidentLength_lt_endpoint
    (ho : z j.castSucc.succ ∈ openSegment ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower)))
    (t : Side) :
    incidentLength z j (z j.castSucc.succ) < incidentLength z j (C.pos (.gate j t)) := by
  have hj := h.ne_fixed_of_interior ho
  have hp : C.pos (.gate j t) ∈ C.G j.castSucc.succ := by
    simpa only [tag_gate] using C.tag_mem_G j.castSucc.succ t
  refine lt_of_le_of_ne (isMinOn_iff.mp (h.isMinOn_incidentLength hj) _ hp) fun he => ?_
  have heq := sub_eq_zero.mp ((brokenLength_update_sub z j _).trans (sub_eq_zero.mpr he.symm))
  have hle := h.maximal _ (C.update_mem_fixedVisits h.mem hj hp) heq
  rw [C.endpointCount_update ((C.notMem_endpointVisits_iff h.mem.1 j).mpr ho)] at hle
  exact (Nat.lt_succ_self _).not_ge hle

end IsDetourMinimizer

end DelaunayStretch.DiskChain
