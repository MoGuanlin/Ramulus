module

public import DelaunayStretch.Criticality.GateHalfPlanes

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Side Set
open scoped InnerProductSpace

variable {n : ℕ} (C : DiskChain n)

theorem axial_bounds (i : Fin (n + 1)) :
    x (C.pos .source) ≤ (C.disk i).axialLeft ∧ (C.disk i).axialRight ≤ x (C.pos .sink) := by
  rw [← C.axialLeft_zero, ← C.axialRight_last]
  exact ⟨C.strictMono_axialLeft.monotone (Fin.zero_le i),
    C.strictMono_axialRight.monotone (Fin.le_last i)⟩

theorem axial_width_le_L (i : Fin (n + 1)) :
    (C.disk i).axialRight - (C.disk i).axialLeft ≤ C.L := by
  rw [C.L_eq]
  exact sub_le_sub (C.axial_bounds i).2 (C.axial_bounds i).1

theorem center_mem_query (i : Fin (n + 1)) :
    x (C.disk i).center ∈ Ioo (x (C.pos .source)) (x (C.pos .sink)) :=
  Ioo_subset_Ioo (C.axial_bounds i).1 (C.axial_bounds i).2
    ((C.disk i).center_mem_axialInterval (C.abs_y_center_lt_radius i))

theorem eq_contact_of_mem_G (k : Fin (n + 2)) {p : Pt} (hp : p ∈ C.G k) (hy : y p = 0) :
    p = C.contact k := by
  cases k using Fin.cases with
  | zero => simpa [G, C.start] using hp
  | succ i =>
    cases i using Fin.lastCases with
    | last => simpa [G, C.finish] using hp
    | cast j => exact (C.power_eq_iff_on_axis j hy).mp (C.power_eq_of_mem_gate j hp)

theorem injective_G : Function.Injective C.G := by
  intro k l he
  have hm : C.contact k ∈ C.G l := he ▸ C.contact_mem_G k
  exact C.contacts.injective (congrArg x (C.eq_contact_of_mem_G l hm (C.axis k)))

theorem ne_axis_of_mem_consecutive_gates (i : Fin (n + 1)) {p : Pt}
    (hp : p ∈ C.G i.castSucc ∩ C.G i.succ) : y p ≠ 0 := by
  intro hy
  have he := (C.eq_contact_of_mem_G _ hp.1 hy).symm.trans (C.eq_contact_of_mem_G _ hp.2 hy)
  exact (C.contacts i.castSucc_lt_succ).ne (congrArg x he)

theorem mem_consecutive_gates_iff (i : Fin (n + 1)) (p : Pt) :
    p ∈ C.G i.castSucc ∩ C.G i.succ ↔ C.SharedEndpoint i p := by
  refine ⟨fun hp => ?_, SharedEndpoint.mem⟩
  cases i using Fin.cases with
  | zero =>
    have he : p = C.pos .source := by simpa [G] using hp.1
    exact (C.ne_axis_of_mem_consecutive_gates 0 hp (he.symm ▸ C.source_axis)).elim
  | succ j =>
    exact (C.next_gate_halfPlane j hp.2).2.mp (C.gateOffset_eq_zero_of_mem_gate j hp.1)

theorem disjoint_open_gate_neighbors (j : Fin n) :
    Disjoint (openSegment ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower)))
      (C.G j.castSucc.castSucc ∪ C.G j.succ.succ) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have hg : p ∈ C.G j.castSucc.succ := by
    rw [G, tag_gate, tag_gate]
    exact openSegment_subset_segment ℝ _ _ hp
  obtain ⟨hl, hr⟩ := C.open_gate_subset_openDisks j hp
  rcases hq with h | h
  · obtain ⟨s, he, _⟩ := (C.mem_consecutive_gates_iff j.castSucc p).mp ⟨h, hg⟩
    have hc : p ∈ (C.disk j.castSucc).circle := he.symm ▸ C.entrance_on _ s
    exact ((Disk.mem_openDisk _ _).mp hl).ne ((Disk.mem_circle _ _).mp hc)
  · obtain ⟨s, _, he⟩ := (C.mem_consecutive_gates_iff j.succ p).mp ⟨hg, h⟩
    have hc : p ∈ (C.disk j.succ).circle := he.symm ▸ C.exit_on _ s
    exact ((Disk.mem_openDisk _ _).mp hr).ne ((Disk.mem_circle _ _).mp hc)

theorem normal_incoming (j : Fin n) {p z : Pt} (hp : p ∈ C.G j.castSucc.castSucc)
    (hz : z ∈ C.G j.castSucc.succ) :
    0 ≤ ⟪C.normal j.castSucc.succ, z - p⟫_ℝ ∧
      (⟪C.normal j.castSucc.succ, z - p⟫_ℝ = 0 ↔ C.SharedEndpoint j.castSucc p) := by
  rw [← C.gateOffset_sub, C.gateOffset_eq_zero_of_mem_gate j hz, zero_sub, neg_nonneg, neg_eq_zero]
  exact C.prev_gate_halfPlane j hp

theorem normal_outgoing (j : Fin n) {z q : Pt} (hz : z ∈ C.G j.castSucc.succ)
    (hq : q ∈ C.G j.succ.succ) :
    0 ≤ ⟪C.normal j.castSucc.succ, q - z⟫_ℝ ∧
      (⟪C.normal j.castSucc.succ, q - z⟫_ℝ = 0 ↔ C.SharedEndpoint j.succ q) := by
  rw [← C.gateOffset_sub, C.gateOffset_eq_zero_of_mem_gate j hz, sub_zero]
  exact C.next_gate_halfPlane j hq

end DelaunayStretch.DiskChain
