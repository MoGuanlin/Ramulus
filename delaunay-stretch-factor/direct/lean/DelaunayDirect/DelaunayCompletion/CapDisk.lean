module

public import DelaunayDirect.DelaunayCompletion.ExposedArcs

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open IndexedFaces

theorem IndexedFaces.DiskAtEdge.reverse_arcs {ι : Type*} [DecidableEq ι]
    {F : Finset (ι × ι × ι)} {x y : ι} {B : Set (ι → ℝ)} (d : DiskAtEdge F x y B) :
    BoundaryArcs (edgeParam d.exposed.ne.symm) (unitInterval.symmHomeomorph.trans d.rim) := by
  refine ⟨?_, d.arcs.closed_rim, fun s t => ?_⟩
  · rw [segment_symm]
    exact d.arcs.closed_cut
  · rw [edgeParam_reverse d.exposed.ne]
    exact d.arcs.reverse.eq_iff s t

namespace CapIndex

variable {l j r i m k : ℕ} {w : ℕ → ℝ}

def slotPath (l r : ℕ) : Set (ℕ → ℝ) :=
  ⋃ s ∈ Set.Ico l r, segment ℝ (basisVertex s) (basisVertex (s + 1))

theorem mem_slotPath :
    w ∈ slotPath l r ↔ ∃ s ∈ Set.Ico l r, w ∈ segment ℝ (basisVertex s) (basisVertex (s + 1)) := by
  simp only [slotPath, Set.mem_iUnion, exists_prop]

@[simp] theorem slotPath_self (l : ℕ) : slotPath l l = ∅ := by simp [slotPath]

theorem slotPath_single (l : ℕ) :
    slotPath l (l + 1) = segment ℝ (basisVertex l) (basisVertex (l + 1)) := by
  rw [slotPath, ← Finset.coe_Ico, Nat.Ico_succ_singleton, Finset.coe_singleton,
    Set.biUnion_singleton]

theorem slotPath_split (hl : l ≤ j) (hr : j ≤ r) :
    slotPath l r = slotPath l j ∪ slotPath j r := by
  unfold slotPath
  rw [← Set.Ico_union_Ico_eq_Ico hl hr, Set.biUnion_union]

theorem slotPath_left (hlr : l < r) :
    slotPath l r = segment ℝ (basisVertex l) (basisVertex (l + 1)) ∪ slotPath (l + 1) r := by
  rw [slotPath_split (Nat.le_succ l) hlr, slotPath_single]

theorem slotPath_right (hlr : l ≤ r) :
    slotPath l (r + 1) = slotPath l r ∪ segment ℝ (basisVertex r) (basisVertex (r + 1)) := by
  rw [slotPath_split hlr (Nat.le_succ r), slotPath_single]

theorem basisVertex_mem_slotPath (hlr : l < r) :
    basisVertex i ∈ slotPath l r ↔ i ∈ Set.Icc l r := by
  simp only [mem_slotPath, Set.mem_Ico, basisVertex_mem_segment, Set.mem_Icc]
  constructor
  · rintro ⟨s, hs, hi⟩
    omega
  · intro hi
    by_cases h : i = r
    · exact ⟨r - 1, by omega, Or.inr (by omega)⟩
    · exact ⟨i, by omega, Or.inl rfl⟩

theorem slotPath_apex (hm : 0 < m) :
    slotPath (aSlot m 1) (bSlot m 1) = twoSides (bSlot m 1) m (aSlot m 1) := by
  have ha : aSlot m 1 + 1 = m := Nat.sub_add_cancel hm
  have hab : aSlot m 1 < bSlot m 1 := by unfold bSlot; omega
  rw [slotPath_left hab, ha, bSlot, slotPath_single, twoSides, Set.union_comm,
    segment_symm ℝ (basisVertex m) (basisVertex (m + 1)),
    segment_symm ℝ (basisVertex (aSlot m 1)) (basisVertex m)]

theorem slotPath_lower (hkm : k < m) :
    slotPath (aSlot m (k + 1)) (bSlot m k) = slotPath (aSlot m k) (bSlot m k) ∪
      segment ℝ (basisVertex (aSlot m k)) (basisVertex (aSlot m (k + 1))) := by
  have ha : aSlot m (k + 1) + 1 = aSlot m k := by unfold aSlot; omega
  have hab : aSlot m (k + 1) < bSlot m k := by unfold aSlot bSlot; omega
  rw [slotPath_left hab, ha, Set.union_comm, segment_symm]

theorem slotPath_upper (m k : ℕ) :
    slotPath (aSlot m (k + 1)) (bSlot m (k + 1)) =
      segment ℝ (basisVertex (bSlot m (k + 1))) (basisVertex (bSlot m k)) ∪
        slotPath (aSlot m (k + 1)) (bSlot m k) := by
  have hab : aSlot m (k + 1) ≤ bSlot m k := by unfold aSlot bSlot; omega
  rw [show bSlot m (k + 1) = bSlot m k + 1 from rfl, slotPath_right hab, Set.union_comm,
    segment_symm]

theorem strip_disks (hk : k ∈ Set.Ico 1 m)
    (d : DiskAtEdge (through m k) (bSlot m k) (aSlot m k) (slotPath (aSlot m k) (bSlot m k))) :
    Nonempty (DiskAtEdge (afterLower m k) (bSlot m k) (aSlot m (k + 1))
      (slotPath (aSlot m (k + 1)) (bSlot m k))) ∧
    Nonempty (DiskAtEdge (through m (k + 1)) (bSlot m (k + 1)) (aSlot m (k + 1))
      (slotPath (aSlot m (k + 1)) (bSlot m (k + 1)))) := by
  obtain ⟨hl, _, hu⟩ := strip_attachments hk
  have mid : DiskAtEdge (afterLower m k) (bSlot m k) (aSlot m (k + 1))
      (slotPath (aSlot m (k + 1)) (bSlot m k)) := by
    rw [slotPath_lower hk.2]
    exact d.cutFirst hl
  refine ⟨⟨mid⟩, ?_⟩
  rw [through_succ hk.1, slotPath_upper]
  exact ⟨mid.cutSecond hu⟩

theorem through_diskAtEdge (hk : k ∈ Set.Icc 1 m) :
    Nonempty (DiskAtEdge (through m k) (bSlot m k) (aSlot m k)
      (slotPath (aSlot m k) (bSlot m k))) := by
  obtain ⟨hk, hkm⟩ := hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [slotPath_apex hkm]
    exact ⟨apexArc hkm⟩
  | succ k hk ih =>
    obtain ⟨d⟩ := ih (Nat.le_of_succ_le hkm)
    exact (strip_disks ⟨hk, hkm⟩ d).2

theorem afterLower_diskAtEdge (hk : k ∈ Set.Ico 1 m) :
    Nonempty (DiskAtEdge (afterLower m k) (bSlot m k) (aSlot m (k + 1))
      (slotPath (aSlot m (k + 1)) (bSlot m k))) := by
  obtain ⟨d⟩ := through_diskAtEdge (show k ∈ Set.Icc 1 m from ⟨hk.1, hk.2.le⟩)
  exact (strip_disks hk d).1

theorem faces_diskAtEdge (hm : 0 < m) :
    Nonempty (DiskAtEdge (faces m) (2 * m) 0 (slotPath 0 (2 * m))) := by
  simpa only [through_self, aSlot, bSlot, Nat.sub_self, two_mul] using
    through_diskAtEdge (show m ∈ Set.Icc 1 m from ⟨hm, le_rfl⟩)

theorem faces_disk (hm : 0 < m) :
    IsDiskWithBoundary (realization (faces m))
      (segment ℝ (basisVertex (2 * m)) (basisVertex 0) ∪ slotPath 0 (2 * m)) := by
  obtain ⟨d⟩ := faces_diskAtEdge hm
  exact d.disk

theorem mem_faces_boundary_iff (hm : 0 < m) :
    w ∈ segment ℝ (basisVertex (2 * m)) (basisVertex 0) ∪ slotPath 0 (2 * m) ↔
      ∃ a b c, (Side m a b c ∧ ¬ ∃ d, Side m b a d) ∧
        w ∈ segment ℝ (basisVertex a) (basisVertex b) := by
  simp only [Set.mem_union, mem_slotPath, boundary_iff hm]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact ⟨_, _, _, Or.inr ⟨rfl, rfl, rfl⟩, h⟩
    · exact ⟨s, _, _, Or.inl ⟨hs.2, rfl, rfl⟩, h⟩
  · rintro ⟨a, b, c, (⟨ha, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩), h⟩
    · exact Or.inr ⟨a, ⟨Nat.zero_le _, ha⟩, h⟩
    · exact Or.inl h

theorem faces_forward_arcs (hm : 0 < m) :
    ∃ rim : unitInterval ≃ₜ slotPath 0 (2 * m),
      BoundaryArcs (edgeParam (faces_stage hm).exposed.ne.symm) rim := by
  obtain ⟨d⟩ := faces_diskAtEdge hm
  exact ⟨_, d.reverse_arcs⟩

theorem faces_disk_forward (hm : 0 < m) :
    IsDiskWithBoundary (realization (faces m))
      (segment ℝ (basisVertex 0) (basisVertex (2 * m)) ∪ slotPath 0 (2 * m)) := by
  rw [segment_symm]
  exact faces_disk hm

theorem base_inter_slotPath (hm : 0 < m) :
    segment ℝ (basisVertex 0) (basisVertex (2 * m)) ∩ slotPath 0 (2 * m) =
      {basisVertex 0, basisVertex (2 * m)} := by
  obtain ⟨_, h⟩ := faces_forward_arcs hm
  rw [h.inter, edgeParam_zero, edgeParam_one]

end CapIndex
end DelaunayDirect.DelaunayCompletion
