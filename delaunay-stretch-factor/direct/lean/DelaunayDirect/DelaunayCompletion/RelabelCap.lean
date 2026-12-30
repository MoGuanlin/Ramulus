module

public import DelaunayDirect.DelaunayCompletion.CapDisk
public import DelaunayDirect.DelaunayCompletion.RelabelRealization

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

namespace IndexedFaces

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {F : Finset (ι × ι × ι)} {B : Set (ι → ℝ)} {x y : ι} {f : ι → κ}

theorem relabel_disk (hd : IsDiskWithBoundary (realization F) B)
    (hf : Set.InjOn f (vertices F)) :
    IsDiskWithBoundary (realization (relabel F f)) (pushWeights F f '' B) := by
  refine hd.pullback (relabelHomeomorph hf).symm ?_
    (relabelHomeomorph_symm_mem_iff hf hd.boundary_subset)
  rw [← pushWeights_image_realization]
  exact Set.image_mono hd.boundary_subset

namespace DiskAtEdge

variable (d : DiskAtEdge F x y B) (hf : Set.InjOn f (vertices F))

include d in
theorem rim_subset : B ⊆ realization F :=
  Set.subset_union_right.trans d.disk.boundary_subset

def relabelRim : unitInterval ≃ₜ ↥(pushWeights F f '' B) :=
  d.rim.trans (relabelSubset hf (d.rim_subset.trans (realization_subset_simplex_vertices F)) rfl)

theorem relabelRim_apply (u : unitInterval) :
    (d.relabelRim hf u).val = pushWeights F f (d.rim u).val := rfl

theorem relabel_arcs : BoundaryArcs (edgeParam (d.exposed.relabel hf).ne) (d.relabelRim hf) := by
  let cut := edgeParam (d.exposed.relabel hf).ne
  refine ⟨(isCompact_iff_compactSpace.mpr cut.compactSpace).isClosed,
    (isCompact_iff_compactSpace.mpr (d.relabelRim hf).compactSpace).isClosed, fun s t => ?_⟩
  have hi := (pullWeights_leftInvOn hf).injOn.mono (realization_subset_simplex_vertices F)
  rw [← pushWeights_edgeParam hf d.exposed.ends.1 d.exposed.ends.2 d.exposed.ne,
    relabelRim_apply, hi.eq_iff (d.exposed.edge_subset (edgeParam d.exposed.ne s).property)
      (d.rim_subset (d.rim t).property)]
  exact d.arcs.eq_iff s t

def relabel : DiskAtEdge (IndexedFaces.relabel F f) (f x) (f y) (pushWeights F f '' B) where
  exposed := d.exposed.relabel hf
  rim := d.relabelRim hf
  arcs := d.relabel_arcs hf
  disk := by
    have h := relabel_disk d.disk hf
    rw [Set.image_union, pushWeights_image_segment f d.exposed.ends.1 d.exposed.ends.2] at h
    exact h

theorem relabel_rim (u : unitInterval) :
    ((d.relabel hf).rim u).val = pushWeights F f (d.rim u).val := rfl

end DiskAtEdge
end IndexedFaces

namespace CapIndex
open IndexedFaces

variable {κ : Type*} [DecidableEq κ] {f : ℕ → κ} {l j r m : ℕ} {w : κ → ℝ}

def labeledPath (f : ℕ → κ) (l r : ℕ) : Set (κ → ℝ) :=
  ⋃ s ∈ Set.Ico l r, segment ℝ (basisVertex (f s)) (basisVertex (f (s + 1)))

theorem mem_labeledPath :
    w ∈ labeledPath f l r ↔
      ∃ s ∈ Set.Ico l r, w ∈ segment ℝ (basisVertex (f s)) (basisVertex (f (s + 1))) := by
  simp only [labeledPath, Set.mem_iUnion, exists_prop]

theorem labeledPath_single (f : ℕ → κ) (l : ℕ) :
    labeledPath f l (l + 1) = segment ℝ (basisVertex (f l)) (basisVertex (f (l + 1))) := by
  rw [labeledPath, ← Finset.coe_Ico, Nat.Ico_succ_singleton, Finset.coe_singleton,
    Set.biUnion_singleton]

theorem labeledPath_split (f : ℕ → κ) (hl : l ≤ j) (hr : j ≤ r) :
    labeledPath f l r = labeledPath f l j ∪ labeledPath f j r := by
  unfold labeledPath
  rw [← Set.Ico_union_Ico_eq_Ico hl hr, Set.biUnion_union]

theorem pushWeights_image_slotPath (hm : 0 < m) (f : ℕ → κ) (hr : r ≤ 2 * m) :
    pushWeights (faces m) f '' slotPath l r = labeledPath f l r := by
  rw [slotPath, Set.image_iUnion₂, labeledPath]
  apply Set.iUnion₂_congr
  intro s hs
  have h : s + 1 ≤ 2 * m := hs.2.trans_le hr
  apply pushWeights_image_segment <;> rw [(faces_stage hm).slots, Finset.mem_Icc] <;> omega

theorem basisVertex_mem_labeledPath {x : κ} (hlr : l < r) :
    basisVertex x ∈ labeledPath f l r ↔ x ∈ f '' Set.Icc l r := by
  simp only [mem_labeledPath, Set.mem_Ico, basisVertex_mem_segment, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨s, hs, h | h⟩
    · exact ⟨s, by omega, h.symm⟩
    · exact ⟨s + 1, by omega, h.symm⟩
  · rintro ⟨s, hs, rfl⟩
    by_cases h : s = r
    · exact ⟨r - 1, by omega, Or.inr (congrArg f (by omega))⟩
    · exact ⟨s, by omega, Or.inl rfl⟩

theorem labeledPath_subset_simplex (f : ℕ → κ) (l r : ℕ) :
    labeledPath f l r ⊆ simplex ((Finset.Icc l r).image f) := by
  intro w hw
  obtain ⟨s, ⟨hl, hr⟩, hs⟩ := mem_labeledPath.mp hw
  rw [← simplex_pair] at hs
  exact simplex_mono (Finset.insert_subset
    (Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hl, hr.le⟩))
    (Finset.singleton_subset_iff.mpr
      (Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨by omega, hr⟩)))) hs

theorem labeledPath_inter (hl : l < j) (hr : j < r) (hf : Set.InjOn f (Set.Icc l r)) :
    labeledPath f l j ∩ labeledPath f j r = {basisVertex (f j)} := by
  have hi : (Finset.Icc l j).image f ∩ (Finset.Icc j r).image f = {f j} := by
    apply Finset.coe_injective
    rw [Finset.coe_inter, Finset.coe_image, Finset.coe_image, Finset.coe_Icc, Finset.coe_Icc,
      ← hf.image_inter (Set.Icc_subset_Icc le_rfl hr.le) (Set.Icc_subset_Icc hl.le le_rfl),
      Set.Icc_inter_Icc_eq_singleton hl.le hr.le, Set.image_singleton, Finset.coe_singleton]
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ?_)
  · have h := Set.inter_subset_inter (labeledPath_subset_simplex f l j)
      (labeledPath_subset_simplex f j r)
    rwa [simplex_inter, hi, simplex_singleton] at h
  · exact ⟨(basisVertex_mem_labeledPath hl).mpr (Set.mem_image_of_mem f ⟨hl.le, le_rfl⟩),
      (basisVertex_mem_labeledPath hr).mpr (Set.mem_image_of_mem f ⟨le_rfl, hr.le⟩)⟩

theorem labeledPath_param (hlr : l < r) (hf : Set.InjOn f (Set.Icc l r)) :
    ∃ p : unitInterval ≃ₜ labeledPath f l r,
      (p 0).val = basisVertex (f l) ∧ (p 1).val = basisVertex (f r) := by
  induction r, hlr using Nat.le_induction with
  | base =>
    have h : f l ≠ f (l + 1) :=
      (hf.ne_iff ⟨le_rfl, Nat.le_succ l⟩ ⟨Nat.le_succ l, le_rfl⟩).mpr (Nat.lt_succ_self l).ne
    rw [labeledPath_single]
    exact ⟨edgeParam h, edgeParam_zero h, edgeParam_one h⟩
  | succ r hr ih =>
    have hl : l < r := hr
    obtain ⟨p, hp₀, hp₁⟩ := ih (hf.mono (Set.Icc_subset_Icc le_rfl (Nat.le_succ r)))
    have h : f r ≠ f (r + 1) :=
      (hf.ne_iff ⟨hl.le, Nat.le_succ r⟩ ⟨by omega, le_rfl⟩).mpr (Nat.lt_succ_self r).ne
    have hi := labeledPath_inter hl (Nat.lt_succ_self r) hf
    rw [labeledPath_single] at hi
    rw [labeledPath_split f hl.le (Nat.le_succ r), labeledPath_single]
    exact ⟨ArcJoin.param p (edgeParam h) (by simp [hp₁]) (by rw [hi, hp₁]),
      by simp [hp₀], by simp⟩

omit [DecidableEq κ] in
theorem injOn_faces (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m))) :
    Set.InjOn f (vertices (faces m)) := by
  rwa [(faces_stage hm).slots, Finset.coe_Icc]

theorem relabel_faces_exposed (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m))) :
    Exposed (relabel (faces m) f) (f (2 * m)) (f 0) :=
  (faces_stage hm).exposed.relabel (injOn_faces hm hf)

theorem pushWeights_image_legs (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m))) :
    pushWeights (faces m) f '' slotPath 0 (2 * m) =
        labeledPath f 0 m ∪ labeledPath f m (2 * m) ∧
      labeledPath f 0 m ∩ labeledPath f m (2 * m) = {basisVertex (f m)} := by
  have h : m < 2 * m := by omega
  exact ⟨(pushWeights_image_slotPath hm f le_rfl).trans (labeledPath_split f hm.le h.le),
    labeledPath_inter hm h hf⟩

theorem relabel_faces_diskAtEdge (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m))) :
    Nonempty (DiskAtEdge (relabel (faces m) f) (f (2 * m)) (f 0) (labeledPath f 0 (2 * m))) := by
  obtain ⟨d⟩ := faces_diskAtEdge hm
  rw [← pushWeights_image_slotPath hm f le_rfl]
  exact ⟨d.relabel (injOn_faces hm hf)⟩

theorem relabel_faces_forward_arcs (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m)))
    (d : DiskAtEdge (faces m) (2 * m) 0 (slotPath 0 (2 * m))) :
    ∃ rim : unitInterval ≃ₜ labeledPath f 0 (2 * m),
      BoundaryArcs (edgeParam (relabel_faces_exposed hm hf).ne.symm) rim ∧
      ∀ u, (rim u).val = pushWeights (faces m) f (d.rim (unitInterval.symm u)).val := by
  rw [← pushWeights_image_slotPath hm f le_rfl]
  exact ⟨_, (d.relabel (injOn_faces hm hf)).reverse_arcs, fun _ => rfl⟩

theorem relabel_faces_disk_forward (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m))) :
    IsDiskWithBoundary (realization (relabel (faces m) f))
      (segment ℝ (basisVertex (f 0)) (basisVertex (f (2 * m))) ∪ labeledPath f 0 (2 * m)) := by
  obtain ⟨d⟩ := relabel_faces_diskAtEdge hm hf
  rw [segment_symm]
  exact d.disk

theorem base_inter_labeledPath (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m))) :
    segment ℝ (basisVertex (f 0)) (basisVertex (f (2 * m))) ∩ labeledPath f 0 (2 * m) =
      {basisVertex (f 0), basisVertex (f (2 * m))} := by
  obtain ⟨d⟩ := faces_diskAtEdge hm
  obtain ⟨_, h, _⟩ := relabel_faces_forward_arcs hm hf d
  rw [h.inter, edgeParam_zero, edgeParam_one]

theorem base_inter_legs (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m))) :
    segment ℝ (basisVertex (f 0)) (basisVertex (f (2 * m))) ∩ labeledPath f 0 m =
      {basisVertex (f 0)} ∧
    segment ℝ (basisVertex (f 0)) (basisVertex (f (2 * m))) ∩ labeledPath f m (2 * m) =
      {basisVertex (f (2 * m))} := by
  have h : m < 2 * m := by omega
  have hi := base_inter_labeledPath hm hf
  rw [labeledPath_split f hm.le h.le] at hi
  constructor
  · refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨left_mem_segment ℝ _ _,
      (basisVertex_mem_labeledPath hm).mpr (Set.mem_image_of_mem f ⟨le_rfl, hm.le⟩)⟩, ?_⟩
    rintro w ⟨hb, ha⟩
    rcases hi.subset ⟨hb, Or.inl ha⟩ with rfl | rfl
    · rfl
    · rw [basisVertex_mem_labeledPath hm, hf.mem_image_iff (Set.Icc_subset_Icc le_rfl h.le)
        ⟨Nat.zero_le _, le_rfl⟩] at ha
      exact (h.not_ge ha.2).elim
  · refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨right_mem_segment ℝ _ _,
      (basisVertex_mem_labeledPath h).mpr (Set.mem_image_of_mem f ⟨h.le, le_rfl⟩)⟩, ?_⟩
    rintro w ⟨hb, hc⟩
    rcases hi.subset ⟨hb, Or.inr hc⟩ with rfl | rfl
    · rw [basisVertex_mem_labeledPath h, hf.mem_image_iff (Set.Icc_subset_Icc hm.le le_rfl)
        ⟨le_rfl, Nat.zero_le _⟩] at hc
      exact (hm.not_ge hc.1).elim
    · rfl

theorem relabel_faces_leg_arcs (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m))) :
    ∃ rim : unitInterval ≃ₜ labeledPath f 0 (2 * m),
      BoundaryArcs (edgeParam (relabel_faces_exposed hm hf).ne.symm) rim ∧
      (rim unitInterval.half).val = basisVertex (f m) := by
  have h : m < 2 * m := by omega
  obtain ⟨p, hp₀, hp₁⟩ := labeledPath_param hm (hf.mono (Set.Icc_subset_Icc le_rfl h.le))
  obtain ⟨q, hq₀, hq₁⟩ := labeledPath_param h (hf.mono (Set.Icc_subset_Icc hm.le le_rfl))
  have hi := base_inter_labeledPath hm hf
  rw [labeledPath_split f hm.le h.le] at hi ⊢
  refine ⟨ArcJoin.param p q (hp₁.trans hq₀.symm) (by rw [hp₁, (pushWeights_image_legs hm hf).2]),
    BoundaryArcs.of_inter ?_ ?_ ?_, ?_⟩
  · simp [hp₀]
  · simp [hq₁]
  · rw [hi, edgeParam_zero, edgeParam_one]
  · simp [hp₁]

theorem labeledPath_one (f : ℕ → κ) : labeledPath f 0 2 = twoSides (f 0) (f 1) (f 2) := by
  rw [labeledPath_split f (show 0 ≤ 1 by decide) (show 1 ≤ 2 by decide),
    labeledPath_single f 0, labeledPath_single f 1, twoSides]

theorem relabel_single_diskAtEdge (hf : Set.InjOn f (Set.Icc 0 2)) :
    Nonempty (DiskAtEdge {(f 1, f 2, f 0)} (f 2) (f 0) (twoSides (f 0) (f 1) (f 2))) := by
  have h := relabel_faces_diskAtEdge Nat.one_pos hf
  rw [single.1, relabel, Finset.image_singleton, Nat.mul_one, labeledPath_one] at h
  exact h

end CapIndex
end DelaunayDirect.DelaunayCompletion
