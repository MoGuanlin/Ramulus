module

public import DelaunayDirect.DelaunayCompletion.CapShelling
public import DelaunayDirect.DelaunayCompletion.IndexedSimplex

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

namespace IndexedFaces

variable {ι : Type*} [DecidableEq ι] {F G : Finset (ι × ι × ι)}
  {s : Finset ι} {w : ι → ℝ} {x y z : ι}

def realization (F : Finset (ι × ι × ι)) : Set (ι → ℝ) :=
  ⋃ f ∈ F, simplex (corners f)

theorem mem_realization : w ∈ realization F ↔ ∃ f ∈ F, w ∈ simplex (corners f) := by
  simp only [realization, Set.mem_iUnion, exists_prop]

theorem isCompact_realization (F : Finset (ι × ι × ι)) : IsCompact (realization F) :=
  F.isCompact_biUnion fun f _ => isCompact_simplex (corners f)

theorem isClosed_realization (F : Finset (ι × ι × ι)) : IsClosed (realization F) :=
  (isCompact_realization F).isClosed

@[simp] theorem realization_empty :
    realization (∅ : Finset (ι × ι × ι)) = ∅ := by
  simp [realization]

@[simp] theorem realization_singleton (f : ι × ι × ι) :
    realization {f} = simplex (corners f) := by
  ext w
  simp [mem_realization]

@[simp] theorem basisVertex_mem_realization : basisVertex x ∈ realization F ↔ x ∈ vertices F := by
  simp only [mem_realization, basisVertex_mem_simplex, vertices, Finset.mem_biUnion]

theorem realization_mono (h : F ⊆ G) : realization F ⊆ realization G := by
  intro w hw
  obtain ⟨f, hf, hwf⟩ := mem_realization.mp hw
  exact mem_realization.mpr ⟨f, h hf, hwf⟩

theorem realization_union (F G : Finset (ι × ι × ι)) :
    realization (F ∪ G) = realization F ∪ realization G := by
  ext w
  simp only [mem_realization, Finset.mem_union, Set.mem_union, or_and_right, exists_or]

theorem realization_insert (f : ι × ι × ι) (F : Finset (ι × ι × ι)) :
    realization (insert f F) = realization F ∪ realization {f} := by
  rw [← Finset.union_singleton, realization_union]

theorem mem_simplices : s ∈ simplices F ↔ ∃ f ∈ F, s ⊆ corners f := by
  simp only [simplices, Finset.mem_biUnion, Finset.mem_powerset]

theorem simplex_subset_realization (hs : s ∈ simplices F) : simplex s ⊆ realization F := by
  obtain ⟨f, hf, hsub⟩ := mem_simplices.mp hs
  exact fun _ hw => mem_realization.mpr ⟨f, hf, simplex_mono hsub hw⟩

theorem Exposed.edge_subset (h : Exposed F x y) :
    segment ℝ (basisVertex x) (basisVertex y) ⊆ realization F := by
  obtain ⟨f, hf, ht⟩ := h.unique.exists
  rw [← simplex_pair]
  exact simplex_subset_realization (mem_simplices.mpr ⟨f, hf,
    Finset.insert_subset ht.ends.1 (Finset.singleton_subset_iff.mpr ht.ends.2)⟩)

theorem realization_inter (F G : Finset (ι × ι × ι)) :
    realization F ∩ realization G = ⋃ s ∈ simplices F ∩ simplices G, simplex s := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_inter]
  constructor
  · rintro ⟨hwF, hwG⟩
    obtain ⟨f, hf, hwf⟩ := mem_realization.mp hwF
    obtain ⟨g, hg, hwg⟩ := mem_realization.mp hwG
    refine ⟨corners f ∩ corners g, ⟨mem_simplices.mpr ⟨f, hf, Finset.inter_subset_left⟩,
      mem_simplices.mpr ⟨g, hg, Finset.inter_subset_right⟩⟩, ?_⟩
    rw [← simplex_inter]
    exact ⟨hwf, hwg⟩
  · rintro ⟨s, ⟨hsF, hsG⟩, hw⟩
    exact ⟨simplex_subset_realization hsF hw, simplex_subset_realization hsG hw⟩

theorem realization_inter_of_powerset (h : simplices F ∩ simplices G = s.powerset) :
    realization F ∩ realization G = simplex s := by
  rw [realization_inter, h]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun t ht =>
    simplex_mono (Finset.mem_powerset.mp ht)) ?_
  intro w hw
  exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powerset.mpr (Finset.Subset.refl s), hw⟩

theorem Attachment.realization_inter (h : Attachment F x y z) :
    realization F ∩ realization {(y, x, z)} = segment ℝ (basisVertex x) (basisVertex y) :=
  (realization_inter_of_powerset h.intersection).trans (simplex_pair x y)

end IndexedFaces

namespace CapIndex
open IndexedFaces

variable {m k i : ℕ}

theorem apex_realization (m : ℕ) :
    realization (through m 1) = simplex {m, bSlot m 1, aSlot m 1} := by
  rw [through_one, realization_singleton]
  rfl

theorem strip_realizations (hk : k ∈ Set.Ico 1 m) :
    realization (afterLower m k) = realization (through m k) ∪ realization {lower m k} ∧
    realization (through m (k + 1)) = realization (afterLower m k) ∪ realization {upper m k} := by
  rw [through_succ hk.1]
  exact ⟨realization_insert _ _, realization_insert _ _⟩

theorem strip_realized_intersections (hk : k ∈ Set.Ico 1 m) :
    realization (through m k) ∩ realization {lower m k} =
      segment ℝ (basisVertex (bSlot m k)) (basisVertex (aSlot m k)) ∧
    realization (afterLower m k) ∩ realization {upper m k} =
      segment ℝ (basisVertex (bSlot m k)) (basisVertex (aSlot m (k + 1))) := by
  obtain ⟨hl, _, hu⟩ := strip_attachments hk
  exact ⟨hl.realization_inter, hu.realization_inter⟩

theorem basisVertex_mem_faces (hm : 0 < m) :
    basisVertex i ∈ realization (faces m) ↔ i ≤ 2 * m := by
  rw [basisVertex_mem_realization, (faces_stage hm).slots, Finset.mem_Icc]
  exact and_iff_right (Nat.zero_le i)

theorem closing_subset_realization (hm : 0 < m) :
    segment ℝ (basisVertex (2 * m)) (basisVertex 0) ⊆ realization (faces m) :=
  (faces_stage hm).exposed.edge_subset

end CapIndex
end DelaunayDirect.DelaunayCompletion
