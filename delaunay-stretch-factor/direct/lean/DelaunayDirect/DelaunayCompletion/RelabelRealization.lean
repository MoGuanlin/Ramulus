module

public import DelaunayDirect.DelaunayCompletion.IndexedRealization

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

variable {ι κ : Type*} {F : Finset (ι × ι × ι)} {t : ι × ι × ι}
  {f : ι → κ} {x y : ι} {s : Finset ι}

def relabelFace (f : ι → κ) (t : ι × ι × ι) : κ × κ × κ :=
  (f t.1, f t.2.1, f t.2.2)

def relabel [DecidableEq κ] (F : Finset (ι × ι × ι)) (f : ι → κ) : Finset (κ × κ × κ) :=
  F.image (relabelFace f)

variable [DecidableEq ι]

theorem corners_subset_vertices (ht : t ∈ F) : corners t ⊆ vertices F :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨t, ht, hi⟩

theorem face_vertices (ht : t ∈ F) :
    t.1 ∈ vertices F ∧ t.2.1 ∈ vertices F ∧ t.2.2 ∈ vertices F := by
  simpa only [corners, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    corners_subset_vertices ht

theorem realization_subset_simplex_vertices (F : Finset (ι × ι × ι)) :
    realization F ⊆ simplex (vertices F) := by
  intro w hw
  obtain ⟨t, ht, hwt⟩ := mem_realization.mp hw
  exact simplex_mono (corners_subset_vertices ht) hwt

theorem relabelFace_injOn (hf : Set.InjOn f (vertices F)) :
    Set.InjOn (relabelFace f) F := by
  intro a ha b hb h
  obtain ⟨ha₁, ha₂, ha₃⟩ := face_vertices ha
  obtain ⟨hb₁, hb₂, hb₃⟩ := face_vertices hb
  simp only [relabelFace, Prod.mk.injEq] at h
  exact Prod.ext (hf ha₁ hb₁ h.1) (Prod.ext (hf ha₂ hb₂ h.2.1) (hf ha₃ hb₃ h.2.2))

theorem traverses_relabelFace_iff (hf : Set.InjOn f (vertices F)) (ht : t ∈ F)
    (hx : x ∈ vertices F) (hy : y ∈ vertices F) :
    Traverses (relabelFace f t) (f x) (f y) ↔ Traverses t x y := by
  obtain ⟨ha, hb, hc⟩ := face_vertices ht
  simp only [Traverses, relabelFace, hf.eq_iff ha hx, hf.eq_iff hb hy,
    hf.eq_iff hb hx, hf.eq_iff hc hy, hf.eq_iff hc hx, hf.eq_iff ha hy]

section
variable [DecidableEq κ]

theorem corners_relabelFace (f : ι → κ) (t : ι × ι × ι) :
    corners (relabelFace f t) = (corners t).image f := by
  simp [corners, relabelFace]

theorem vertices_relabel (F : Finset (ι × ι × ι)) (f : ι → κ) :
    vertices (relabel F f) = (vertices F).image f := by
  simp only [vertices, relabel, Finset.image_biUnion, corners_relabelFace, Finset.biUnion_image]

theorem simplices_relabel (F : Finset (ι × ι × ι)) (f : ι → κ) :
    simplices (relabel F f) = (simplices F).image (·.image f) := by
  simp only [simplices, relabel, Finset.image_biUnion, corners_relabelFace,
    Finset.powerset_image, Finset.biUnion_image]

theorem card_relabel (hf : Set.InjOn f (vertices F)) : (relabel F f).card = F.card :=
  Finset.card_image_of_injOn (relabelFace_injOn hf)

theorem card_vertices_relabel (hf : Set.InjOn f (vertices F)) :
    (vertices (relabel F f)).card = (vertices F).card := by
  rw [vertices_relabel, Finset.card_image_of_injOn hf]

theorem Exposed.relabel (h : Exposed F x y) (hf : Set.InjOn f (vertices F)) :
    Exposed (relabel F f) (f x) (f y) := by
  obtain ⟨hx, hy⟩ := h.ends
  obtain ⟨t, ⟨ht, he⟩, hu⟩ := h.unique
  refine ⟨⟨relabelFace f t, ⟨Finset.mem_image_of_mem _ ht,
    (traverses_relabelFace_iff hf ht hx hy).mpr he⟩, ?_⟩, ?_⟩
  · rintro _ ⟨hmem, hs⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hmem
    exact congrArg (relabelFace f) (hu g ⟨hg, (traverses_relabelFace_iff hf hg hx hy).mp hs⟩)
  · intro _ hmem hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hmem
    exact h.no_reverse g hg ((traverses_relabelFace_iff hf hg hy hx).mp hs)

end

def pullWeights (F : Finset (ι × ι × ι)) (f : ι → κ) : (κ → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => if i ∈ vertices F then ContinuousLinearMap.proj (f i) else 0

theorem pullWeights_apply (F : Finset (ι × ι × ι)) (f : ι → κ) (v : κ → ℝ) (i : ι) :
    pullWeights F f v i = if i ∈ vertices F then v (f i) else 0 := by
  by_cases hi : i ∈ vertices F <;> simp [pullWeights, hi]

variable [DecidableEq κ]

def pushWeights (F : Finset (ι × ι × ι)) (f : ι → κ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ∑ i ∈ vertices F,
    (ContinuousLinearMap.proj (φ := fun _ : ι => ℝ) i).smulRight (basisVertex (f i))

theorem pushWeights_apply (F : Finset (ι × ι × ι)) (f : ι → κ) (w : ι → ℝ) :
    pushWeights F f w = ∑ i ∈ vertices F, w i • basisVertex (f i) := by
  simp [pushWeights, ContinuousLinearMap.smulRight_apply]

theorem pushWeights_basisVertex (f : ι → κ) (hx : x ∈ vertices F) :
    pushWeights F f (basisVertex x) = basisVertex (f x) := by
  rw [pushWeights_apply, Finset.sum_eq_single_of_mem x hx]
  · simp [basisVertex]
  · intro i _ hi
    simp [basisVertex, hi]

theorem pushWeights_at_label (hf : Set.InjOn f (vertices F)) (hx : x ∈ vertices F)
    (w : ι → ℝ) : pushWeights F f w (f x) = w x := by
  rw [pushWeights_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem x hx]
  · simp [basisVertex]
  · intro i hi hix
    simp [basisVertex, (hf.ne_iff hx hi).mpr hix.symm]

theorem pushWeights_image_simplex (f : ι → κ) (hs : s ⊆ vertices F) :
    pushWeights F f '' simplex s = simplex (s.image f) := by
  have hlin : IsLinearMap ℝ (pushWeights F f) := (pushWeights F f).toLinearMap.isLinear
  rw [simplex_eq_convexHull, simplex_eq_convexHull, hlin.image_convexHull,
    Finset.coe_image, Set.image_image, Set.image_image]
  exact congrArg (convexHull ℝ) (Set.image_congr fun _ hi => pushWeights_basisVertex f (hs hi))

theorem pushWeights_image_segment (f : ι → κ) (hx : x ∈ vertices F) (hy : y ∈ vertices F) :
    pushWeights F f '' segment ℝ (basisVertex x) (basisVertex y) =
      segment ℝ (basisVertex (f x)) (basisVertex (f y)) := by
  rw [← simplex_pair, ← simplex_pair,
    pushWeights_image_simplex f (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))]
  simp

theorem pushWeights_image_realization (F : Finset (ι × ι × ι)) (f : ι → κ) :
    pushWeights F f '' realization F = realization (relabel F f) := by
  unfold realization relabel
  rw [Set.image_iUnion₂]
  change _ = ⋃ t ∈ (↑(F.image (relabelFace f)) : Set (κ × κ × κ)), simplex (corners t)
  rw [Finset.coe_image, Set.biUnion_image]
  apply Set.iUnion₂_congr
  intro t ht
  rw [corners_relabelFace, pushWeights_image_simplex f (corners_subset_vertices ht)]

theorem pullWeights_leftInvOn (hf : Set.InjOn f (vertices F)) :
    Set.LeftInvOn (pullWeights F f) (pushWeights F f) (simplex (vertices F)) := by
  intro w hw
  funext i
  rw [pullWeights_apply]
  by_cases hi : i ∈ vertices F
  · rw [ite_eq_left hi, pushWeights_at_label hf hi]
  · rw [ite_eq_right hi, hw.2.1 i hi]

theorem pullWeights_image_simplex (hf : Set.InjOn f (vertices F)) (hs : s ⊆ vertices F) :
    pullWeights F f '' simplex (s.image f) = simplex s := by
  rw [← pushWeights_image_simplex f hs]
  exact (pullWeights_leftInvOn hf).image_image' (simplex_mono hs)

theorem pullWeights_image_realization (hf : Set.InjOn f (vertices F)) :
    pullWeights F f '' realization (relabel F f) = realization F := by
  rw [← pushWeights_image_realization]
  exact (pullWeights_leftInvOn hf).image_image' (realization_subset_simplex_vertices F)

def relabelSubset {S : Set (ι → ℝ)} {T : Set (κ → ℝ)} (hf : Set.InjOn f (vertices F))
    (hs : S ⊆ simplex (vertices F)) (ht : pushWeights F f '' S = T) : S ≃ₜ T :=
  let h := (pullWeights_leftInvOn hf).mono hs
  let hm := Set.image_eq_iff_surjOn_mapsTo.mp ht
  { toFun w := ⟨pushWeights F f w.val, hm.2 w.property⟩
    invFun v := ⟨pullWeights F f v.val, h.mapsTo hm.1 v.property⟩
    left_inv w := Subtype.ext (h w.property)
    right_inv v := Subtype.ext (h.rightInvOn_image (hm.1 v.property))
    continuous_toFun := ((pushWeights F f).continuous.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := ((pullWeights F f).continuous.comp continuous_subtypeVal).subtype_mk _ }

theorem relabelSubset_apply {S : Set (ι → ℝ)} {T : Set (κ → ℝ)} (hf : Set.InjOn f (vertices F))
    (hs : S ⊆ simplex (vertices F)) (ht : pushWeights F f '' S = T) (w : S) :
    (relabelSubset hf hs ht w).val = pushWeights F f w.val := rfl

def relabelHomeomorph (hf : Set.InjOn f (vertices F)) :
    realization F ≃ₜ realization (relabel F f) :=
  relabelSubset hf (realization_subset_simplex_vertices F) (pushWeights_image_realization F f)

theorem relabelHomeomorph_apply (hf : Set.InjOn f (vertices F)) (w : realization F) :
    (relabelHomeomorph hf w).val = pushWeights F f w.val := rfl

theorem relabelHomeomorph_symm_apply (hf : Set.InjOn f (vertices F))
    (v : realization (relabel F f)) :
    ((relabelHomeomorph hf).symm v).val = pullWeights F f v.val := rfl

theorem relabelHomeomorph_symm_mem_iff (hf : Set.InjOn f (vertices F))
    {S : Set (ι → ℝ)} (hs : S ⊆ realization F) (v : realization (relabel F f)) :
    ((relabelHomeomorph hf).symm v).val ∈ S ↔ v.val ∈ pushWeights F f '' S := by
  have hi := (pullWeights_leftInvOn hf).injOn.mono (realization_subset_simplex_vertices F)
  have h := hi.mem_image_iff hs ((relabelHomeomorph hf).symm v).property
  rw [← relabelHomeomorph_apply hf, Homeomorph.apply_symm_apply] at h
  exact h.symm

theorem pushWeights_edgeParam (hf : Set.InjOn f (vertices F))
    (hx : x ∈ vertices F) (hy : y ∈ vertices F) (hxy : x ≠ y) (u : unitInterval) :
    pushWeights F f (edgeParam hxy u).val = (edgeParam ((hf.ne_iff hx hy).mpr hxy) u).val := by
  simp only [edgeParam_apply, Path.segment_apply, AffineMap.lineMap_apply_module,
    map_add, map_smul, pushWeights_basisVertex f hx, pushWeights_basisVertex f hy]

theorem pullWeights_edgeParam (hf : Set.InjOn f (vertices F))
    (hx : x ∈ vertices F) (hy : y ∈ vertices F) (hxy : x ≠ y) (u : unitInterval) :
    pullWeights F f (edgeParam ((hf.ne_iff hx hy).mpr hxy) u).val = (edgeParam hxy u).val := by
  rw [← pushWeights_edgeParam hf hx hy hxy]
  apply (pullWeights_leftInvOn hf).eq
  apply simplex_mono (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
  rw [simplex_pair]
  exact (edgeParam hxy u).property

theorem Exposed.relabel_edgeParam (h : Exposed F x y) (hf : Set.InjOn f (vertices F))
    (u : unitInterval) :
    relabelHomeomorph hf (Set.inclusion h.edge_subset (edgeParam h.ne u)) =
      Set.inclusion (h.relabel hf).edge_subset (edgeParam (h.relabel hf).ne u) :=
  Subtype.ext (pushWeights_edgeParam hf h.ends.1 h.ends.2 h.ne u)

end DelaunayDirect.DelaunayCompletion.IndexedFaces
