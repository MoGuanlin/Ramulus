module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelCrossingOrder

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open scoped unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y : P.vertices → ℝ} {γ : Path x y} {f u v : P.faces} {p : P.dual.Walk u v}
  {s t r : I}

theorem mem_face_iff_of_mem_all_closedHinges (hm : ∀ d ∈ p.darts, x ∈ closedHinge d) :
    x ∈ P.simplex u.val ↔ x ∈ P.simplex v.val := by
  induction p with
  | nil => rfl
  | cons e q ih =>
    rw [SimpleGraph.Walk.darts_cons, List.forall_mem_cons, closedHinge_eq_inter] at hm
    exact (iff_of_true hm.1.1 hm.1.2).trans (ih hm.2)

theorem exists_crossing_subpath_with_endpoints (hp : p.IsPath)
    (hmem : ∀ t, γ t ∈ P.realization) (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) :
    ∃ (a b : P.faces) (q : P.dual.Walk a b), q.IsSubwalk p ∧ q.IsPath ∧
      q.darts = crossingDarts p γ ∧ x ∈ P.simplex a.val ∧ y ∈ P.simplex b.val := by
  obtain ⟨a, b, l, q, r, rfl, hq, he, hl, hr⟩ := exists_crossing_subpath hp γ
  have hit := fun d hd => firstHit_mem_closedHinge hp (d := d) hd γ.continuous hmem
    (by rwa [γ.source]) (by rwa [γ.target])
  refine ⟨a, b, q, ⟨l, r, SimpleGraph.Walk.append_assoc ..⟩, hq, he,
    (mem_face_iff_of_mem_all_closedHinges (p := l) ?_).mp hx,
    (mem_face_iff_of_mem_all_closedHinges (p := r) ?_).mpr hy⟩
  · intro d hd
    have hm := hit d (by rw [SimpleGraph.Walk.darts_append]; exact List.mem_append_left _ hd)
    rwa [hl d hd, γ.source] at hm
  · intro d hd
    have hm := hit d (by
      rw [SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_append]
      exact List.mem_append_right _ (List.mem_append_right _ hd))
    rwa [hr d hd, γ.target] at hm

namespace IsStraightLift

variable (h : IsStraightLift X γ) (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
  (hv : ∀ a ∈ Set.Ioo (0 : I) 1, γ a ∉ Set.range P.vertex) (hne : ∀ e, ¬ FollowsEdge γ e)

include h hX ho hv hne

theorem exists_openFace_between (hs : γ s ∈ P.simplex f.val) (hr : γ r ∈ P.simplex f.val)
    (ht : t ∈ Set.Ioo s r) : ∃ g : P.faces, γ t ∈ openFace g := by
  have hi : t ∈ Set.Ioo 0 1 :=
    ⟨unitInterval.nonneg'.trans_lt ht.1, ht.2.trans_le unitInterval.le_one'⟩
  have hint := (h.boundary_or_interior hX hv).resolve_left fun ⟨e, ⟨_, he⟩, _⟩ => hne e he
  refine (mem_interiorRegion_iff.mp (hint hi)).resolve_right ?_
  rintro ⟨d, hd⟩
  obtain ⟨e, ⟨_, hc⟩, _⟩ := h.existsUnique_crossesHinge hX ho hv hi hd (hne _)
  obtain ⟨hl, hu⟩ := hc.mem_cutFaces h hX ho hv ht.1 ht.2 hs hr
  exact Finset.disjoint_left.mp (disjoint_cutFaces e.adj) hl hu

theorem mapsTo_openFace_between (hs : γ s ∈ P.simplex f.val) (hr : γ r ∈ P.simplex f.val) :
    Set.MapsTo γ (Set.Ioo s r) (openFace f) := by
  intro t ht
  obtain ⟨g, hg⟩ := h.exists_openFace_between hX ho hv hne hs hr ht
  have hopen : IsOpen (γ ⁻¹' openFace g) :=
    isOpen_iff_mem_nhds.mpr fun a ha => h.tendsto_nhdsWithin a (openFace_mem_nhdsWithin ha)
  have hmaps : Set.MapsTo γ (Set.Ioo s r) (openFace g) := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hopen ⟨t, ht, hg⟩ ?_
    rintro a ⟨ha, ha'⟩
    have hcl := γ.continuous.closure_preimage_subset (openFace g) ha
    rw [closure_openFace] at hcl
    obtain ⟨k, hk⟩ := h.exists_openFace_between hX ho hv hne hs hr ha'
    rwa [(mem_face_iff_of_mem_openFace hk g).mp hcl]
  have hsr := ht.1.trans ht.2
  have hc := hmaps.closure γ.continuous
  rw [closure_Ioo hsr.ne, closure_openFace] at hc
  have hm := (develop_mem_openSegment_iff (hX g) (hc (Set.left_mem_Icc.mpr hsr.le))
    (hc (Set.right_mem_Icc.mpr hsr.le)) hg.1).mp (h.develop_mem_openSegment ht.1 ht.2)
  rwa [(mem_face_iff_of_mem_openFace hg f).mp ((P.convex_simplex _).openSegment_subset hs hr hm)]

end IsStraightLift

structure TraversesFaces (γ : Path x y) (p : P.dual.Walk u v) : Prop where
  isPath : p.IsPath
  strictMono : StrictMono (firstHitTimes p γ)
  mapsTo_openFace (i : Fin (p.darts.length + 1)) :
    Set.MapsTo γ (Set.Ioo (firstHitTimes p γ i.castSucc) (firstHitTimes p γ i.succ))
      (openFace (p.getVert i.val))

namespace TraversesFaces

variable (ht : TraversesFaces γ p)

include ht

theorem step_lt (i : Fin (p.darts.length + 1)) :
    firstHitTimes p γ i.castSucc < firstHitTimes p γ i.succ :=
  ht.strictMono (Fin.castSucc_lt_succ_iff.mpr le_rfl)

theorem mapsTo_face (i : Fin (p.darts.length + 1)) :
    Set.MapsTo γ (Set.Icc (firstHitTimes p γ i.castSucc) (firstHitTimes p γ i.succ))
      (P.simplex (p.getVert i.val).val) := by
  have hm := (ht.mapsTo_openFace i).closure γ.continuous
  rwa [closure_Ioo (ht.step_lt i).ne, closure_openFace] at hm

theorem facewise : Facewise p (γ ∘ firstHitTimes p γ) :=
  fun i => ⟨ht.mapsTo_face i (Set.left_mem_Icc.mpr (ht.step_lt i).le),
    ht.mapsTo_face i (Set.right_mem_Icc.mpr (ht.step_lt i).le)⟩

theorem endpoints : x ∈ P.simplex u.val ∧ y ∈ P.simplex v.val := by
  obtain ⟨hx, _, hy⟩ := facewise_iff.mp ht.facewise
  simpa only [Function.comp_apply, firstHitTimes_zero, firstHitTimes_last, γ.source, γ.target]
    using And.intro hx hy

end TraversesFaces

namespace IsStraightLift

variable (h : IsStraightLift X γ) (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
  (hv : ∀ a ∈ Set.Ioo (0 : I) 1, γ a ∉ Set.range P.vertex) (hne : ∀ e, ¬ FollowsEdge γ e)

include h hX ho hv hne

theorem traversesFaces_of_strictMono (hp : p.IsPath) (hx : x ∈ P.simplex u.val)
    (hy : y ∈ P.simplex v.val) (hτ : StrictMono (firstHitTimes p γ)) :
    TraversesFaces γ p := by
  have hf := facewise_firstHitTimes hp γ.continuous h.mem (by rwa [γ.source]) (by rwa [γ.target])
  exact ⟨hp, hτ, fun i => h.mapsTo_openFace_between hX ho hv hne (hf i).1 (hf i).2⟩

theorem exists_traversed_subpath (hp : p.IsPath) (hx : x ∈ P.simplex u.val)
    (hy : y ∈ P.simplex v.val) :
    ∃ (a b : P.faces) (q : P.dual.Walk a b), q.IsSubwalk p ∧
      q.darts = crossingDarts p γ ∧ TraversesFaces γ q := by
  obtain ⟨a, b, q, hs, hq, he, ha, hb⟩ := exists_crossing_subpath_with_endpoints hp h.mem hx hy
  exact ⟨a, b, q, hs, he, h.traversesFaces_of_strictMono hX ho hv hne hq ha hb
    (h.strictMono_firstHitTimes_of_darts_eq_crossingDarts hX ho hv hne hp hx hy he)⟩

theorem exists_traversed_path :
    ∃ (a b : P.faces) (q : P.dual.Walk a b), TraversesFaces γ q := by
  obtain ⟨_, _, _, hp, hx, hy⟩ := exists_dual_path_of_mem_realization
    (h.range_subset γ.source_mem_range) (h.range_subset γ.target_mem_range)
  obtain ⟨a, b, q, _, _, hq⟩ := h.exists_traversed_subpath hX ho hv hne hp hx hy
  exact ⟨a, b, q, hq⟩

end IsStraightLift

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
