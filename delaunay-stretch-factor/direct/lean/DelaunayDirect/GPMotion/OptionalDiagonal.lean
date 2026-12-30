module

public import DelaunayDirect.GPMotion.CyclicRefinement

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion
open LiftPlane

variable {L M : LiftPlane} {a b c d : Pt} {f : Pt →ₗ[ℝ] ℝ}

theorem forcedGraph_adj_iff_isSide_of_contacts {ι : Type*} [Finite ι] {p : ι → Pt} {i j : ι}
    (hp : Function.Injective p) (hL : L ∈ polygonPlanes (Set.range p))
    (hi : p i ∈ L.contacts (Set.range p)) (hj : p j ∈ L.contacts (Set.range p)) :
    (forcedGraph p).Adj i j ↔ L.IsSide (Set.range p) (p i) (p j) := by
  refine ⟨fun h => ?_, fun h => h.forcedGraph_adj hp⟩
  obtain ⟨_, ht⟩ := exactTie_of_adj hp h
  obtain ⟨hM, hpair⟩ := ht.two_contacts
  exact isSide_of_common_pair hL hM (hp.ne ht.ne)
    (by rw [hpair, Set.inter_eq_right.mpr (Set.pair_subset hi hj)])

theorem sOppSide_of_lt_of_lt (hf : ∀ p, f p = f a ↔ p ∈ line[ℝ, a, c])
    (hb : f b < f a) (hd : f a < f d) : (line[ℝ, a, c]).SOppSide b d := by
  have cut : f a ∈ f.toAffineMap '' openSegment ℝ b d := by
    rw [image_openSegment]
    exact Ioo_subset_openSegment ⟨hb, hd⟩
  obtain ⟨z, hz, he⟩ := cut
  have hw := mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hz)
  exact ⟨hw.wOppSide₁₃ ((hf z).mp he), mt (hf b).mpr hb.ne, mt (hf d).mpr hd.ne'⟩

namespace LiftPlane

variable {S : Set Pt}

theorem isSide_of_le (hL : L ∈ polygonPlanes S) (ha : a ∈ L.contacts S)
    (hc : c ∈ L.contacts S) (hac : a ≠ c) (hf : ∀ p, f p = f a ↔ p ∈ line[ℝ, a, c])
    (hle : ∀ p ∈ L.contacts S, f p ≤ f a) : L.IsSide S a c := by
  have bound {p : Pt} (hp : p ∈ L.contactHull S) : f p ≤ f a :=
    convexHull_min (fun x hx => hle x hx) (convex_halfSpace_le f.isLinear (f a)) hp
  refine ⟨hL, hac, ha, hc, fun _ => ⟨f.toContinuousLinearMap, ?_⟩⟩
  rw [← convexHull_inter_line hL.1 (Set.Subset.refl _) ha hc hac]
  refine Set.ext fun z => and_congr_right fun hz => ?_
  change z ∈ line[ℝ, a, c] ↔ ∀ y ∈ L.contactHull S, f y ≤ f z
  rw [← hf z]
  exact ⟨fun he _ hy => (bound hy).trans_eq he.symm,
    fun hm => (bound hz).antisymm (hm a (subset_convexHull ℝ _ ha))⟩

theorem crossing_of_sOppSide (hL : L.Below S) (ha : a ∈ L.contacts S)
    (hc : c ∈ L.contacts S) (hac : a ≠ c) (hb : b ∈ L.contacts S) (hd : d ∈ L.contacts S)
    (hop : (line[ℝ, a, c]).SOppSide b d) :
    (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty := by
  obtain ⟨z, hz, hw⟩ := hop.exists_sbtw
  have hbd := mem_openSegment_of_ne_left_right hw.ne_left.symm hw.ne_right.symm hw.wbtw.mem_segment
  have hzS : z ∉ S := fun hs => site_notMem_openSegment hL hb hd hw.left_ne_right hs hbd
  have hzQ := (convex_convexHull ℝ _).mem_of_wbtw hw.wbtw
    (subset_convexHull ℝ _ hb) (subset_convexHull ℝ _ hd)
  have hseg := (convexHull_inter_line hL (Set.Subset.refl _) ha hc hac).subset ⟨hzQ, hz⟩
  exact ⟨z, mem_openSegment_of_ne_left_right (fun e => hzS (e ▸ ha.1))
    (fun e => hzS (e ▸ hc.1)) hseg, hbd⟩

structure IsDiagonal (L : LiftPlane) (S : Set Pt) (a c : Pt) : Prop where
  polygon : L ∈ polygonPlanes S
  ne : a ≠ c
  left : a ∈ L.contacts S
  right : c ∈ L.contacts S
  separates : ∃ b ∈ L.contacts S, ∃ d ∈ L.contacts S, (line[ℝ, a, c]).SOppSide b d

theorem IsDiagonal.exists_crossing (h : L.IsDiagonal S a c) :
    ∃ b ∈ L.contacts S, ∃ d ∈ L.contacts S, (line[ℝ, a, c]).SOppSide b d ∧
      (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty := by
  obtain ⟨b, hb, d, hd, hop⟩ := h.separates
  exact ⟨b, hb, d, hd, hop, crossing_of_sOppSide h.polygon.1 h.left h.right h.ne hb hd hop⟩

theorem IsDiagonal.not_isSide (h : L.IsDiagonal S a c) : ¬L.IsSide S a c := by
  intro hs
  obtain ⟨b, hb, d, hd, hop, z, hz, hz'⟩ := h.exists_crossing
  have hm := hs.exposed.isExtreme.left_mem_of_mem_openSegment (subset_convexHull ℝ _ hb)
    (subset_convexHull ℝ _ hd) (openSegment_subset_segment _ _ _ hz) hz'
  exact hop.left_notMem (mem_segment_iff_wbtw.mp hm).mem_affineSpan

theorem isSide_iff_halfPlane (hL : L ∈ polygonPlanes S) (ha : a ∈ L.contacts S)
    (hc : c ∈ L.contacts S) (hac : a ≠ c) (hf : ∀ p, f p = f a ↔ p ∈ line[ℝ, a, c]) :
    L.IsSide S a c ↔ (∀ p ∈ L.contacts S, f p ≤ f a) ∨ (∀ p ∈ L.contacts S, f a ≤ f p) := by
  constructor
  · intro hs
    by_contra h
    simp only [not_or, not_forall, not_le] at h
    obtain ⟨⟨d, hd, hd'⟩, b, hb, hb'⟩ := h
    have diag : L.IsDiagonal S a c :=
      ⟨hL, hac, ha, hc, b, hb, d, hd, sOppSide_of_lt_of_lt hf hb' hd'⟩
    exact diag.not_isSide hs
  · rintro (hle | hge)
    · exact isSide_of_le hL ha hc hac hf hle
    · exact isSide_of_le (f := -f) hL ha hc hac (fun p => by simpa using hf p)
        (fun p hp => neg_le_neg (hge p hp))

theorem not_isSide_iff_strict_cut (hL : L ∈ polygonPlanes S) (ha : a ∈ L.contacts S)
    (hc : c ∈ L.contacts S) (hac : a ≠ c) (hf : ∀ p, f p = f a ↔ p ∈ line[ℝ, a, c]) :
    ¬L.IsSide S a c ↔ (∃ b ∈ L.contacts S, f b < f a) ∧ (∃ d ∈ L.contacts S, f a < f d) := by
  rw [isSide_iff_halfPlane hL ha hc hac hf, not_or, and_comm]
  simp only [not_forall, not_le, exists_prop]

theorem isDiagonal_iff_not_isSide (hL : L ∈ polygonPlanes S) (ha : a ∈ L.contacts S)
    (hc : c ∈ L.contacts S) (hac : a ≠ c) : L.IsDiagonal S a c ↔ ¬L.IsSide S a c := by
  refine ⟨IsDiagonal.not_isSide, fun hs => ?_⟩
  obtain ⟨f, _, hf⟩ := exists_linearMap_of_line hac
  obtain ⟨⟨b, hb, hb'⟩, d, hd, hd'⟩ := (not_isSide_iff_strict_cut hL ha hc hac hf).mp hs
  exact ⟨hL, hac, ha, hc, b, hb, d, hd, sOppSide_of_lt_of_lt hf hb' hd'⟩

theorem IsDiagonal.openSegment_subset_interior (h : L.IsDiagonal S a c) :
    openSegment ℝ a c ⊆ interior (L.contactHull S) := by
  obtain ⟨f, _, hf⟩ := exists_linearMap_of_line h.ne
  obtain ⟨⟨b, hb, hb'⟩, d, hd, hd'⟩ :=
    (not_isSide_iff_strict_cut h.polygon h.left h.right h.ne hf).mp h.not_isSide
  have cv : Convex ℝ (L.contactHull S) := convex_convexHull ℝ _
  have cl : L.contacts S ⊆ closure (interior (L.contactHull S)) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (interior_contactHull_nonempty h.polygon)]
    exact (subset_convexHull ℝ _).trans subset_closure
  have cf : Continuous f := f.toContinuousLinearMap.continuous
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.mp (cl hb) _
    (isOpen_lt cf (continuous_const (y := f a))) hb'
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff.mp (cl hd) _
    (isOpen_lt (continuous_const (y := f a)) cf) hd'
  obtain ⟨z, hz, hw⟩ := (sOppSide_of_lt_of_lt hf (b := p) (d := q) hp hq).exists_sbtw
  have hi := cv.interior.mem_of_wbtw hw.wbtw hp' hq'
  have hl := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  exact (openSegment_subset_union a c hl).trans (Set.insert_subset_iff.mpr ⟨hi, Set.union_subset
    (cv.openSegment_self_interior_subset_interior (subset_convexHull ℝ _ h.left) hi)
    (cv.openSegment_interior_self_subset_interior hi (subset_convexHull ℝ _ h.right))⟩)

theorem IsDiagonal.eq_of_mem_contactHull (h : L.IsDiagonal S a c) (hM : M.Below S)
    {z : Pt} (hz : z ∈ openSegment ℝ a c) (hm : z ∈ M.contactHull S) : M = L :=
  (eq_of_mem_interior_contactHull h.polygon hM (h.openSegment_subset_interior hz) hm).symm

theorem IsDiagonal.eq_of_contacts (h : L.IsDiagonal S a c) (hM : M.Below S)
    (ha : a ∈ M.contacts S) (hc : c ∈ M.contacts S) : M = L :=
  h.eq_of_mem_contactHull hM (midpoint_mem_openSegment a c)
    ((convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hc))

end LiftPlane

variable {S : Finset Pt} {u v : S} {T U : Triangle}

def optionalGraph (D : DelaunayTriangulation S) : SimpleGraph S :=
  D.graph \ forcedGraph (Subtype.val : S → Pt)

theorem optionalGraph_adj_iff {D : DelaunayTriangulation S} :
    (optionalGraph D).Adj u v ↔ D.graph.Adj u v ∧ ¬(forcedGraph (Subtype.val : S → Pt)).Adj u v :=
  SimpleGraph.sdiff_adj _ _ _ _

theorem optionalGraph_adj_iff_isDiagonal_of_contacts (D : DelaunayTriangulation S)
    (h : D.graph.Adj u v) (hL : L ∈ polygonPlanes S)
    (hu : u.val ∈ L.contacts S) (hv : v.val ∈ L.contacts S) :
    (optionalGraph D).Adj u v ↔ L.IsDiagonal S u v := by
  have hr : Set.range (Subtype.val : S → Pt) = (S : Set Pt) := Subtype.range_val
  have hs := forcedGraph_adj_iff_isSide_of_contacts (p := (Subtype.val : S → Pt))
    (i := u) (j := v) (L := L) Subtype.val_injective
  rw [hr] at hs
  rw [optionalGraph_adj_iff, and_iff_right h, hs hL hu hv,
    isDiagonal_iff_not_isSide hL hu hv (Subtype.val_injective.ne h.ne)]

theorem isDiagonal_of_incident_triangle (D : DelaunayTriangulation S)
    (h : (optionalGraph D).Adj u v) (hT : T ∈ D.triangles)
    (hu : u.val ∈ T.vertices) (hv : v.val ∈ T.vertices) :
    (trianglePlane T).IsDiagonal S u v := by
  have ht : (T.vertices : Set Pt) ⊆ S := D.vertices_subset T hT
  have hL := (trianglePlane_mem_polygonPlanes_iff ht).mpr (D.empty_disk T hT)
  have hsub := vertices_subset_trianglePlane_contacts ht
  exact (optionalGraph_adj_iff_isDiagonal_of_contacts D (optionalGraph_adj_iff.mp h).1
    hL (hsub hu) (hsub hv)).mp h

theorem existsUnique_isDiagonal_of_optionalGraph_adj (D : DelaunayTriangulation S)
    (h : (optionalGraph D).Adj u v) : ∃! L : LiftPlane, L.IsDiagonal S u v := by
  obtain ⟨_, T, hT, hu, hv⟩ := (optionalGraph_adj_iff.mp h).1
  have hd := isDiagonal_of_incident_triangle D h hT hu hv
  exact ⟨_, hd, fun _ he => hd.eq_of_contacts he.polygon.1 he.left he.right⟩

theorem openSegment_subset_interior_of_optionalGraph_adj (D : DelaunayTriangulation S)
    (h : (optionalGraph D).Adj u v) :
    openSegment ℝ (u : Pt) (v : Pt) ⊆ interior (convexHull ℝ (S : Set Pt)) := by
  obtain ⟨L, hd, _⟩ := existsUnique_isDiagonal_of_optionalGraph_adj D h
  exact hd.openSegment_subset_interior.trans (interior_mono (convexHull_mono (L.contacts_subset S)))

theorem LiftPlane.IsDiagonal.trianglePlane_eq (h : L.IsDiagonal S a c)
    (D : DelaunayTriangulation S) (hT : T ∈ D.triangles)
    (ha : a ∈ T.vertices) (hc : c ∈ T.vertices) : trianglePlane T = L := by
  obtain ⟨ht, hsub⟩ := triangle_support D hT
  exact h.eq_of_contacts ht (hsub ha) (hsub hc)

theorem trianglePlane_eq_of_optionalGraph_adj (D : DelaunayTriangulation S)
    (h : (optionalGraph D).Adj u v) (hT : T ∈ D.triangles)
    (hu : u.val ∈ T.vertices) (hv : v.val ∈ T.vertices)
    (hU : U ∈ D.triangles) (hu' : u.val ∈ U.vertices) (hv' : v.val ∈ U.vertices) :
    trianglePlane T = trianglePlane U :=
  (isDiagonal_of_incident_triangle D h hU hu' hv').trianglePlane_eq D hT hu hv

end DelaunayDirect.GPMotion
