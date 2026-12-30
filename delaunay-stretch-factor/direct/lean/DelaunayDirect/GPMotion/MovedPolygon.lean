import DelaunayDirect.GPMotion.PolygonOrientation
import DelaunayDirect.GPMotion.BoundaryEdges
import Mathlib.Analysis.Convex.Strict.Extreme

noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

variable {V A : Set Pt} {a b c d z : Pt}

structure IsDirectedSide (V : Set Pt) (a b : Pt) : Prop where
  left : a ∈ V
  right : b ∈ V
  ne : a ≠ b
  strictlyLeft : StrictlyLeft V a b

namespace IsDirectedSide

theorem isExposed (h : IsDirectedSide V a b) :
    IsExposed ℝ (convexHull ℝ V) (segment ℝ a b) :=
  h.strictlyLeft.isExposed h.left h.right h.ne

theorem unique_next (hab : IsDirectedSide V a b) (hac : IsDirectedSide V a c) : b = c := by
  by_contra hbc
  have hp := hab.strictlyLeft c hac.right hac.ne.symm (Ne.symm hbc)
  have hn := hac.strictlyLeft b hab.right hab.ne.symm hbc
  have he : orientDet a c b = -orientDet a b c := by
    unfold orientDet planeCross
    ring
  rw [he, neg_pos] at hn
  exact hp.not_ge hn.le

theorem unique_prev (hab : IsDirectedSide V a b) (hcb : IsDirectedSide V c b) : a = c := by
  by_contra hac
  have hp := hab.strictlyLeft c hcb.left (Ne.symm hac) hcb.ne
  have hn := hcb.strictlyLeft a hab.left hac hab.ne
  have he : orientDet c b a = -orientDet a b c := by
    simp [orientDet, planeCross, x, y]
    ring
  rw [he, neg_pos] at hn
  exact hp.not_ge hn.le

theorem inter_eq_singleton (hab : IsDirectedSide V a b) (hbc : IsDirectedSide V b c)
    (hac : a ≠ c) : segment ℝ a b ∩ segment ℝ b c = {b} := by
  have ha : a ∉ segment ℝ b c := fun h =>
    (hbc.strictlyLeft a hab.left hab.ne hac).ne'
      ((orientDet_eq_zero_iff_mem_line hbc.ne a).mpr (mem_segment_iff_wbtw.mp h).mem_affineSpan)
  have he := convexHull_inter_exposed (Set.pair_subset hab.left hab.right) hbc.isExposed
  rwa [convexHull_pair, Set.insert_inter_of_notMem ha, Set.singleton_inter_of_mem
    (left_mem_segment ℝ b c), convexHull_singleton] at he

end IsDirectedSide

variable {S : Finset Pt} {L : LiftPlane} {i j k l : S} {q : S → Pt}

namespace LiftPlane

theorem notMem_interior_contactSites (hL : L.Below S) (u : L.contactSites S) :
    u.val ∉ interior (convexHull ℝ (L.contactSites S : Set Pt)) := by
  rw [coe_contactSites]
  exact (Set.disjoint_left.mp (disjoint_interior_extremePoints (L.contactHull S)).symm)
    ((extremePoints_contactHull hL).symm.subset (mem_contactSites.mp u.property))

theorem isDirectedSide_of_mem_boundaryRays (D : DelaunayTriangulation S)
    (hL : L ∈ polygonPlanes S) {u v : L.contactSites S}
    (hv : v ∈ boundaryRays (restrictToPolygon D hL) u 1) :
    IsDirectedSide (L.contacts S) u v := by
  have hu' := mem_contactSites.mp u.property
  have hv' := mem_contactSites.mp v.property
  have hne := Subtype.val_injective.ne (adj_of_mem_boundaryRays hv).ne
  refine ⟨hu', hv', hne, (strictlyLeft_iff hL.1 hu' hv' hne).mpr ?_⟩
  intro z hz
  have hs := oangle_sign_of_mem_boundaryRays hv
    (subset_convexHull ℝ _ (mem_contactSites.mpr hz))
  rw [oangle_sign_eq_sign_orientDet, sign_eq_zero_iff, sign_eq_one_iff] at hs
  exact hs.elim Eq.ge le_of_lt

theorem isDirectedSide_iff_mem_orientedBoundaryEdges (D : DelaunayTriangulation S)
    (hL : L ∈ polygonPlanes S) (u v : L.contactSites S) :
    IsDirectedSide (L.contacts S) u v ↔
      (u, v) ∈ orientedBoundaryEdges (restrictToPolygon D hL) := by
  rw [mem_orientedBoundaryEdges]
  refine ⟨fun h => ?_, isDirectedSide_of_mem_boundaryRays D hL⟩
  obtain ⟨w, hw⟩ := nonempty_boundaryRays (restrictToPolygon D hL)
    (notMem_interior_contactSites hL.1 u) one_ne_zero
  have he : v = w := Subtype.ext (h.unique_next (isDirectedSide_of_mem_boundaryRays D hL hw))
  exact he.symm ▸ hw

theorem exists_directed_neighbors (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    (hi : i.val ∈ L.contacts S) :
    ∃ u v : S, u ≠ v ∧ IsDirectedSide (L.contacts S) u i ∧ IsDirectedSide (L.contacts S) i v := by
  let a : L.contactSites S := ⟨i, mem_contactSites.mpr hi⟩
  have ha := notMem_interior_contactSites hL.1 a
  obtain ⟨u, hu⟩ := nonempty_boundaryRays (restrictToPolygon D hL) ha
    (by decide : (-1 : SignType) ≠ 0)
  obtain ⟨v, hv⟩ := nonempty_boundaryRays (restrictToPolygon D hL) ha one_ne_zero
  have hne : u ≠ v := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hu).1
  have hin := (isDirectedSide_iff_mem_orientedBoundaryEdges D hL u a).mpr
    (mem_orientedBoundaryEdges_iff_final.mpr hu)
  have hout := isDirectedSide_of_mem_boundaryRays D hL hv
  have huv : u.val ≠ v.val := Subtype.val_injective.ne hne
  exact ⟨⟨u, hin.left.1⟩, ⟨v, hout.right.1⟩, ne_of_apply_ne Subtype.val huv, hin, hout⟩

end LiftPlane

theorem mem_movedVertices_iff (hq : Function.Injective q) :
    q i ∈ movedVertices q V ↔ i.val ∈ V :=
  hq.mem_set_image

theorem movedVertices_mono (q : S → Pt) (hA : A ⊆ V) :
    movedVertices q A ⊆ movedVertices q V :=
  Set.image_mono fun _ hi => hA hi

namespace PreservesOrientations

variable (h : PreservesOrientations (Subtype.val : S → Pt) q)
include h

theorem isDirectedSide_iff (hL : L ∈ polygonPlanes S) (i j : S) :
    IsDirectedSide (movedVertices q (L.contacts S)) (q i) (q j) ↔
      IsDirectedSide (L.contacts S) i j := by
  have hq := h.injective_of_polygon hL
  constructor
  · intro hm
    have hi := (mem_movedVertices_iff hq).mp hm.left
    have hj := (mem_movedVertices_iff hq).mp hm.right
    exact ⟨hi, hj, Subtype.val_injective.ne (ne_of_apply_ne q hm.ne),
      (h.strictlyLeft_iff hL hi hj).mp hm.strictlyLeft⟩
  · intro ho
    exact ⟨mem_movedVertices q ho.left, mem_movedVertices q ho.right,
      hq.ne (ne_of_apply_ne Subtype.val ho.ne),
      (h.strictlyLeft_iff hL ho.left ho.right).mpr ho.strictlyLeft⟩

theorem exists_directed_neighbors (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    (hi : i.val ∈ L.contacts S) :
    let V := movedVertices q (L.contacts S)
    ∃ u v : S, u ≠ v ∧ IsDirectedSide V (q u) (q i) ∧ IsDirectedSide V (q i) (q v) ∧
      ∀ z ∈ V, q i ≠ z → (IsExposed ℝ (convexHull ℝ V) (segment ℝ (q i) z) ↔
        z = q u ∨ z = q v) := by
  obtain ⟨u, v, huv, hu, hv⟩ := LiftPlane.exists_directed_neighbors D hL hi
  have hin := (h.isDirectedSide_iff hL u i).mpr hu
  have hout := (h.isDirectedSide_iff hL i v).mpr hv
  refine ⟨u, v, huv, hin, hout, ?_⟩
  rintro _ ⟨j, hj, rfl⟩ hne
  have hij := ne_of_apply_ne q hne
  rw [← h.isSide_iff_isExposed hL hi hj hij, h.isSide_iff hL hi hj hij]
  constructor
  · rintro (hl | hr)
    · exact .inr (IsDirectedSide.unique_next ⟨hin.right, mem_movedVertices q hj, hne, hl⟩ hout)
    · exact .inl (IsDirectedSide.unique_prev ⟨mem_movedVertices q hj, hin.right, hne.symm, hr⟩ hin)
  · rintro (he | he)
    · rw [he]
      exact .inr hin.strictlyLeft
    · rw [he]
      exact .inl hout.strictlyLeft

theorem exposedPoints_movedVertices (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S) :
    (convexHull ℝ (movedVertices q (L.contacts S))).exposedPoints ℝ =
      movedVertices q (L.contacts S) := by
  refine Set.Subset.antisymm
    (exposedPoints_subset_extremePoints.trans extremePoints_convexHull_subset) ?_
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨u, v, huv, hin, hout, _⟩ := h.exists_directed_neighbors D hL hi
  have he := hin.isExposed.inter hout.isExposed
  rw [hin.inter_eq_singleton hout ((h.injective_of_polygon hL).ne huv)] at he
  exact mem_exposedPoints_iff_exposed_singleton.mpr he

theorem extremePoints_movedVertices (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S) :
    (convexHull ℝ (movedVertices q (L.contacts S))).extremePoints ℝ =
      movedVertices q (L.contacts S) :=
  Set.Subset.antisymm extremePoints_convexHull_subset
    ((h.exposedPoints_movedVertices D hL).symm.subset.trans exposedPoints_subset_extremePoints)

theorem extremePoints_convexHull_of_subset (D : DelaunayTriangulation S)
    (hL : L ∈ polygonPlanes S) (hA : A ⊆ movedVertices q (L.contacts S)) :
    (convexHull ℝ A).extremePoints ℝ = A := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun _ hz =>
    inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono hA) ?_
  exact ⟨subset_convexHull ℝ _ hz, (h.extremePoints_movedVertices D hL).symm.subset (hA hz)⟩

theorem vertex_mem_convexHull_iff (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    (hA : A ⊆ movedVertices q (L.contacts S)) (hz : z ∈ movedVertices q (L.contacts S)) :
    z ∈ convexHull ℝ A ↔ z ∈ A := by
  refine ⟨fun hx => (h.extremePoints_convexHull_of_subset D hL hA).subset ?_,
    fun ha => subset_convexHull ℝ A ha⟩
  exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono hA)
    ⟨hx, (h.extremePoints_movedVertices D hL).symm.subset hz⟩

theorem mem_convexHull_movedVertices_iff (D : DelaunayTriangulation S)
    (hL : L ∈ polygonPlanes S) (hA : A ⊆ L.contacts S) (hi : i.val ∈ L.contacts S) :
    q i ∈ convexHull ℝ (movedVertices q A) ↔ i.val ∈ A := by
  rw [h.vertex_mem_convexHull_iff D hL (movedVertices_mono q hA) (mem_movedVertices q hi),
    mem_movedVertices_iff (h.injective_of_polygon hL)]

theorem convexHull_inter_line (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    (hA : A ⊆ movedVertices q (L.contacts S)) (ha : a ∈ A) (hc : c ∈ A) (hac : a ≠ c) :
    convexHull ℝ A ∩ (line[ℝ, a, c] : Set Pt) = segment ℝ a c := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hl⟩
    have he := (h.extremePoints_convexHull_of_subset D hL hA).symm.subset
    rcases (collinear_insert_of_mem_affineSpan_pair hl).wbtw_or_wbtw_or_wbtw with hw | hw | hw
    · have heq := (mem_extremePoints_iff_forall_segment.mp (he ha)).2 z hz c
        (he hc).1 hw.mem_segment
      rw [heq.resolve_right hac.symm]
      exact left_mem_segment _ _ _
    · have heq := (mem_extremePoints_iff_forall_segment.mp (he hc)).2 a (he ha).1 z hz
        hw.mem_segment
      rw [heq.resolve_left hac]
      exact right_mem_segment _ _ _
    · exact hw.symm.mem_segment
  · rw [← convexHull_pair]
    exact Set.subset_inter (convexHull_mono (Set.pair_subset ha hc))
      (convexHull_subset_affineSpan _)

theorem movedVertices_inter_line (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    (ha : a ∈ movedVertices q (L.contacts S)) (hc : c ∈ movedVertices q (L.contacts S))
    (hac : a ≠ c) :
    movedVertices q (L.contacts S) ∩ (line[ℝ, a, c] : Set Pt) = {a, c} := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (Set.pair_subset ha hc)
    (subset_affineSpan ℝ _))
  rintro z ⟨hz, hl⟩
  rw [← h.vertex_mem_convexHull_iff D hL (Set.pair_subset ha hc) hz, convexHull_pair]
  exact (h.convexHull_inter_line D hL (Set.Subset.refl _) ha hc hac).subset
    ⟨subset_convexHull ℝ _ hz, hl⟩

theorem vertex_notMem_openSegment (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    (ha : a ∈ movedVertices q (L.contacts S)) (hc : c ∈ movedVertices q (L.contacts S))
    (hac : a ≠ c) (hz : z ∈ movedVertices q (L.contacts S)) : z ∉ openSegment ℝ a c := by
  intro hs
  have he := (h.extremePoints_movedVertices D hL).symm.subset hz
  obtain ⟨h₁, h₂⟩ := (mem_extremePoints.mp he).2 a (subset_convexHull ℝ _ ha)
    c (subset_convexHull ℝ _ hc) hs
  exact hac (h₁.trans h₂.symm)

theorem crossing_iff_sOppSide (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    (ha : a ∈ movedVertices q (L.contacts S)) (hc : c ∈ movedVertices q (L.contacts S))
    (hac : a ≠ c) (hb : b ∈ movedVertices q (L.contacts S)) (hd : d ∈ movedVertices q (L.contacts S))
    (hdis : Disjoint ({a, c} : Set Pt) {b, d}) :
    (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty ↔ (line[ℝ, a, c]).SOppSide b d := by
  constructor
  · rintro ⟨z, hz, hz'⟩
    have off {p : Pt} (hp : p ∈ movedVertices q (L.contacts S)) (hp' : p ∈ ({b, d} : Set Pt)) :
        p ∉ line[ℝ, a, c] := fun hl => Set.disjoint_left.mp hdis
      ((h.movedVertices_inter_line D hL ha hc hac).subset ⟨hp, hl⟩) hp'
    have on := (mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hz)).mem_affineSpan
    exact ⟨(mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hz')).wOppSide₁₃ on,
      off hb (by simp), off hd (by simp)⟩
  · intro hop
    obtain ⟨z, hz, hw⟩ := hop.exists_sbtw
    have hbd := mem_openSegment_of_ne_left_right hw.ne_left.symm hw.ne_right.symm hw.wbtw.mem_segment
    have hn : z ∉ movedVertices q (L.contacts S) :=
      fun hv => h.vertex_notMem_openSegment D hL hb hd hw.left_ne_right hv hbd
    have hQ := (convex_convexHull ℝ _).mem_of_wbtw hw.wbtw
      (subset_convexHull ℝ _ hb) (subset_convexHull ℝ _ hd)
    have hs := (h.convexHull_inter_line D hL (Set.Subset.refl _) ha hc hac).subset ⟨hQ, hz⟩
    exact ⟨z, mem_openSegment_of_ne_left_right (fun e => hn (e ▸ ha)) (fun e => hn (e ▸ hc)) hs,
      hbd⟩

theorem crossing_iff (D : DelaunayTriangulation S) (hL : L ∈ polygonPlanes S)
    (hi : i.val ∈ L.contacts S) (hj : j.val ∈ L.contacts S) (hij : i ≠ j)
    (hk : k.val ∈ L.contacts S) (hl : l.val ∈ L.contacts S)
    (hdis : Disjoint ({i, j} : Set S) {k, l}) :
    (openSegment ℝ (q i) (q j) ∩ openSegment ℝ (q k) (q l)).Nonempty ↔
      (openSegment ℝ i.val j.val ∩ openSegment ℝ k.val l.val).Nonempty := by
  have test {r : S → Pt} (hr : PreservesOrientations Subtype.val r) :
      (openSegment ℝ (r i) (r j) ∩ openSegment ℝ (r k) (r l)).Nonempty ↔
        (line[ℝ, r i, r j]).SOppSide (r k) (r l) := by
    have hr' := hr.injective_of_polygon hL
    refine hr.crossing_iff_sOppSide D hL (mem_movedVertices r hi) (mem_movedVertices r hj)
      (hr'.ne hij) (mem_movedVertices r hk) (mem_movedVertices r hl) ?_
    simpa only [Set.image_insert_eq, Set.image_singleton] using
      Set.disjoint_image_of_injective hr' hdis
  have hrefl : PreservesOrientations (Subtype.val : S → Pt) Subtype.val := fun _ _ _ _ => rfl
  rw [test h, h.sOppSide_iff hL hi hj hij hk hl, test hrefl]

end PreservesOrientations

theorem eventually_movedPolygons_parabolaMotion (D : DelaunayTriangulation S) {m : ℕ}
    (e : S ≃ Fin m) (w : S → Pt) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ L ∈ polygonPlanes S,
      let q := parabolaMotion e Subtype.val w τ
      let V := movedVertices q (L.contacts S)
      (convexHull ℝ V).extremePoints ℝ = V ∧
      (∀ i j : S, IsDirectedSide V (q i) (q j) ↔ IsDirectedSide (L.contacts S) i j) ∧
      ∀ i j k : S, i.val ∈ L.contacts S → j.val ∈ L.contacts S → k.val ∈ L.contacts S →
        SignType.sign (orientDet (q i) (q j) (q k)) = SignType.sign (orientDet i j k) := by
  filter_upwards [eventually_preservesOrientations_parabolaMotion e Subtype.val w] with τ h
  intro L hL
  exact ⟨h.extremePoints_movedVertices D hL, h.isDirectedSide_iff hL,
    fun _ _ _ hi hj hk => h.sign_of_contacts hL.1 hi hj hk⟩

end DelaunayDirect.GPMotion
