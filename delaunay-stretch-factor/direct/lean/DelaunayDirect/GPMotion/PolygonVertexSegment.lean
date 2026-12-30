import DelaunayDirect.GPMotion.MovedCover
import DelaunayDirect.GPMotion.GenericSegment

noncomputable section

namespace DelaunayDirect.GPMotion

open AffineMap

variable {S : Finset Pt} {D : DelaunayTriangulation S} {L : LiftPlane}
  {q : S → Pt} {i a c : S} {z : Pt}

theorem eq_of_mem_interior_region_of_common_face {X Y : Triangle}
    (he : X.region ∩ Y.region = convexHull ℝ ((X.vertices : Set Pt) ∩ Y.vertices))
    (hx : z ∈ interior X.region) (hy : z ∈ Y.region) : X = Y := by
  have hr : Set.range (Subtype.val : X.vertices → Pt) = (X.vertices : Set Pt) :=
    Subtype.range_val
  let B : AffineBasis X.vertices ℝ Pt := ⟨Subtype.val, affineIndependent_triangle_vertices X,
    by rw [hr]; exact affineSpan_eq_top_iff_not_collinear.mpr X.noncollinear⟩
  have hz := he.subset ⟨interior_subset hx, hy⟩
  have hb : Set.range B = (X.vertices : Set Pt) := hr
  rw [Triangle.region, ← hb, B.interior_convexHull, Set.mem_ofPred_eq] at hx
  apply triangle_eq_of_vertices_eq
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [X.card_vertices, Y.card_vertices])
  intro p hp
  let j : X.vertices := ⟨p, hp⟩
  by_contra hn
  have hzero : Set.EqOn (B.coord j) (AffineMap.const ℝ Pt (0 : ℝ))
      ((X.vertices : Set Pt) ∩ Y.vertices) := by
    rintro w ⟨hw, hw'⟩
    obtain ⟨k, rfl⟩ := hb.symm.subset hw
    exact B.coord_apply_ne (fun e => hn (show B j ∈ Y.vertices from e.symm ▸ hw'))
  exact (hx j).ne' (AffineMap.eqOn_affineSpan hzero (convexHull_subset_affineSpan _ hz))

abbrev PreservesOrientations.movedPiece (h : PreservesOrientations Subtype.val q)
    (A : polygonTriangles D L) : Triangle :=
  h.movedTriangle (polygonTriangles_subset D L A.property)

variable {T A B : polygonTriangles D L} {h : PreservesOrientations Subtype.val q}

theorem PreservesOrientations.eq_of_mem_interior_movedPiece
    (h : PreservesOrientations Subtype.val q) (hL : L ∈ polygonPlanes S)
    (ha : z ∈ interior (h.movedPiece A).region) (hb : z ∈ (h.movedPiece B).region) :
    A = B := by
  have he := eq_of_mem_interior_region_of_common_face
    (h.movedTriangle_common_face hL A.property B.property) ha hb
  exact Subtype.ext ((h.movedTriangle_eq_iff _ _).mp he)

structure PolygonVertexSegment (h : PreservesOrientations Subtype.val q)
    (T : polygonTriangles D L) (i : S) where
  polygon : L ∈ polygonPlanes S
  contact : i.val ∈ L.contacts S
  outside : q i ∉ (h.movedPiece T).region
  start : Pt
  inside : start ∈ interior (h.movedPiece T).region
  off : ∀ a c : S, start ∉ line[ℝ, q a, q c]

theorem PreservesOrientations.exists_polygonVertexSegment
    (h : PreservesOrientations Subtype.val q) (hL : L ∈ polygonPlanes S)
    (T : polygonTriangles D L) (hi : i.val ∈ L.contacts S) (hout : i.val ∉ T.val.vertices) :
    Nonempty (PolygonVertexSegment h T i) := by
  let lines (e : S × S) := line[ℝ, q e.1, q e.2]
  have hd := (open_dense_off_subspaces lines fun _ he =>
    affineSpan_eq_top_iff_not_collinear.mp he (collinear_pair ℝ _ _)).2
  obtain ⟨x, hx, ht⟩ := hd.exists_mem_open isOpen_interior
    (interior_region_nonempty (h.movedPiece T))
  exact ⟨⟨hL, hi, mt (h.mem_region_movedTriangle_iff hL T.property hi).mp hout,
    x, ht, fun a c => hx (a, c)⟩⟩

namespace PolygonVertexSegment

variable (g : PolygonVertexSegment h T i) {u t v : ℝ}

def point : ℝ →ᵃ[ℝ] Pt := lineMap g.start (q i)

@[simp] theorem point_zero : g.point 0 = g.start := lineMap_apply_zero _ _
@[simp] theorem point_one : g.point 1 = q i := lineMap_apply_one _ _

theorem continuous_point : Continuous g.point := lineMap_continuous

theorem injective_point : Function.Injective g.point :=
  lineMap_injective ℝ (fun he => g.outside (he ▸ interior_subset g.inside))

theorem openSegment_subset_interior :
    openSegment ℝ g.start (q i) ⊆ interior (convexHull ℝ (movedVertices q (L.contacts S))) := by
  have hs : (h.movedPiece T).region ⊆ convexHull ℝ (movedVertices q (L.contacts S)) := by
    rw [PreservesOrientations.movedPiece, h.region_movedTriangle]
    exact convexHull_mono (movedVertices_mono q (mem_polygonTriangles.mp T.property).2)
  exact (convex_convexHull ℝ _).openSegment_interior_self_subset_interior
    (interior_mono hs g.inside) (subset_convexHull ℝ _ (mem_movedVertices q g.contact))

theorem avoids : Disjoint (openSegment ℝ g.start (q i)) (movedVertices q (L.contacts S)) :=
  Set.disjoint_left.mpr fun _ hz hv => Set.disjoint_left.mp (disjoint_interior_extremePoints _)
    (g.openSegment_subset_interior hz) ((h.extremePoints_movedVertices D g.polygon).symm.subset hv)

theorem point_mem_interior (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    g.point t ∈ interior (convexHull ℝ (movedVertices q (L.contacts S))) :=
  g.openSegment_subset_interior (lineMap_mem_openSegment ℝ _ _ ht)

theorem eq_of_mem_line (hu : g.point u ∈ line[ℝ, q a, q c])
    (hv : g.point v ∈ line[ℝ, q a, q c]) : u = v := by
  by_contra hne
  have hne' := g.injective_point.ne hne
  have he : line[ℝ, g.point u, g.point v] = line[ℝ, g.start, q i] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (lineMap_mem_affineSpan_pair _ _ _)
      (lineMap_mem_affineSpan_pair _ _ _) hne'
  apply g.off a c
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hu hv hne', he]
  exact left_mem_affineSpan_pair ℝ _ _

theorem sbtw_point (hu : u < t) (hv : t < v) : Sbtw ℝ (g.point u) (g.point t) (g.point v) :=
  g.injective_point.sbtw_map_iff.mpr
    ⟨(wbtw_iff_of_le (hu.trans hv).le).mpr ⟨hu.le, hv.le⟩, hu.ne', hv.ne⟩

theorem transverse (hu : u < t) (hv : t < v) (hz : g.point t ∈ openSegment ℝ (q a) (q c)) :
    (line[ℝ, q a, q c]).SOppSide (g.point u) (g.point v) := by
  have hl := (mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hz)).mem_affineSpan
  exact (g.sbtw_point hu hv).sOppSide_of_notMem_of_mem
    (fun hm => hu.ne (g.eq_of_mem_line hm hl)) hl

def crossingTimes : Set ℝ :=
  {t ∈ Set.Ioo (0 : ℝ) 1 | ∃ A : polygonTriangles D L, g.point t ∈ frontier (h.movedPiece A).region}

theorem crossingTimes_subset : g.crossingTimes ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht => ht.1

theorem exists_diagonal_of_crossing (ht : t ∈ g.crossingTimes) :
    ∃ A B : polygonTriangles D L, ∃ a b c d : S, FlipQuadrilateral D a b c d A.val B.val ∧
      g.point t ∈ openSegment ℝ (q a) (q c) ∧ (line[ℝ, q a, q c]).SOppSide g.start (q i) := by
  obtain ⟨ht, A, hz⟩ := ht
  obtain ⟨U, hU, a, b, c, d, F, he⟩ := h.exists_flipQuadrilateral_of_mem_frontier_movedTriangle
    g.polygon A.property hz (g.point_mem_interior ht)
  exact ⟨A, ⟨U, hU⟩, a, b, c, d, F, he, by simpa using g.transverse ht.1 ht.2 he⟩

theorem finite_crossingTimes : g.crossingTimes.Finite := by
  let times (a c : S) := {t | g.point t ∈ line[ℝ, q a, q c]}
  have hf (a c : S) : (times a c).Finite :=
    Set.Subsingleton.finite fun _ hu _ hv => g.eq_of_mem_line hu hv
  refine (Set.finite_iUnion fun a => Set.finite_iUnion (hf a)).subset ?_
  intro t ht
  obtain ⟨_, _, a, _, c, _, _, hz, _⟩ := g.exists_diagonal_of_crossing ht
  exact Set.mem_iUnion₂.mpr ⟨a, c,
    (mem_segment_iff_wbtw.mp (openSegment_subset_segment _ _ _ hz)).mem_affineSpan⟩

theorem notMem_interior_of_crossing (ht : t ∈ g.crossingTimes) (A : polygonTriangles D L) :
    g.point t ∉ interior (h.movedPiece A).region := by
  obtain ⟨_, B, hb⟩ := ht
  rw [(h.movedPiece B).isClosed_region.frontier_eq] at hb
  intro ha
  exact hb.2 (h.eq_of_mem_interior_movedPiece g.polygon ha hb.1 ▸ ha)

structure Piece (u v : ℝ) (A : polygonTriangles D L) : Prop where
  lt : u < v
  inside : Set.MapsTo g.point (Set.Ioo u v) (interior (h.movedPiece A).region)

namespace Piece

variable {g}

theorem closed (p : g.Piece u v A) : Set.MapsTo g.point (Set.Icc u v) (h.movedPiece A).region := by
  have hc := (p.inside.mono_right interior_subset).closure g.continuous_point
  rwa [closure_Ioo p.lt.ne, (h.movedPiece A).isClosed_region.closure_eq] at hc

theorem left (p : g.Piece u v A) : g.point u ∈ (h.movedPiece A).region :=
  p.closed (Set.left_mem_Icc.mpr p.lt.le)

theorem right (p : g.Piece u v A) : g.point v ∈ (h.movedPiece A).region :=
  p.closed (Set.right_mem_Icc.mpr p.lt.le)

theorem unique (p : g.Piece u v A) (ht : t ∈ Set.Ioo u v)
    (hb : g.point t ∈ (h.movedPiece B).region) : A = B :=
  h.eq_of_mem_interior_movedPiece g.polygon (p.inside ht) hb

theorem initial (p : g.Piece 0 v A) : A = T :=
  (h.eq_of_mem_interior_movedPiece g.polygon g.inside (by simpa using p.left)).symm

theorem terminal (p : g.Piece u 1 A) : i.val ∈ A.val.vertices :=
  (h.mem_region_movedTriangle_iff g.polygon A.property g.contact).mp (by simpa using p.right)

end Piece

theorem existsUnique_piece (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v)
    (hfree : ∀ t ∈ Set.Ioo u v, t ∉ g.crossingTimes) :
    ∃! A : polygonTriangles D L, g.Piece u v A := by
  have hs := Set.Ioo_subset_Ioo hu hv
  obtain ⟨r, hr⟩ := Set.nonempty_Ioo.mpr huv
  obtain ⟨U, hU, hz⟩ := h.exists_moved_polygon_triangle D g.polygon
    (interior_subset (g.point_mem_interior (hs hr)))
  let A : polygonTriangles D L := ⟨U, hU⟩
  let R := (h.movedPiece A).region
  have hin {s : ℝ} (hs' : s ∈ Set.Ioo u v) (hm : g.point s ∈ R) :
      g.point s ∈ interior R :=
    (mem_interior_iff_notMem_frontier hm).mpr fun hf => hfree s hs' ⟨hs hs', A, hf⟩
  have hc : closure (g.point ⁻¹' interior R) ⊆ g.point ⁻¹' R :=
    closure_minimal (Set.preimage_mono interior_subset)
      ((h.movedPiece A).isClosed_region.preimage g.continuous_point)
  have hp : g.Piece u v A := ⟨huv, isPreconnected_Ioo.subset_of_closure_inter_subset
    (isOpen_interior.preimage g.continuous_point) ⟨r, hr, hin hr hz⟩
    (fun _ ht => hin ht.2 (hc ht.1))⟩
  exact ⟨A, hp, fun _ p => p.unique hr hz⟩

theorem exists_next_piece (hu : 0 ≤ u) (hu' : u < 1) :
    ∃ v ∈ insert 1 g.crossingTimes, v ≤ 1 ∧ ∃ A : polygonTriangles D L, g.Piece u v A := by
  have hf := g.finite_crossingTimes.insert 1
  obtain ⟨v, ⟨hv, huv⟩, hmin⟩ := Set.exists_min_image _ id (hf.sep (u < ·))
    ⟨1, Set.mem_insert _ _, hu'⟩
  have hv' : v ≤ 1 := hmin 1 ⟨Set.mem_insert _ _, hu'⟩
  refine ⟨v, hv, hv', (g.existsUnique_piece hu hv' huv ?_).exists⟩
  exact fun t ht he => ht.2.not_ge (hmin t ⟨Set.mem_insert_of_mem _ he, ht.1⟩)

theorem exists_first_crossing : ∃ t ∈ g.crossingTimes, g.Piece 0 t T := by
  obtain ⟨t, ht, _, A, p⟩ := g.exists_next_piece le_rfl zero_lt_one
  have hp : g.Piece 0 t T := p.initial ▸ p
  rcases ht with rfl | ht
  · exact (g.outside (by simpa using hp.right)).elim
  · exact ⟨t, ht, hp⟩

theorem crossingTimes_nonempty : g.crossingTimes.Nonempty :=
  let ⟨t, ht, _⟩ := g.exists_first_crossing
  ⟨t, ht⟩

theorem exists_adjacent_pieces (ht : t ∈ g.crossingTimes) :
    ∃ u ∈ insert 0 g.crossingTimes, ∃ v ∈ insert 1 g.crossingTimes,
      ∃ A B : polygonTriangles D L, g.Piece u t A ∧ g.Piece t v B := by
  obtain ⟨ht₀, ht₁⟩ := g.crossingTimes_subset ht
  have hf := g.finite_crossingTimes.insert 0
  obtain ⟨u, ⟨hu, hut⟩, hmax⟩ := Set.exists_max_image _ id (hf.sep (· < t))
    ⟨0, Set.mem_insert _ _, ht₀⟩
  have hu' : 0 ≤ u := hmax 0 ⟨Set.mem_insert _ _, ht₀⟩
  obtain ⟨A, p, _⟩ := g.existsUnique_piece hu' ht₁.le hut fun s hs he =>
    hs.1.not_ge (hmax s ⟨Set.mem_insert_of_mem _ he, hs.2⟩)
  obtain ⟨v, hv, _, B, r⟩ := g.exists_next_piece ht₀.le ht₁
  exact ⟨u, hu, v, hv, A, B, p, r⟩

theorem exists_diagonal_between_pieces (ht : t ∈ g.crossingTimes)
    (p : g.Piece u t A) (r : g.Piece t v B) :
    ∃ a b c d : S, FlipQuadrilateral D a b c d A.val B.val ∧
      g.point t ∈ openSegment ℝ (q a) (q c) ∧
      (line[ℝ, q a, q c]).SOppSide (g.point u) (g.point v) := by
  have hne : A ≠ B := by
    rintro rfl
    obtain ⟨s, hs⟩ := Set.nonempty_Ioo.mpr p.lt
    obtain ⟨w, hw⟩ := Set.nonempty_Ioo.mpr r.lt
    exact g.notMem_interior_of_crossing ht A ((convex_convexHull ℝ _).interior.mem_of_wbtw
      (g.sbtw_point hs.2 hw.1).wbtw (p.inside hs) (r.inside hw))
  have hoff := Set.disjoint_left.mp g.avoids (lineMap_mem_openSegment ℝ _ _ ht.1)
  obtain ⟨a, b, c, d, F, hz⟩ := h.exists_flipQuadrilateral_of_mem_moved_inter g.polygon
    A.property B.property (Subtype.val_injective.ne hne) ⟨p.right, r.left⟩ hoff
  exact ⟨a, b, c, d, F, hz, g.transverse p.lt r.lt hz⟩

theorem exists_terminal_piece_of_step {P : ℝ → ℝ → polygonTriangles D L → Prop}
    (initial : ∀ ⦃t⦄, t ∈ g.crossingTimes → g.Piece 0 t T → P 0 t T)
    (step : ∀ ⦃u t v A B⦄, t ∈ g.crossingTimes → g.Piece u t A → g.Piece t v B →
      P u t A → P t v B) :
    ∃ u ∈ g.crossingTimes, ∃ A : polygonTriangles D L, g.Piece u 1 A ∧ P u 1 A := by
  let reached := {t ∈ g.crossingTimes | ∃ u A, g.Piece u t A ∧ P u t A}
  obtain ⟨s, hs, ps⟩ := g.exists_first_crossing
  have hn : reached.Nonempty := ⟨s, hs, 0, T, ps, initial hs ps⟩
  obtain ⟨t, ⟨ht, u, A, p, hp⟩, hmax⟩ := Set.exists_max_image reached id
    (g.finite_crossingTimes.sep _) hn
  obtain ⟨ht₀, ht₁⟩ := g.crossingTimes_subset ht
  obtain ⟨v, hv, _, B, r⟩ := g.exists_next_piece ht₀.le ht₁
  have hr := step ht p r hp
  rcases hv with rfl | hv
  · exact ⟨t, ht, B, r, hr⟩
  · exact (r.lt.not_ge (hmax v ⟨hv, t, B, r, hr⟩)).elim

end PolygonVertexSegment

end DelaunayDirect.GPMotion
