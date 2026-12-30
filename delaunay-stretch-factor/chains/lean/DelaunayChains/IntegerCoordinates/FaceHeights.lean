import DelaunayChains.IntegerCoordinates.EdgeCount
import DelaunayChains.IntegerCoordinates.HullSides

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {S : Finset Pt} {a b z : Pt} {C : Disk} {T : Triangle} {u v : S}
  {e : Sym2 S}

def edgeDet (a b : Pt) : Pt →ᵃ[ℝ] ℝ :=
  (edgeForm a b).toLinearMap.toAffineMap - AffineMap.const ℝ Pt (edgeForm a b a)

theorem edgeDet_apply (a b z : Pt) :
    edgeDet a b z = edgeForm a b z - edgeForm a b a := rfl

theorem edgeDet_swap (a b : Pt) : edgeDet b a = -edgeDet a b := by
  have h : edgeForm b a = -edgeForm a b := by
    unfold edgeForm
    rw [← neg_sub, map_neg]
  ext z
  rw [neg_apply, edgeDet_apply, edgeDet_apply, h, neg_apply, neg_apply, edgeForm_eq, neg_sub_neg,
    neg_sub]

theorem edgeDet_eq_zero_iff (hab : a ≠ b) :
    edgeDet a b z = 0 ↔ z ∈ line[ℝ, a, b] := by
  rw [edgeDet_apply, sub_eq_zero, mem_line_iff_of_eq (edgeForm_ne_zero hab) hab (edgeForm_eq a b)]

def edgeHeight : Sym2 S → Pt → ℝ :=
  Sym2.lift ⟨fun u v z => |edgeDet u.val v.val z|, fun u v => by
    funext z
    dsimp only
    rw [edgeDet_swap, neg_apply, abs_neg]⟩

@[simp] theorem edgeHeight_mk : edgeHeight s(u, v) z = |edgeDet u.val v.val z| := rfl

theorem convexOn_edgeHeight (e : Sym2 S) : ConvexOn ℝ Set.univ (edgeHeight e) := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    simpa only [Set.preimage_univ, Function.comp_def, Real.norm_eq_abs] using!
      convexOn_univ_norm.comp_affineMap (edgeDet u.val v.val)

variable (D : DelaunayTriangulation S)

def circleEdges (C : Disk) : Finset (Sym2 S) :=
  (D.triangles.filter (·.circumdisk = C)).biUnion (triangleEdges S)

theorem mem_circleEdges :
    e ∈ circleEdges D C ↔ ∃ T ∈ D.triangles, T.circumdisk = C ∧ e ∈ triangleEdges S T := by
  simp only [circleEdges, mem_biUnion, mem_filter, and_assoc]

theorem triangleEdges_subset_circleEdges (ht : T ∈ D.triangles) :
    triangleEdges S T ⊆ circleEdges D T.circumdisk :=
  fun _ he => (mem_circleEdges D).mpr ⟨T, ht, rfl, he⟩

theorem circleEdge_data (he : s(u, v) ∈ circleEdges D C) :
    D.graph.Adj u v ∧ u.val ∈ C.circle ∧ v.val ∈ C.circle := by
  obtain ⟨U, hu, rfl, hU⟩ := (mem_circleEdges D).mp he
  obtain ⟨hne, ha, hb⟩ := mem_triangleEdges.mp hU
  exact ⟨⟨hne, U, hu, ha, hb⟩, U.on_circle ha, U.on_circle hb⟩

def faceHeight (C : Disk) (z : Pt) : ℝ := ∑ e ∈ circleEdges D C, edgeHeight e z

theorem convexOn_faceHeight (C : Disk) : ConvexOn ℝ Set.univ (faceHeight D C) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  unfold faceHeight
  rw [smul_sum, smul_sum, ← sum_add_distrib]
  exact sum_le_sum fun e _ => (convexOn_edgeHeight e).2 hx hy ha hb hab

theorem line_inter_closedDisk (hab : a ≠ b) (ha : a ∈ C.circle) (hb : b ∈ C.circle) :
    (line[ℝ, a, b] : Set Pt) ∩ C.closedDisk = segment ℝ a b := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter ?_ ((convex_closedBall _ _).segment_subset
    (Metric.sphere_subset_closedBall ha) (Metric.sphere_subset_closedBall hb)))
  · rintro p ⟨hl, hd⟩
    have hc : Collinear ℝ ({a, p, b} : Set Pt) := by
      rw [Set.insert_comm]
      exact collinear_insert_of_mem_affineSpan_pair hl
    exact (hc.wbtw_of_dist_eq_of_dist_le ((C.mem_circle a).mp ha)
      ((C.mem_closedDisk p).mp hd) ((C.mem_circle b).mp hb) hab).mem_segment
  rw [← convexHull_pair]
  exact convexHull_subset_affineSpan _

def triangleBasis (T : Triangle) : AffineBasis T.vertices ℝ Pt :=
  ⟨_, triangle_affineIndependent T,
    (triangle_affineIndependent T).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_coe, T.card_vertices, finrank_euclideanSpace_fin])⟩

theorem range_triangleBasis (T : Triangle) :
    Set.range (triangleBasis T) = (T.vertices : Set Pt) := by
  change Set.range ((↑) : T.vertices → Pt) = _
  simp

theorem edge_disjoint_interior (huv : D.graph.Adj u v) (ht : T ∈ D.triangles) :
    Disjoint (segment ℝ u.val v.val) (interior T.region) := by
  obtain ⟨w, hw, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u.val, v.val} : Finset Pt).card < T.vertices.card by
      rw [card_pair_eq_two_iff.mpr (Subtype.coe_ne_coe.mpr huv.ne), T.card_vertices]
      decide)
  let i : T.vertices := ⟨w, hw⟩
  refine Set.disjoint_left.mpr fun z hz hi => ?_
  have h : z ∈ convexHull ℝ (({u.val, v.val} : Set Pt) ∩ T.vertices) := by
    rw [← edge_inter_region D huv ht]
    exact ⟨hz, interior_subset hi⟩
  have hzero : (triangleBasis T).coord i z = 0 := by
    refine convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage
      ((triangleBasis T).coord i)) h
    rintro p ⟨hp, hp'⟩
    apply (triangleBasis T).coord_apply_ne (j := ⟨p, hp'⟩)
    intro he
    have he' : w = p := congrArg Subtype.val he
    exact hn (by simpa [he'] using hp)
  rw [Triangle.region, ← range_triangleBasis, AffineBasis.interior_convexHull] at hi
  exact (hi i).ne' hzero

theorem edgeDet_ne_zero_of_interior (ht : T ∈ D.triangles)
    (he : s(u, v) ∈ circleEdges D T.circumdisk) (hz : z ∈ interior T.region) :
    edgeDet u.val v.val z ≠ 0 := by
  obtain ⟨huv, hu, hv⟩ := circleEdge_data D he
  have hn := Subtype.coe_ne_coe.mpr huv.ne
  intro h
  apply Set.disjoint_left.mp (edge_disjoint_interior D huv ht) _ hz
  rw [← line_inter_closedDisk hn hu hv]
  exact ⟨(edgeDet_eq_zero_iff hn).mp h,
    T.circumdisk.face_subset_closedDisk S (D.region_subset_face ht (interior_subset hz))⟩

theorem edgeHeight_branch (ht : T ∈ D.triangles) (he : s(u, v) ∈ circleEdges D T.circumdisk) :
    Set.EqOn (edgeDet u.val v.val) (edgeHeight s(u, v)) T.region ∨
    Set.EqOn (-edgeDet u.val v.val : Pt →ᵃ[ℝ] ℝ) (edgeHeight s(u, v)) T.region := by
  let f := edgeDet u.val v.val
  have hf := f.continuous_of_finiteDimensional
  have hc : Convex ℝ T.region := convex_convexHull ..
  have extend (g : Pt →ᵃ[ℝ] ℝ) (hg : Set.EqOn g (edgeHeight s(u, v)) (interior T.region)) :
      Set.EqOn g (edgeHeight s(u, v)) T.region := by
    have h := hg.closure g.continuous_of_finiteDimensional hf.abs
    rwa [hc.closure_interior_eq_closure_of_nonempty_interior (region_interior_nonempty T),
      T.isClosed_region.closure_eq] at h
  by_cases h : ∀ z ∈ interior T.region, 0 ≤ f z
  · exact .inl (extend f fun z hz => (abs_of_nonneg (h z hz)).symm)
  push Not at h
  obtain ⟨x, hx, hneg⟩ := h
  refine .inr (extend (-f) fun z hz => (abs_of_nonpos ?_).symm)
  by_contra! hpos
  obtain ⟨p, hp, heq⟩ := hc.interior.isPreconnected.intermediate_value hx hz hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f x) (f z) from ⟨hneg.le, hpos.le⟩)
  exact edgeDet_ne_zero_of_interior D ht he hp heq

end DelaunayChains.IntegerCoordinates
