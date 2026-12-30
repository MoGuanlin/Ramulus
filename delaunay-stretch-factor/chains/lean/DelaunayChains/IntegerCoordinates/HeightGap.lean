import DelaunayChains.IntegerCoordinates.FaceHeights

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {S : Finset Pt} {T : Triangle} {p q : Pt} {e : Sym2 S}

def interpolate (T : Triangle) (f : Pt → ℝ) : Pt →ᵃ[ℝ] ℝ :=
  ∑ i : T.vertices, f i.val • (triangleBasis T).coord i

theorem interpolate_vertex (f : Pt → ℝ) (hp : p ∈ T.vertices) :
    interpolate T f p = f p := by
  let j : T.vertices := ⟨p, hp⟩
  change interpolate T f (triangleBasis T j) = f j.val
  rw [interpolate, sum_apply, sum_eq_single j]
  · rw [smul_apply, AffineBasis.coord_apply_eq, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [smul_apply, AffineBasis.coord_apply_ne _ hij, smul_zero]
  · exact fun h => (h (mem_univ j)).elim

theorem interpolate_eq {f : Pt → ℝ} {g : Pt →ᵃ[ℝ] ℝ}
    (h : Set.EqOn g f T.vertices) : interpolate T f = g := by
  apply AffineMap.ext_on (interior_convexHull_nonempty_iff_affineSpan_eq_top.mp
    (region_interior_nonempty T))
  intro p hp
  exact (interpolate_vertex f hp).trans (h hp).symm

variable (D : DelaunayTriangulation S)

theorem interpolate_edgeHeight (ht : T ∈ D.triangles) (he : e ∈ circleEdges D T.circumdisk) :
    Set.EqOn (interpolate T (edgeHeight e)) (edgeHeight e) T.region ∧
    ∀ z, interpolate T (edgeHeight e) z ≤ edgeHeight e z := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hsub : (T.vertices : Set Pt) ⊆ T.region := subset_convexHull ℝ _
    rcases edgeHeight_branch D ht he with h | h
    · rw [interpolate_eq (h.mono hsub)]
      exact ⟨h, fun _ => le_abs_self _⟩
    rw [interpolate_eq (h.mono hsub)]
    exact ⟨h, fun _ => neg_le_abs _⟩

def facePlane (T : Triangle) : Pt →ᵃ[ℝ] ℝ := interpolate T (faceHeight D T.circumdisk)

theorem facePlane_vertex (hp : p ∈ T.vertices) :
    facePlane D T p = faceHeight D T.circumdisk p := interpolate_vertex _ hp

theorem facePlane_eq_sum (T : Triangle) :
    facePlane D T = ∑ e ∈ circleEdges D T.circumdisk, interpolate T (edgeHeight e) := by
  apply interpolate_eq
  intro p hp
  rw [sum_apply]
  exact sum_congr rfl fun e _ => interpolate_vertex (edgeHeight e) hp

theorem facePlane_eqOn (ht : T ∈ D.triangles) :
    Set.EqOn (facePlane D T) (faceHeight D T.circumdisk) T.region := by
  intro z hz
  rw [facePlane_eq_sum, sum_apply]
  exact sum_congr rfl fun _ he => (interpolate_edgeHeight D ht he).1 hz

theorem facePlane_le (ht : T ∈ D.triangles) (z : Pt) :
    facePlane D T z ≤ faceHeight D T.circumdisk z := by
  rw [facePlane_eq_sum, sum_apply]
  exact sum_le_sum fun _ he => (interpolate_edgeHeight D ht he).2 z

theorem interpolate_opposite_edge (i : T.vertices) {u v : S} (huv : u ≠ v)
    (he : T.vertices.erase i.val = {u.val, v.val}) :
    0 < edgeHeight s(u, v) i.val ∧
    interpolate T (edgeHeight s(u, v)) = edgeHeight s(u, v) i.val • (triangleBasis T).coord i := by
  have ht : (T.vertices : Set Pt) = {i.val, u.val, v.val} := by
    have h := (insert_erase i.property).symm
    rw [he] at h
    simpa only [coe_insert, coe_singleton] using congrArg (fun t : Finset Pt => (t : Set Pt)) h
  have hn := Subtype.coe_ne_coe.mpr huv
  constructor
  · rw [edgeHeight_mk, abs_pos, Ne, edgeDet_eq_zero_iff hn]
    intro hl
    exact T.noncollinear (ht.symm ▸ collinear_insert_of_mem_affineSpan_pair hl)
  apply interpolate_eq
  intro p hp
  rw [smul_apply, smul_eq_mul]
  by_cases h : p = i.val
  · subst p
    rw [show (triangleBasis T).coord i i.val = 1 from (triangleBasis T).coord_apply_eq i, mul_one]
  have hz : (triangleBasis T).coord i p = 0 :=
    (triangleBasis T).coord_apply_ne (j := ⟨p, hp⟩) (fun heq => h (congrArg Subtype.val heq.symm))
  rw [hz, mul_zero, edgeHeight_mk, eq_comm, abs_eq_zero, edgeDet_eq_zero_iff hn]
  apply subset_affineSpan ℝ
  rw [ht] at hp
  exact (Set.mem_insert_iff.mp hp).resolve_left h

theorem exists_side_gap (hs : T.vertices ⊆ S) (hq : q ∉ T.region) :
    ∃ e ∈ triangleEdges S T, interpolate T (edgeHeight e) q < edgeHeight e q := by
  rw [Triangle.region, ← range_triangleBasis, AffineBasis.convexHull_eq_nonneg_coord,
    Set.mem_ofPred_eq] at hq
  push Not at hq
  obtain ⟨i, hi⟩ := hq
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (show (T.vertices.erase i.val).card = 2 by
    rw [card_erase_of_mem i.property, T.card_vertices])
  have ha : a ∈ T.vertices := mem_of_mem_erase (a := i.val) (by simp [he])
  have hb : b ∈ T.vertices := mem_of_mem_erase (a := i.val) (by simp [he])
  let u : S := ⟨a, hs ha⟩
  let v : S := ⟨b, hs hb⟩
  have huv : u ≠ v := Subtype.coe_ne_coe.mp hab
  refine ⟨s(u, v), mem_triangleEdges.mpr ⟨huv, ha, hb⟩, ?_⟩
  obtain ⟨hpos, hplane⟩ := interpolate_opposite_edge i huv he
  rw [hplane, smul_apply, smul_eq_mul]
  exact (mul_neg_of_pos_of_neg hpos hi).trans_le (abs_nonneg _)

theorem facePlane_lt_of_notMem_region (ht : T ∈ D.triangles) (hq : q ∉ T.region) :
    facePlane D T q < faceHeight D T.circumdisk q := by
  obtain ⟨e, he, hlt⟩ := exists_side_gap (D.vertices_subset T ht) hq
  rw [facePlane_eq_sum, sum_apply, faceHeight]
  exact sum_lt_sum (fun _ h => (interpolate_edgeHeight D ht h).2 q)
    ⟨e, triangleEdges_subset_circleEdges D ht he, hlt⟩

theorem faceHeight_gap (ht : T ∈ D.triangles) (hq : q ∈ T.circumdisk.circle)
    (hn : q ∉ T.vertices) : facePlane D T q < faceHeight D T.circumdisk q := by
  apply facePlane_lt_of_notMem_region D ht
  intro hz
  have hsub := (D.region_subset_face ht).trans (T.circumdisk.face_subset_closedDisk S)
  exact hn (extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset
    hsub ⟨hz, StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _ hq⟩))

end DelaunayChains.IntegerCoordinates
