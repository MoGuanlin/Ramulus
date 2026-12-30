module

public import DelaunayDirect.DelaunayCompletion.VertexAngles
public import DelaunayDirect.DelaunayCompletion.ClosedCoverage

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open AffineMap Filter Metric Set Topology

namespace PositiveTriangle

variable {A B C : Pt} {U : Set Pt}

local notation "T" => convexHull ℝ ({(A), B, C} : Set Pt)

theorem similar_corner (hU : U ∈ 𝓝[T] A) :
    ∃ t ∈ Ioo (0 : ℝ) 1, convexHull ℝ ({A, lineMap A B t, lineMap A C t} : Set Pt) ⊆ U := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  have near (D : Pt) : ∀ᶠ t in 𝓝[>] (0 : ℝ), lineMap A D t ∈ ball A r := by
    apply lineMap_continuous.continuousWithinAt.preimage_mem_nhdsWithin
    rw [lineMap_apply_zero]
    exact ball_mem_nhds _ hr
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hb, hc⟩ := (small.and ((near B).and (near C))).exists
  have ha : A ∈ T := subset_convexHull ℝ _ (by simp)
  have cv := convex_convexHull ℝ ({A, B, C} : Set Pt)
  refine ⟨t, ht, (convexHull_min ?_ ((convex_ball A r).inter cv)).trans sub⟩
  rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
  exact ⟨⟨mem_ball_self hr, ha⟩,
    ⟨hb, cv.lineMap_mem ha (subset_convexHull ℝ _ (by simp)) (Ioo_subset_Icc_self ht)⟩,
    ⟨hc, cv.lineMap_mem ha (subset_convexHull ℝ _ (by simp)) (Ioo_subset_Icc_self ht)⟩⟩

theorem eventually_sector (pos : 0 < orient A B C) (hU : U ∈ 𝓝[T] A) :
    ∀ᶠ q in 𝓝 A, 0 ≤ orient A B q → 0 ≤ orient C A q → q ∈ U := by
  obtain ⟨t, ht, sub⟩ := similar_corner hU
  have scale (D q : Pt) : orient A (lineMap A D t) q = t * orient A D q := by
    rw [orient_eq_det₂, lineMap_apply_module', add_sub_cancel_right, det₂_smul_left]
    rfl
  have area : 0 < orient A (lineMap A B t) (lineMap A C t) := by
    rw [scale, orient_swap A B, scale, ← mul_neg, ← orient_swap]
    exact mul_pos ht.1 (mul_pos ht.1 pos)
  have opp := area
  rw [orient_cyclic] at opp
  filter_upwards [eventually_orient_pos opp] with q hq ab ca
  apply sub
  rw [mem_iff_orient area, scale, orient_reverse A (lineMap A C t), scale, ← mul_neg,
    ← orient_reverse A C]
  exact ⟨mul_nonneg ht.1.le ab, hq.le, mul_nonneg ht.1.le ca⟩

end PositiveTriangle

namespace IndexedFaces

variable {ι : Type*} {F : Finset (ι × ι × ι)} {P : ι → Pt} {x : ι} {n : ℕ} {V : ℕ → ι}

theorem LinkCycle.covers_ball (c : LinkCycle F x n V) (s : FaceSigns F P) {U : ℕ → Set Pt}
    (hU : ∀ i < n, U i ∈ 𝓝[convexHull ℝ ({P x, P (V i), P (V (i + 1))} : Set Pt)] (P x)) :
    ∃ r > 0, ∀ q ∈ ball (P x) r, ∃ i < n, q ∈ U i := by
  have all : ∀ᶠ q in 𝓝 (P x), ∀ i ∈ Iio n, 0 ≤ orient (P x) (P (V i)) q →
      0 ≤ orient (P (V (i + 1))) (P x) q → q ∈ U i :=
    (eventually_all_finite (finite_Iio n)).mpr fun i hi =>
      PositiveTriangle.eventually_sector (s.incident_pos (c.face i)) (hU i hi)
  obtain ⟨r, hr, hit⟩ := Metric.eventually_nhds_iff.mp all
  refine ⟨r, hr, fun q hq => ?_⟩
  obtain ⟨i, hi, ab, ca⟩ := c.sector_cover s q
  exact ⟨i, hi, hit hq i hi ab ca⟩

theorem Incident.stored_region {y z : ι} (inc : Incident F x y z) (P : ι → Pt) :
    ∃ f ∈ F, Traverses f x y ∧ faceRegion P f = convexHull ℝ ({P x, P y, P z} : Set Pt) := by
  obtain ⟨f, hf, tr, rot⟩ := inc.stored
  refine ⟨f, hf, tr, ?_⟩
  rcases rot with rfl | rfl | rfl
  · rfl
  · rw [Set.insert_comm, Set.pair_comm (P x) (P z)]
    rfl
  · rw [Set.pair_comm (P y) (P z), Set.insert_comm]
    rfl

variable [DecidableEq ι]

theorem LinkCycle.bijOn_of_disjoint (c : LinkCycle F x n V) (s : FaceSigns F P)
    (disj : (F : Set _).PairwiseDisjoint fun f => interior (faceRegion P f)) :
    BijOn V (Iio n) (vertexLink F x) := by
  refine ⟨fun i _ => mem_vertexLink.mpr ⟨_, c.face i⟩, c.simple, ?_⟩
  let T (i : ℕ) := convexHull ℝ ({P x, P (V i), P (V (i + 1))} : Set Pt)
  obtain ⟨r, hr, cover⟩ := c.covers_ball s (U := T) fun _ _ => self_mem_nhdsWithin
  intro y hy
  obtain ⟨z, inc⟩ := mem_vertexLink.mp hy
  obtain ⟨f, hf, xy, region⟩ := inc.stored_region P
  have near : P x ∈ closure (interior (faceRegion P f) ∩ {p | OffEdges F P p}) := by
    rw [s.closure_face_offEdges hf, region]
    exact subset_convexHull ℝ _ (by simp)
  obtain ⟨q, hq, hit, off⟩ := mem_closure_iff_nhds.mp near _ (ball_mem_nhds _ hr)
  obtain ⟨i, hi, hti⟩ := cover q hq
  obtain ⟨g, hg, xv, eq⟩ := (c.face i).stored_region P
  have same : f = g := by
    by_contra ne
    exact Set.disjoint_left.mp (disj hf hg ne) hit
      ((OffEdges.mem_faceRegion_iff off s hg).mp (eq.symm ▸ hti))
  subst g
  refine ⟨i, hi, ?_⟩
  have face : Incident F f.1 f.2.1 f.2.2 := Or.inl hf
  have ab := s.incident_ne face
  have bc := s.incident_ne face.rotate
  have ca := s.incident_ne face.rotate.rotate
  unfold Traverses at xy xv
  grind

theorem SortedDisk.vertex_link {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι}
    {rs : List ℤ} {ws : List ι} {y : ι} (d : SortedDisk F P b M h β s rs ws)
    (inside : basisVertex x ∉ sideRealization (Exposed (s.run M rs ws).faces))
    (hy : y ∈ vertexLink (s.run M rs ws).faces x) :
    let t := s.run M rs ws
    ∃ n V, V 0 = y ∧ LinkCycle t.faces x n V ∧ BijOn V (Iio n) (vertexLink t.faces x) ∧
      ∃ k : ℤ, 0 < k ∧ ∑ i ∈ Finset.range n, linkAngle t.P x V i = k * (2 * Real.pi) := by
  obtain ⟨n, V, start, c⟩ := d.signs.linkCycle_at inside hy
  exact ⟨n, V, start, c, c.bijOn_of_disjoint d.signs d.pairwiseDisjoint_faceInteriors,
    c.angle_sum d.signs⟩

namespace FaceSigns

variable (s : FaceSigns F P) {w : ι → ℝ} {U : Set (ι → ℝ)}
include s

theorem image_mem_nhds_of_vertex (hx : x ∈ vertices F)
    (inside : basisVertex x ∉ sideRealization (Exposed F))
    (hU : U ∈ 𝓝[realization F] (basisVertex x)) :
    positionMap F P '' U ∈ 𝓝 (positionMap F P (basisVertex x)) := by
  obtain ⟨n, V, c⟩ := s.exists_linkCycle hx inside
  obtain ⟨r, hr, cover⟩ := c.covers_ball s (U := fun _ => positionMap F P '' U) fun i _ => by
    have corner := s.image_mem_nhdsWithin_incident (c.face i)
      (basisVertex_mem_simplex.mpr (by simp)) hU
    rwa [positionMap_basisVertex P hx] at corner
  rw [positionMap_basisVertex P hx, Metric.mem_nhds_iff]
  exact ⟨r, hr, fun q hq => (cover q hq).choose_spec.2⟩

theorem image_mem_nhds_of_interior (hw : w ∈ realization F)
    (inside : w ∉ sideRealization (Exposed F)) (hU : U ∈ 𝓝[realization F] w) :
    positionMap F P '' U ∈ 𝓝 (positionMap F P w) := by
  by_cases vertex : w ∈ range basisVertex
  · obtain ⟨x, rfl⟩ := vertex
    exact s.image_mem_nhds_of_vertex (basisVertex_mem_realization.mp hw) inside hU
  exact s.image_mem_nhds_of_not_vertex hw inside vertex hU

end FaceSigns
end IndexedFaces
end DelaunayDirect.DelaunayCompletion
