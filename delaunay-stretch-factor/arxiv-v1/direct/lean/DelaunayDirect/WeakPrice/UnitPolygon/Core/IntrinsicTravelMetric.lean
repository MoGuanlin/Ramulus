module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelPath

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y z : P.vertices → ℝ} {u v : P.faces} {p : P.dual.Walk u v}
  {n : ℕ} {q : Fin (n + 2) → P.vertices → ℝ} {l : ℝ}

def FacewiseSteps (q : Fin (n + 2) → P.vertices → ℝ) : Prop :=
  ∀ i : Fin (n + 1), ∃ f : P.faces, q i.castSucc ∈ P.simplex f.val ∧ q i.succ ∈ P.simplex f.val

theorem Facewise.facewiseSteps {a : Fin (p.darts.length + 2) → P.vertices → ℝ}
    (ha : Facewise p a) : FacewiseSteps a :=
  fun i => ⟨p.getVert i.val, ha i⟩

theorem FacewiseSteps.range_segmentPath_subset (hq : FacewiseSteps q) :
    Set.range (segmentPath q) ⊆ P.realization := by
  rw [range_segmentPath]
  refine Set.iUnion_subset fun i => ?_
  obtain ⟨f, ha, hb⟩ := hq i
  exact ((P.convex_simplex _).segment_subset ha hb).trans (face_subset_realization f)

def facewiseLengths (X : P.vertices → Point) (x y : P.vertices → ℝ) : Set ℝ :=
  {l | ∃ (n : ℕ) (q : Fin (n + 2) → P.vertices → ℝ), q 0 = x ∧
    q (Fin.last (n + 1)) = y ∧ FacewiseSteps q ∧ developedLength X q = l}

def intrinsicDist (X : P.vertices → Point) (x y : P.vertices → ℝ) : ℝ :=
  sInf (facewiseLengths X x y)

theorem nonneg_of_mem_facewiseLengths (hl : l ∈ facewiseLengths X x y) : 0 ≤ l := by
  obtain ⟨_, a, _, _, _, rfl⟩ := hl
  exact developedLength_nonneg X a

theorem intrinsicDist_nonneg (X : P.vertices → Point) (x y : P.vertices → ℝ) :
    0 ≤ intrinsicDist X x y :=
  Real.sInf_nonneg fun _ => nonneg_of_mem_facewiseLengths

theorem ofReal_mem_developedPathLengths (hl : l ∈ facewiseLengths X x y) :
    ENNReal.ofReal l ∈ developedPathLengths X x y := by
  obtain ⟨_, a, rfl, rfl, ha, rfl⟩ := hl
  exact ⟨segmentPath a, ha.range_segmentPath_subset, developedPathLength_segmentPath X a⟩

theorem walkMinLength_mem_facewiseLengths (X : P.vertices → Point) (p : P.dual.Walk u v)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) :
    walkMinLength X p x y ∈ facewiseLengths X x y := by
  obtain ⟨w, _, ha, he, _⟩ := exists_minimizing_hingeChoices X p hx hy
  exact ⟨_, withEndpoints x w y, withEndpoints_zero .., withEndpoints_last ..,
    ha.facewiseSteps, he⟩

theorem isLeast_facewiseLengths_of_isPath (X : P.vertices → Point) (hp : p.IsPath)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) :
    IsLeast (facewiseLengths X x y) (walkMinLength X p x y) :=
  ⟨walkMinLength_mem_facewiseLengths X p hx hy, fun _ hl =>
    (ENNReal.ofReal_le_ofReal_iff (nonneg_of_mem_facewiseLengths hl)).mp
      ((isLeast_developedPathLengths X hp hx hy).2 (ofReal_mem_developedPathLengths hl))⟩

theorem intrinsicDist_eq_walkMinLength (X : P.vertices → Point) (hp : p.IsPath)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) :
    intrinsicDist X x y = walkMinLength X p x y :=
  (isLeast_facewiseLengths_of_isPath X hp hx hy).csInf_eq

theorem exists_dual_path_of_mem_realization (hx : x ∈ P.realization) (hy : y ∈ P.realization) :
    ∃ (u v : P.faces) (p : P.dual.Walk u v), p.IsPath ∧
      x ∈ P.simplex u.val ∧ y ∈ P.simplex v.val := by
  obtain ⟨u, hu⟩ := mem_realization.mp hx
  obtain ⟨v, hv⟩ := mem_realization.mp hy
  obtain ⟨p, hp⟩ := (existsUnique_dual_path u v).exists
  exact ⟨u, v, p, hp, hu, hv⟩

theorem isLeast_facewiseLengths (X : P.vertices → Point)
    (hx : x ∈ P.realization) (hy : y ∈ P.realization) :
    IsLeast (facewiseLengths X x y) (intrinsicDist X x y) := by
  obtain ⟨_, _, _, hp, hu, hv⟩ := exists_dual_path_of_mem_realization hx hy
  rw [intrinsicDist_eq_walkMinLength X hp hu hv]
  exact isLeast_facewiseLengths_of_isPath X hp hu hv

theorem exists_minimizing_facewise (X : P.vertices → Point)
    (hx : x ∈ P.realization) (hy : y ∈ P.realization) :
    ∃ (u v : P.faces) (p : P.dual.Walk u v) (a : Fin (p.darts.length + 2) → P.vertices → ℝ),
      p.IsPath ∧ Facewise p a ∧ a 0 = x ∧ a (Fin.last (p.darts.length + 1)) = y ∧
        developedLength X a = intrinsicDist X x y := by
  obtain ⟨u, v, p, hp, hu, hv⟩ := exists_dual_path_of_mem_realization hx hy
  obtain ⟨w, _, ha, he, _⟩ := exists_minimizing_hingeChoices X p hu hv
  exact ⟨u, v, p, withEndpoints x w y, hp, ha, withEndpoints_zero .., withEndpoints_last ..,
    he.trans (intrinsicDist_eq_walkMinLength X hp hu hv).symm⟩

theorem isLeast_ofReal_intrinsicDist (X : P.vertices → Point)
    (hx : x ∈ P.realization) (hy : y ∈ P.realization) :
    IsLeast (developedPathLengths X x y) (ENNReal.ofReal (intrinsicDist X x y)) := by
  obtain ⟨_, _, _, hp, hu, hv⟩ := exists_dual_path_of_mem_realization hx hy
  rw [intrinsicDist_eq_walkMinLength X hp hu hv]
  exact isLeast_developedPathLengths X hp hu hv

theorem sInf_developedPathLengths (X : P.vertices → Point)
    (hx : x ∈ P.realization) (hy : y ∈ P.realization) :
    sInf (developedPathLengths X x y) = ENNReal.ofReal (intrinsicDist X x y) :=
  (isLeast_ofReal_intrinsicDist X hx hy).csInf_eq

theorem intrinsicDist_le_developedPathLength (X : P.vertices → Point)
    (γ : Path x y) (hγ : Set.range γ ⊆ P.realization) :
    ENNReal.ofReal (intrinsicDist X x y) ≤ developedPathLength X γ :=
  (isLeast_ofReal_intrinsicDist X (hγ ⟨0, γ.source⟩) (hγ ⟨1, γ.target⟩)).2 ⟨γ, hγ, rfl⟩

theorem dist_develop_le_intrinsicDist (X : P.vertices → Point)
    (hx : x ∈ P.realization) (hy : y ∈ P.realization) :
    dist (P.develop X x) (P.develop X y) ≤ intrinsicDist X x y := by
  obtain ⟨_, a, rfl, rfl, _, he⟩ := (isLeast_facewiseLengths X hx hy).1
  exact (dist_develop_le_developedLength X a).trans_eq he

theorem intrinsicDist_eq_dist_of_straight_lift (γ : Path x y)
    (hγ : Set.range γ ⊆ P.realization)
    (he : γ.map (P.develop X).continuous = Path.segment (P.develop X x) (P.develop X y)) :
    intrinsicDist X x y = dist (P.develop X x) (P.develop X y) := by
  refine le_antisymm ?_ (dist_develop_le_intrinsicDist X (hγ ⟨0, γ.source⟩) (hγ ⟨1, γ.target⟩))
  have h := intrinsicDist_le_developedPathLength X γ hγ
  rwa [developedPathLength, he, length_segment_eq_edist, edist_dist,
    ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h

theorem intrinsicDist_eq_dist_of_mem_face (X : P.vertices → Point)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex u.val) :
    intrinsicDist X x y = dist (P.develop X x) (P.develop X y) := by
  rw [intrinsicDist_eq_walkMinLength X .nil hx hy, walkMinLength_nil]

theorem intrinsicDist_self (X : P.vertices → Point) (hx : x ∈ P.realization) :
    intrinsicDist X x x = 0 := by
  obtain ⟨_, hu⟩ := mem_realization.mp hx
  rw [intrinsicDist_eq_dist_of_mem_face X hu hu, dist_self]

theorem developedPathLengths_comm (X : P.vertices → Point) (x y : P.vertices → ℝ) :
    developedPathLengths X x y = developedPathLengths X y x := by
  ext
  constructor <;> rintro ⟨γ, hγ, rfl⟩ <;>
    exact ⟨γ.symm, γ.symm_range.subset.trans hγ, developedPathLength_symm X γ⟩

theorem intrinsicDist_comm (X : P.vertices → Point)
    (hx : x ∈ P.realization) (hy : y ∈ P.realization) :
    intrinsicDist X x y = intrinsicDist X y x := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (intrinsicDist_nonneg ..) (intrinsicDist_nonneg ..),
    ← sInf_developedPathLengths X hx hy, ← sInf_developedPathLengths X hy hx,
    developedPathLengths_comm X x y]

theorem intrinsicDist_triangle (X : P.vertices → Point)
    (hx : x ∈ P.realization) (hy : y ∈ P.realization) (hz : z ∈ P.realization) :
    intrinsicDist X x z ≤ intrinsicDist X x y + intrinsicDist X y z := by
  obtain ⟨γ, hγ, he⟩ := (isLeast_ofReal_intrinsicDist X hx hy).1
  obtain ⟨η, hη, hf⟩ := (isLeast_ofReal_intrinsicDist X hy hz).1
  have h := intrinsicDist_le_developedPathLength X (γ.trans η)
    (by rw [Path.trans_range]; exact Set.union_subset hγ hη)
  have hxy := intrinsicDist_nonneg X x y
  have hyz := intrinsicDist_nonneg X y z
  rw [developedPathLength_trans, he, hf, ← ENNReal.ofReal_add hxy hyz] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hxy hyz)).mp h

theorem intrinsicDist_eq_zero_iff (hX : P.Nondegenerate X)
    (hx : x ∈ P.realization) (hy : y ∈ P.realization) :
    intrinsicDist X x y = 0 ↔ x = y := by
  obtain ⟨_, _, _, hp, hu, hv⟩ := exists_dual_path_of_mem_realization hx hy
  rw [intrinsicDist_eq_walkMinLength X hp hu hv, walkMinLength_eq_zero_iff hX hp hu hv]

theorem intrinsicDist_pos_iff (hX : P.Nondegenerate X)
    (hx : x ∈ P.realization) (hy : y ∈ P.realization) :
    0 < intrinsicDist X x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (intrinsicDist_nonneg ..), ne_comm,
    Ne, intrinsicDist_eq_zero_iff hX hx hy]

@[instance_reducible]
def intrinsicPseudoMetricSpace (X : P.vertices → Point) : PseudoMetricSpace P.realization where
  dist a b := intrinsicDist X a.val b.val
  dist_self a := intrinsicDist_self X a.property
  dist_comm a b := intrinsicDist_comm X a.property b.property
  dist_triangle a b c := intrinsicDist_triangle X a.property b.property c.property

@[instance_reducible]
def intrinsicMetricSpace (hX : P.Nondegenerate X) : MetricSpace P.realization where
  toPseudoMetricSpace := intrinsicPseudoMetricSpace X
  eq_of_dist_eq_zero {a b} h :=
    Subtype.ext ((intrinsicDist_eq_zero_iff hX a.property b.property).mp h)

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
