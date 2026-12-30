module

public import DelaunayDirect.EdgeReading.VertexSector
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.Ordered

@[expose] public section

noncomputable section

namespace DelaunayDirect

open AffineMap Set
open scoped EuclideanSpace

namespace EdgeReading

variable {V A B X Y Z : Point}

def triangleHeight (V A B : Point) : Point →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Point 1 - (side A B V)⁻¹ • sideMap A B

theorem triangleHeight_apply (V A B X : Point) :
    triangleHeight V A B X = 1 - side A B X / side A B V := by
  rw [div_eq_inv_mul]
  rfl

theorem triangleHeight_vertex (hne : side A B V ≠ 0) : triangleHeight V A B V = 0 := by
  rw [triangleHeight_apply, div_self hne, sub_self]

theorem triangleHeight_of_mem_base (V : Point) (hz : Z ∈ segment ℝ A B) :
    triangleHeight V A B Z = 1 := by
  rw [triangleHeight_apply, side_eq_zero_of_wbtw (mem_segment_iff_wbtw.mp hz), zero_div, sub_zero]

theorem triangleHeight_lineMap (hne : side A B V ≠ 0) (hz : Z ∈ segment ℝ A B) (r : ℝ) :
    triangleHeight V A B (lineMap V Z r) = r := by
  rw [apply_lineMap, triangleHeight_vertex hne, triangleHeight_of_mem_base V hz,
    lineMap_apply_ring, mul_zero, mul_one, zero_add]

theorem isOpenMap_triangleHeight (hne : side A B V ≠ 0) : IsOpenMap (triangleHeight V A B) := by
  apply AffineMap.isOpenMap_linear_iff.mp
  apply LinearMap.isOpenMap_of_finiteDimensional
  exact (triangleHeight V A B).linear_surjective_iff.mpr fun r =>
    ⟨_, triangleHeight_lineMap hne (left_mem_segment ..) r⟩

theorem mem_triangle_iff_exists_base :
    X ∈ convexHull ℝ ({V, A, B} : Set Point) ↔ ∃ Z ∈ segment ℝ A B, Wbtw ℝ V X Z := by
  rw [← convexJoin_singleton_segment, convexJoin_singleton_left, mem_iUnion₂]
  simp only [exists_prop, mem_segment_iff_wbtw]

theorem triangleHeight_mem_Icc (hne : side A B V ≠ 0)
    (hx : X ∈ convexHull ℝ ({V, A, B} : Set Point)) :
    triangleHeight V A B X ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨Z, hz, r, hr, rfl⟩ := mem_triangle_iff_exists_base.mp hx
  rwa [triangleHeight_lineMap hne hz]

theorem triangleHeight_eq_one_iff (hne : side A B V ≠ 0)
    (hx : X ∈ convexHull ℝ ({V, A, B} : Set Point)) :
    triangleHeight V A B X = 1 ↔ X ∈ segment ℝ A B := by
  refine ⟨fun he => ?_, triangleHeight_of_mem_base V⟩
  obtain ⟨Z, hz, r, -, rfl⟩ := mem_triangle_iff_exists_base.mp hx
  rw [triangleHeight_lineMap hne hz] at he
  rwa [he, lineMap_apply_one]

theorem triangleHeight_mem_Ioo (hne : side A B V ≠ 0)
    (hx : X ∈ interior (convexHull ℝ ({V, A, B} : Set Point))) :
    triangleHeight V A B X ∈ Ioo (0 : ℝ) 1 := by
  rw [← interior_Icc]
  exact (isOpenMap_triangleHeight hne).mapsTo_interior
    (fun _ h => triangleHeight_mem_Icc hne h) hx

theorem notMem_incident_sides_of_mem_openSector (hne : side A B V ≠ 0)
    (hx : X ∈ openSector V A B) : X ∉ segment ℝ V A ∪ segment ℝ V B := by
  obtain ⟨hb, ha⟩ := (mem_openSector_iff_side hne).mp hx
  rintro (h | h)
  · simp [side_eq_zero_of_wbtw (mem_segment_iff_wbtw.mp h)] at ha
  · simp [side_eq_zero_of_wbtw (mem_segment_iff_wbtw.mp h)] at hb

theorem mem_triangle_sdiff_iff (hne : side A B V ≠ 0) :
    X ∈ convexHull ℝ ({V, A, B} : Set Point) \ (segment ℝ V A ∪ segment ℝ V B) ↔
      X ∈ openSector V A B ∧ triangleHeight V A B X ≤ 1 := by
  constructor
  · rintro ⟨hx, hoff⟩
    refine ⟨?_, (triangleHeight_mem_Icc hne hx).2⟩
    obtain ⟨Z, hz, h⟩ := mem_triangle_iff_exists_base.mp hx
    have ho : Z ∈ openSegment ℝ A B := mem_openSegment_of_ne_left_right
      (by rintro rfl; exact hoff (Or.inl h.mem_segment))
      (by rintro rfl; exact hoff (Or.inr h.mem_segment)) hz
    obtain ⟨r, hr, rfl⟩ := h
    rcases hr.1.eq_or_lt with he | hpos
    · rw [← he, lineMap_apply_zero] at hoff
      exact (hoff (Or.inl (left_mem_segment ..))).elim
    exact ⟨Z, ho, r, hpos, rfl⟩
  · rintro ⟨hx, hle⟩
    refine ⟨?_, notMem_incident_sides_of_mem_openSector hne hx⟩
    obtain ⟨Z, hz, r, hr, rfl⟩ := hx
    have h := openSegment_subset_segment _ _ _ hz
    rw [triangleHeight_lineMap hne h] at hle
    exact mem_triangle_iff_exists_base.mpr ⟨Z, h, r, ⟨hr.le, hle⟩, rfl⟩

theorem mem_interior_triangle_iff (hne : side A B V ≠ 0) :
    X ∈ interior (convexHull ℝ ({V, A, B} : Set Point)) ↔
      X ∈ openSector V A B ∧ triangleHeight V A B X < 1 := by
  constructor
  · intro hx
    refine ⟨(mem_openSector_iff_side hne).mpr ?_, (triangleHeight_mem_Ioo hne hx).2⟩
    have ha : side V B A ≠ 0 := by
      rw [← side_cycle, side_swap]
      exact neg_ne_zero.mpr hne
    have hb : side V A B ≠ 0 := by rwa [← side_cycle]
    have h₁ := (triangleHeight_mem_Ioo ha (X := X) (by rwa [Set.insert_comm])).2
    have h₂ := (triangleHeight_mem_Ioo hb (X := X) (by rwa [Set.insert_comm, Set.pair_comm B A])).2
    rw [triangleHeight_apply, sub_lt_self_iff] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · have ho : IsOpen (openSector V A B ∩ {Y | triangleHeight V A B Y < 1}) :=
      (isOpen_openSector hne).inter
        (isOpen_lt (triangleHeight V A B).continuous_of_finiteDimensional continuous_const)
    intro hx
    refine interior_maximal ?_ ho hx
    rintro Y ⟨hy, hlt⟩
    exact ((mem_triangle_sdiff_iff hne).mpr ⟨hy, le_of_lt hlt⟩).1

theorem frontier_triangle_eq (hne : side A B V ≠ 0) :
    frontier (convexHull ℝ ({V, A, B} : Set Point)) =
      (segment ℝ V A ∪ segment ℝ V B) ∪ segment ℝ A B := by
  have hfin : ({V, A, B} : Set Point).Finite := by simp
  rw [(hfin.isClosed_convexHull ℝ).frontier_eq]
  ext X
  rw [mem_sdiff, mem_interior_triangle_iff hne, mem_union]
  constructor
  · rintro ⟨hx, hn⟩
    refine or_iff_not_imp_left.mpr fun hoff => ?_
    obtain ⟨hs, hle⟩ := (mem_triangle_sdiff_iff hne).mp ⟨hx, hoff⟩
    exact (triangleHeight_eq_one_iff hne hx).mp
      (hle.eq_or_lt.resolve_right fun hlt => hn ⟨hs, hlt⟩)
  · rintro (hi | hb)
    · refine ⟨?_, fun h => notMem_incident_sides_of_mem_openSector hne h.1 hi⟩
      rcases hi with h | h
      · exact segment_subset_convexHull (by simp) (by simp) h
      · exact segment_subset_convexHull (by simp) (by simp) h
    · exact ⟨segment_subset_convexHull (by simp) (by simp) hb,
        fun h => h.2.ne (triangleHeight_of_mem_base V hb)⟩

end EdgeReading

end DelaunayDirect
