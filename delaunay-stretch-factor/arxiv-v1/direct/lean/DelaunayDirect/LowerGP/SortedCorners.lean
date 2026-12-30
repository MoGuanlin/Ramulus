module

public import DelaunayDirect.LowerGP.SortedInjective
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

variable {ι : Type*} {s : ι → Site} {fs : List (Face ι)} {o i : ι}
    {h φ : ℝ} {v : List ℝ} {x : Point}

def boundaryPoints (s : ι → Site) (fs : List (Face ι)) : Set Point :=
  (fun i => (s i).point) '' {i | i ∈ fs.map Face.src}

def boundaryHull (s : ι → Site) (fs : List (Face ι)) : Set Point :=
  convexHull ℝ (boundaryPoints s fs)

theorem finite_boundaryPoints (s : ι → Site) (fs : List (Face ι)) :
    (boundaryPoints s fs).Finite :=
  (fs.map Face.src).finite_toSet.image _

theorem convex_boundaryHull (s : ι → Site) (fs : List (Face ι)) :
    Convex ℝ (boundaryHull s fs) :=
  convex_convexHull ℝ _

theorem isCompact_boundaryHull (s : ι → Site) (fs : List (Face ι)) :
    IsCompact (boundaryHull s fs) :=
  (finite_boundaryPoints s fs).isCompact_convexHull ℝ

theorem mem_boundaryHull (hi : i ∈ fs.map Face.src) : (s i).point ∈ boundaryHull s fs :=
  subset_convexHull ℝ (boundaryPoints s fs) ⟨i, hi, rfl⟩

theorem convex_right_with_segment (a b : Point) :
    Convex ℝ {x | orient a b x ≤ 0 ∧ (orient a b x = 0 → x ∈ segment ℝ a b)} := by
  apply convex_iff_openSegment_subset.mpr
  rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ x hx
  constructor
  · rw [openSegment_eq_image_lineMap] at hx
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hx
    rw [orient_lineMap]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.le) hp)
      (mul_nonpos_of_nonneg_of_nonpos ht.le hq)
  · intro he
    obtain ⟨ep, eq⟩ := (orient_eq_zero_iff_of_mem_openSegment hp hq hx).mp he
    exact (convex_segment a b).openSegment_subset (hp' ep) (hq' eq) hx

namespace RunWalk

variable {T : DirectionRun v φ} (A : RunWalk s h o fs T)

theorem segment_subset_hull :
    segment ℝ (s A.start).point (s A.stop).point ⊆ boundaryHull s fs :=
  segment_subset_convexHull (s := boundaryPoints s fs)
    ⟨A.start, A.vertices_subset A.start_mem, rfl⟩ ⟨A.stop, A.vertices_subset A.stop_mem, rfl⟩

theorem hull_support (hx : x ∈ boundaryHull s fs) :
    orient (s A.start).point (s A.stop).point x ≤ 0 ∧
    (orient (s A.start).point (s A.stop).point x = 0 ↔
      x ∈ segment ℝ (s A.start).point (s A.stop).point) := by
  have hs := (convex_right_with_segment (s A.start).point (s A.stop).point).convexHull_subset_iff
    (s := boundaryPoints s fs)
  obtain ⟨hle, heq⟩ := hs.mpr (by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(A.support hi).1, fun he => A.mem_segment ((A.support hi).2.mp he)⟩) hx
  exact ⟨hle, heq, orient_eq_zero_of_mem_segment⟩

theorem isExtreme_segment :
    IsExtreme ℝ (boundaryHull s fs) (segment ℝ (s A.start).point (s A.stop).point) := by
  refine ⟨A.segment_subset_hull, ?_⟩
  intro p hp q hq x hx hx'
  have h := orient_eq_zero_iff_of_mem_openSegment
    (A.hull_support hp).1 (A.hull_support hq).1 hx'
  exact (A.hull_support hp).2.mp (h.mp (orient_eq_zero_of_mem_segment hx)).1

end RunWalk

end DelaunayDirect.LowerGP
