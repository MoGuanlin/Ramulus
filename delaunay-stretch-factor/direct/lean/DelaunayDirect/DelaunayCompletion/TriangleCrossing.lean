module

public import DelaunayDirect.DelaunayCompletion.TraversalCrossing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Set

variable {A B C p d : Pt}

namespace PositiveTriangle
open IndexedFaces

local notation "T" => convexHull ℝ ({(A), B, C} : Set Pt)
local notation "v" => (![A, B, C] : Fin 3 → Pt)

theorem compact (A B C : Pt) : IsCompact (convexHull ℝ ({A, B, C} : Set Pt)) :=
  (((finite_singleton C).insert B).insert A).isCompact_convexHull ℝ

private theorem range_vertices (A B C : Pt) : range ![A, B, C] = ({A, B, C} : Set Pt) := by
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]

private theorem indices (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by
  revert i j
  decide

variable (pos : 0 < orient A B C)
include pos

theorem interior_nonempty : (interior T).Nonempty :=
  interior_hull_of_orient_ne_zero (by simp) (by simp) (by simp) pos.ne'

theorem turn_pos (i : Fin 3) : 0 < orient (v i) (v (i + 1)) (v (i + 1 + 1)) := by
  fin_cases i
  · exact pos
  · exact (orient_cyclic A B C) ▸ pos
  · exact (orient_cyclic C A B).symm ▸ pos

theorem hull_left (i : Fin 3) : ∀ q ∈ T, 0 ≤ orient (v i) (v (i + 1)) q := by
  suffices T ⊆ {q | 0 ≤ orient (v i) (v (i + 1)) q} from fun _ hq => this hq
  refine convexHull_min ?_ (convex_leftHalfPlane _ _)
  rw [← range_vertices]
  rintro _ ⟨j, rfl⟩
  rcases indices i j with rfl | rfl | rfl
  · exact (orient_eq_zero_of_mem_segment (left_mem_segment ℝ _ _)).ge
  · exact (orient_eq_zero_of_mem_segment (right_mem_segment ℝ _ _)).ge
  · exact (turn_pos pos i).le

theorem interior_left (i : Fin 3) (q : Pt) (hq : q ∈ interior T) :
    0 < orient (v i) (v (i + 1)) q := by
  have ne : edgeFunctional (v i) (v (i + 1)) ≠ 0 := by
    intro eq
    have ht := turn_pos pos i
    simp [orient_eq_edgeFunctional, eq] at ht
  rw [orient_eq_edgeFunctional, sub_pos]
  refine strict_support_inside ne (fun z hz => ?_) hq
  simpa only [orient_eq_edgeFunctional, sub_nonneg] using hull_left pos i z hz

theorem side_subset_frontier (i : Fin 3) : segment ℝ (v i) (v (i + 1)) ⊆ frontier T := by
  have mem (j : Fin 3) : v j ∈ T :=
    subset_convexHull ℝ _ (range_vertices A B C ▸ mem_range_self j)
  intro q hq
  exact ⟨subset_closure ((convex_convexHull ℝ _).segment_subset (mem i) (mem (i + 1)) hq),
    fun hi => (interior_left pos i q hi).ne' (orient_eq_zero_of_mem_segment hq)⟩

theorem mem_frontier_iff {q : Pt} :
    q ∈ frontier T ↔ ∃ i : Fin 3, q ∈ segment ℝ (v i) (v (i + 1)) := by
  refine ⟨fun hq => ?_, fun ⟨i, hi⟩ => side_subset_frontier pos i hi⟩
  have cv := convex_convexHull ℝ ({A, B, C} : Set Pt)
  obtain ⟨S, face, proper, hit⟩ := exists_proper_exposed_of_mem_frontier cv
    (compact A B C).isClosed (interior_nonempty pos) hq
  have miss : ∃ j : Fin 3, v j ∉ S := by
    by_contra! all
    apply proper
    refine Subset.antisymm face.subset (convexHull_min ?_ (face.convex cv))
    rw [← range_vertices]
    exact range_subset_iff.mpr all
  obtain ⟨j, hj⟩ := miss
  rw [exposed_eq_convexHull_inter face, ← range_vertices] at hit
  refine ⟨j + 1, ?_⟩
  rw [← convexHull_pair]
  refine convexHull_mono ?_ hit
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  rcases indices j i with rfl | rfl | rfl
  · exact (hj hi).elim
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)

theorem half_open_miss_next {t : ℝ} (ht : t ∈ Ico 0 1) :
    AffineMap.lineMap A B t ∉ segment ℝ B C := by
  intro hit
  have ab := lineMap_mem_segment ℝ A B (show t ∈ Icc 0 1 from ⟨ht.1, ht.2.le⟩)
  have eq := orient_resolve A B C (AffineMap.lineMap A B t)
  rw [orient_eq_zero_of_mem_segment ab, orient_eq_zero_of_mem_segment hit, zero_smul,
    zero_smul, add_zero, smul_eq_zero, or_iff_right pos.ne', sub_eq_zero] at eq
  exact ht.2.ne ((AffineMap.lineMap_eq_right_iff.mp eq.symm).resolve_left
    (ne_of_orient_ne_zero pos.ne'))

theorem traversal :
    BijOn (stepPoint v) (univ ×ˢ Ico 0 1) (frontier T) := by
  have mem (i : Fin 3) {t : ℝ} (ht : t ∈ Ico 0 1) :
      stepPoint v (i, t) ∈ segment ℝ (v i) (v (i + 1)) :=
    lineMap_mem_segment ℝ _ _ ⟨ht.1, ht.2.le⟩
  have separate (i : Fin 3) {t u : ℝ} (ht : t ∈ Ico 0 1) (hu : u ∈ Ico 0 1) :
      stepPoint v (i, t) ≠ stepPoint v (i + 1, u) := by
    intro eq
    have hit := mem (i + 1) hu
    rw [← eq] at hit
    exact half_open_miss_next (turn_pos pos i) ht hit
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, t⟩ ⟨_, ht⟩
    exact side_subset_frontier pos i (mem i ht)
  · rintro ⟨i, t⟩ ⟨_, ht⟩ ⟨j, u⟩ ⟨_, hu⟩ eq
    have order : ∀ i j : Fin 3, i = j ∨ j = i + 1 ∨ i = j + 1 := by decide
    rcases order i j with rfl | rfl | rfl
    · exact Prod.ext rfl (AffineMap.lineMap_injective ℝ
        (ne_of_orient_ne_zero (turn_pos pos i).ne') eq)
    · exact (separate i ht hu eq).elim
    · exact (separate j hu ht eq.symm).elim
  · intro q hq
    obtain ⟨i, hit⟩ := (mem_frontier_iff pos).mp hq
    rw [segment_eq_image_lineMap] at hit
    obtain ⟨t, ⟨lo, hi⟩, rfl⟩ := hit
    rcases hi.eq_or_lt with rfl | lt
    · exact ⟨(i + 1, 0), ⟨mem_univ _, le_rfl, zero_lt_one⟩, by simp [stepPoint]⟩
    · exact ⟨(i, t), ⟨mem_univ _, lo, lt⟩, rfl⟩

theorem transverseTraversal (ab : TransverseSide p d A B) (bc : TransverseSide p d B C)
    (ca : TransverseSide p d C A) :
    TransverseTraversal Finset.univ v (fun i => v (i + 1)) T p d := by
  refine ⟨fun i _ => ?_, fun i _ => interior_left pos i, ?_⟩
  · fin_cases i
    exacts [ab, bc, ca]
  · rw [Finset.coe_univ]
    exact traversal pos

end PositiveTriangle

namespace IndexedFaces

theorem triangleCrossing_eq_indicator (pos : 0 < orient A B C)
    (ab : TransverseSide p d A B) (bc : TransverseSide p d B C) (ca : TransverseSide p d C A) :
    triangleCrossing p d A B C =
      (interior (convexHull ℝ ({A, B, C} : Set Pt))).indicator (fun _ => 1) p := by
  have c := PositiveTriangle.transverseTraversal pos ab bc ca
  have ne : d ≠ 0 := by
    rintro rfl
    exact ab.transverse (by simp [det₂, x, y])
  have hits := c.ray_intersections (convex_convexHull ℝ _) (PositiveTriangle.compact A B C)
    (PositiveTriangle.interior_nonempty pos) ne
  have count := c.sum_rayCrossings hits
  rw [Fin.sum_univ_three] at count
  exact count

variable {ι : Type*} {F : Finset (ι × ι × ι)} {P : ι → Pt} {f : ι × ι × ι}

def faceRegion (P : ι → Pt) (f : ι × ι × ι) : Set Pt :=
  convexHull ℝ ({P f.1, P f.2.1, P f.2.2} : Set Pt)

variable [DecidableEq ι]

theorem positionMap_image_face (P : ι → Pt) (hf : f ∈ F) :
    positionMap F P '' simplex (corners f) = faceRegion P f := by
  rw [positionMap_image_simplex P (corners_subset_vertices hf)]
  simp only [corners, Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
    image_singleton, faceRegion]

theorem FaceSigns.face_crossing (signs : FaceSigns F P) (ray : TransverseRay F P p d)
    (hf : f ∈ F) :
    triangleCrossing p d (P f.1) (P f.2.1) (P f.2.2) =
      (interior (faceRegion P f)).indicator (fun _ => 1) p := by
  obtain ⟨ab, bc, ca⟩ := ray.face (a := f.1) (b := f.2.1) (z := f.2.2) hf
  exact triangleCrossing_eq_indicator (signs.positive f hf) ab bc ca

theorem OffEdges.mem_faceRegion_iff (off : OffEdges F P p) (signs : FaceSigns F P)
    (hf : f ∈ F) : p ∈ faceRegion P f ↔ p ∈ interior (faceRegion P f) := by
  refine ⟨fun hp => (mem_interior_iff_notMem_frontier hp).mpr ?_, fun hp => interior_subset hp⟩
  intro hit
  have inc : Incident F f.1 f.2.1 f.2.2 := Or.inl hf
  obtain ⟨i, hi⟩ := (PositiveTriangle.mem_frontier_iff (signs.positive f hf)).mp hit
  fin_cases i
  · exact off _ inc.mem_directedSides hi
  · exact off _ inc.rotate.mem_directedSides hi
  · exact off _ inc.rotate.rotate.mem_directedSides hi

namespace SortedDisk

variable {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  (disk : SortedDisk F P b M h β s rs ws)
  (off : OffEdges (s.run M rs ws).faces (s.run M rs ws).P p)
include disk off

theorem sum_faceIndicators :
    let t := s.run M rs ws
    let H := convexHull ℝ (range (t.P ∘ t.V))
    ∑ f ∈ t.faces, (interior (faceRegion t.P f)).indicator (fun _ => (1 : ℤ)) p =
      (interior H).indicator (fun _ => 1) p := by
  obtain ⟨d, ray⟩ := disk.signs.exists_transverseRay off
  refine Eq.trans ?_ (disk.sum_triangleCrossings ray)
  exact Finset.sum_congr rfl fun _ hf => (disk.signs.face_crossing ray hf).symm

theorem face_count :
    let t := s.run M rs ws
    let H := convexHull ℝ (range (t.P ∘ t.V))
    (p ∈ interior H → ∃! f, f ∈ t.faces ∧ p ∈ faceRegion t.P f) ∧
    (p ∉ interior H → ∀ f ∈ t.faces, p ∉ faceRegion t.P f) := by
  classical
  intro t H
  have count : ((t.faces.filter fun f => p ∈ faceRegion t.P f).card : ℤ) =
      (interior H).indicator (fun _ => 1) p := by
    rw [Finset.natCast_card_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) (disk.sum_faceIndicators off)
    intro f hf
    rw [indicator_apply]
    exact if_congr (off.mem_faceRegion_iff disk.signs hf) rfl rfl
  constructor
  · intro inside
    rw [indicator_of_mem inside, Nat.cast_eq_one, Finset.card_eq_one_iff_existsUnique] at count
    simpa only [Finset.mem_filter] using count
  · intro outside f hf hp
    rw [indicator_of_notMem outside, Nat.cast_eq_zero] at count
    exact (Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hp⟩⟩).ne' count

end SortedDisk
end IndexedFaces
end DelaunayDirect.DelaunayCompletion
