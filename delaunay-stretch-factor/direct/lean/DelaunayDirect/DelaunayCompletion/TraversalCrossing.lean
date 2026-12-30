module

public import DelaunayDirect.DelaunayCompletion.ConvexRay
public import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Int.Interval

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Set

structure TransverseTraversal {κ : Type*} (S : Finset κ) (A B : κ → Pt)
    (H : Set Pt) (p d : Pt) : Prop where
  side : ∀ i ∈ S, TransverseSide p d (A i) (B i)
  left : ∀ i ∈ S, ∀ q ∈ interior H, 0 < orient (A i) (B i) q
  turn : BijOn (fun z : κ × ℝ => AffineMap.lineMap (A z.1) (B z.1) z.2)
    ((S : Set κ) ×ˢ Ico 0 1) (frontier H)

variable {H : Set Pt} {p d : Pt}

namespace TransverseTraversal

variable {κ : Type*} {S : Finset κ} {A B : κ → Pt} {i j : κ} {t : ℝ}
  (c : TransverseTraversal S A B H p d)
include c

theorem segment_subset_frontier (hi : i ∈ S) : segment ℝ (A i) (B i) ⊆ frontier H := by
  refine segment_subset_closure_openSegment.trans (closure_minimal ?_ isClosed_frontier)
  rw [openSegment_eq_image_lineMap]
  rintro _ ⟨u, hu, rfl⟩
  exact c.turn.mapsTo (x := (i, u)) ⟨hi, Ioo_subset_Ico_self hu⟩

theorem mem_frontier_iff {q : Pt} : q ∈ frontier H ↔ ∃ i ∈ S, q ∈ segment ℝ (A i) (B i) := by
  refine ⟨fun hq => ?_, fun ⟨_, hi, hit⟩ => c.segment_subset_frontier hi hit⟩
  obtain ⟨⟨i, u⟩, ⟨hi, hu⟩, rfl⟩ := c.turn.surjOn hq
  exact ⟨i, hi, lineMap_mem_segment ℝ _ _ ⟨hu.1, hu.2.le⟩⟩

theorem ray_intersections (cv : Convex ℝ H) (compact : IsCompact H)
    (inside : (interior H).Nonempty) (hd : d ≠ 0) : RayIntersections H p d := by
  refine transverse_ray_intersections cv compact inside hd ?_
  intro q hq
  obtain ⟨i, hi, hit⟩ := c.mem_frontier_iff.mp hq
  have sub := (c.segment_subset_frontier hi).trans compact.isClosed.frontier_subset
  exact ⟨A i, B i, sub (left_mem_segment ℝ _ _), sub (right_mem_segment ℝ _ _),
    c.side i hi, hit⟩

theorem side_unique (hi : i ∈ S) (hit : t • d + p ∈ segment ℝ (A i) (B i))
    (hj : j ∈ S) (hit' : t • d + p ∈ segment ℝ (A j) (B j)) : i = j := by
  obtain ⟨u, ⟨hu, eu⟩, _⟩ := (c.side i hi).step_param hit
  obtain ⟨v, ⟨hv, ev⟩, _⟩ := (c.side j hj).step_param hit'
  have same : (i, u) = (j, v) := c.turn.injOn ⟨hi, Ioo_subset_Ico_self hu⟩
    ⟨hj, Ioo_subset_Ico_self hv⟩ (eu.trans ev.symm)
  exact (Prod.mk.inj same).1

theorem signed_side {sign : ℤ} (h : SignedRayHit H p d t sign) :
    ∃ i ∈ S, t • d + p ∈ segment ℝ (A i) (B i) ∧ rayCrossing p d (A i) (B i) = sign := by
  obtain ⟨i, hi, hit⟩ := c.mem_frontier_iff.mp h.mem
  exact ⟨i, hi, hit, h.crossing hit (c.left i hi)⟩

theorem sum_rayCrossings (hits : RayIntersections H p d) :
    ∑ i ∈ S, rayCrossing p d (A i) (B i) = (interior H).indicator (fun _ => 1) p := by
  classical
  cases hits with
  | miss outside none =>
    rw [indicator_of_notMem (show p ∉ interior H from fun hp => outside (interior_subset hp))]
    refine Finset.sum_eq_zero fun i hi => rayCrossing_of_miss ?_
    rintro ⟨t, ht, hit⟩
    exact none t ht (c.segment_subset_frontier hi hit)
  | exit inside outgoing only =>
    obtain ⟨i, hi, exit, sign⟩ := c.signed_side outgoing
    rw [indicator_of_mem inside, Finset.sum_eq_single_of_mem i hi, sign]
    intro j hj ne
    apply rayCrossing_of_miss
    rintro ⟨t, ht, hit⟩
    rw [only t ht (c.segment_subset_frontier hj hit)] at hit
    exact ne (c.side_unique hj hit hi exit)
  | entryExit outside lt incoming outgoing only =>
    obtain ⟨i, hi, entry, neg⟩ := c.signed_side incoming
    obtain ⟨j, hj, exit, pos⟩ := c.signed_side outgoing
    have ne : i ≠ j := by
      rintro rfl
      exact lt.ne ((c.side i hi).param_unique entry exit)
    have sub : ({i, j} : Finset κ) ⊆ S :=
      Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    rw [indicator_of_notMem (show p ∉ interior H from fun hp => outside (interior_subset hp)),
      ← Finset.sum_subset sub, Finset.sum_pair ne, neg, pos, neg_add_cancel]
    intro k hk out
    apply rayCrossing_of_miss
    rintro ⟨t, ht, hit⟩
    apply out
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases only t ht (c.segment_subset_frontier hk hit) with eq | eq
    · rw [eq] at hit
      exact Or.inl (c.side_unique hk hit hi entry)
    · rw [eq] at hit
      exact Or.inr (c.side_unique hk hit hj exit)

end TransverseTraversal

namespace IndexedFaces

variable {M : ℕ}

theorem sum_rayCrossings_period {v : ℤ → Pt} {r : ℤ} (hits : RayIntersections H p d)
    (side : ∀ k, TransverseSide p d (v k) (v (k + 1)))
    (left : ∀ k, ∀ q ∈ interior H, 0 < orient (v k) (v (k + 1)) q)
    (turn : BijOn (stepPoint v) (Ico r (r + M) ×ˢ Ico 0 1) (frontier H)) :
    ∑ i ∈ Finset.range M, rayCrossing p d (v (r + i)) (v (r + i + 1)) =
      (interior H).indicator (fun _ => 1) p := by
  have c : TransverseTraversal (Finset.Ico r (r + M)) v (fun k => v (k + 1)) H p d := by
    refine ⟨fun k _ => side k, fun k _ => left k, ?_⟩
    rw [Finset.coe_Ico]
    exact turn
  have count := c.sum_rayCrossings hits
  rw [Int.Ico_eq_finset_map, add_sub_cancel_left, Int.toNat_natCast, Finset.sum_map] at count
  exact count

namespace SortedDisk

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt}
  {b : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  (disk : SortedDisk F P b M h β s rs ws)
  (ray : TransverseRay (s.run M rs ws).faces (s.run M rs ws).P p d)
include disk ray

theorem sum_triangleCrossings :
    let t := s.run M rs ws
    let H := convexHull ℝ (range (t.P ∘ t.V))
    ∑ f ∈ t.faces, triangleCrossing p d (t.P f.1) (t.P f.2.1) (t.P f.2.2) =
      (interior H).indicator (fun _ => 1) p := by
  intro t H
  obtain ⟨hits, left, r, _, turn⟩ := disk.ray_intersections ray
  have count := sum_rayCrossings_period (v := t.P ∘ t.V) (M := M) (r := r) hits
    (fun k => ray.exposed (disk.disk.boundary.exposed k)) left turn
  exact (disk.disk.boundary.sum_rayCrossings disk.signs p d r).symm.trans count

theorem sum_rayCrossings (r : ℤ) :
    let t := s.run M rs ws
    let v := t.P ∘ t.V
    let H := convexHull ℝ (range v)
    ∑ i ∈ Finset.range M, rayCrossing p d (v (r + i)) (v (r + i + 1)) =
      (interior H).indicator (fun _ => 1) p :=
  (disk.disk.boundary.sum_rayCrossings disk.signs p d r).trans (disk.sum_triangleCrossings ray)

end SortedDisk
end IndexedFaces
end DelaunayDirect.DelaunayCompletion
