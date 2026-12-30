module

public import DelaunayDirect.DelaunayCompletion.RayCrossing
public import DelaunayDirect.DelaunayCompletion.StraightSubdivision
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Set

variable {H : Set Pt} {p d A B : Pt} {a b t : ℝ}

theorem openSegment_subset_projected_interior (cv : Convex ℝ H)
    (inside : (interior H).Nonempty) (hA : A ∈ H) (hB : B ∈ H)
    (f : Pt →L[ℝ] ℝ) (ne : f A ≠ f B) :
    openSegment ℝ (f A) (f B) ⊆ f '' interior H := by
  have lim {z : Pt} (hz : z ∈ H) : f z ∈ closure (f '' interior H) := by
    apply mem_closure_image f.continuous.continuousAt
    rw [cv.closure_interior_eq_closure_of_nonempty_interior inside]
    exact subset_closure hz
  have proj : Convex ℝ (f '' interior H) := cv.interior.linear_image f.toLinearMap
  rcases ne.lt_or_gt with lt | gt
  · rw [openSegment_eq_Ioo lt]
    exact proj.Ioo_subset_of_mem_closure (lim hA) (lim hB)
  · rw [openSegment_symm, openSegment_eq_Ioo gt]
    exact proj.Ioo_subset_of_mem_closure (lim hB) (lim hA)

theorem TransverseSide.exists_interior (s : TransverseSide p d A B)
    (cv : Convex ℝ H) (inside : (interior H).Nonempty) (hA : A ∈ H) (hB : B ∈ H)
    (hit : t • d + p ∈ segment ℝ A B) :
    ∃ u : ℝ, u • d + p ∈ interior H := by
  let f := innerSL ℝ (J d)
  have val (z : Pt) : f z = det₂ d z := (det₂_eq_inner_J d z).symm
  have ne : f A ≠ f B := by
    intro eq
    apply s.transverse
    rw [det₂_sub_right, ← val, ← val, eq, sub_self]
  have proj : f p ∈ openSegment ℝ (f A) (f B) := by
    have eq : f (t • d + p) = f p := by
      rw [map_add, map_smul, val d, det₂_self, smul_zero, zero_add]
    exact image_openSegment ℝ f.toLinearMap.toAffineMap A B ▸ ⟨_, s.mem_open hit, eq⟩
  obtain ⟨z, hz, eq⟩ := openSegment_subset_projected_interior cv inside hA hB f ne proj
  have zero : det₂ d (z - p) = 0 := by
    rw [det₂_sub_right, ← val, eq, val, sub_self]
  have resolve := det₂_smul_eq_sub d (B - A) (z - p)
  rw [zero, zero_smul, zero_sub, ← neg_smul] at resolve
  refine ⟨(det₂ d (B - A))⁻¹ * -det₂ (B - A) (z - p), ?_⟩
  rwa [mul_smul, ← resolve, inv_smul_smul₀ s.transverse, sub_add_cancel]

structure LineSection (H : Set Pt) (p d : Pt) (a b : ℝ) : Prop where
  lt : a < b
  closed : (fun t : ℝ => t • d + p) ⁻¹' H = Icc a b
  inside : (fun t : ℝ => t • d + p) ⁻¹' interior H = Ioo a b
  boundary : (fun t : ℝ => t • d + p) ⁻¹' frontier H = {a, b}

theorem interior_line_preimage (cv : Convex ℝ H) (L : ℝ →ᵃ[ℝ] Pt)
    (cont : Continuous L) (closed : L ⁻¹' H = Icc a b)
    {u : ℝ} (hu : L u ∈ interior H) :
    a < b ∧ L ⁻¹' interior H = Ioo a b := by
  have sub : L ⁻¹' interior H ⊆ Ioo a b := by
    rw [← interior_Icc, ← closed]
    exact preimage_interior_subset_interior_preimage cont
  have mid := sub (show u ∈ L ⁻¹' interior H from hu)
  have lt := mid.1.trans mid.2
  have ha : L a ∈ H := (show a ∈ L ⁻¹' H by rw [closed]; exact left_mem_Icc.mpr lt.le)
  have hb : L b ∈ H := (show b ∈ L ⁻¹' H by rw [closed]; exact right_mem_Icc.mpr lt.le)
  refine ⟨lt, Subset.antisymm sub ?_⟩
  rintro v ⟨lo, hi⟩
  rcases lt_trichotomy v u with before | rfl | after
  · apply cv.openSegment_self_interior_subset_interior ha hu
    rw [← image_openSegment]
    exact ⟨v, Ioo_subset_openSegment ⟨lo, before⟩, rfl⟩
  · exact hu
  · apply cv.openSegment_interior_self_subset_interior hu hb
    rw [← image_openSegment]
    exact ⟨v, Ioo_subset_openSegment ⟨after, hi⟩, rfl⟩

theorem exists_lineSection (cv : Convex ℝ H) (compact : IsCompact H) (hd : d ≠ 0)
    (through : ∃ u : ℝ, u • d + p ∈ interior H) :
    ∃ a b, LineSection H p d a b := by
  obtain ⟨u, hu⟩ := through
  let L := (LinearMap.toSpanSingleton ℝ Pt d).toAffineMap + AffineMap.const ℝ ℝ p
  have emb : Topology.IsClosedEmbedding L :=
    (Homeomorph.addRight p).isClosedEmbedding.comp (isClosedEmbedding_smul_left hd)
  have conn := (cv.affine_preimage L).isConnected ⟨u, show L u ∈ H from interior_subset hu⟩
  have closed := eq_Icc_of_connected_compact conn (emb.isCompact_preimage compact)
  obtain ⟨lt, inside⟩ := interior_line_preimage cv L emb.continuous closed (u := u) hu
  refine ⟨_, _, lt, closed, inside, ?_⟩
  change L ⁻¹' frontier H = _
  rw [compact.isClosed.frontier_eq, preimage_sdiff, ← Icc_sdiff_Ioo_same lt.le, ← closed, ← inside]

structure SignedRayHit (H : Set Pt) (p d : Pt) (t : ℝ) (sign : ℤ) : Prop where
  pos : 0 < t
  mem : t • d + p ∈ frontier H
  crossing : ∀ {A B : Pt}, t • d + p ∈ segment ℝ A B →
    (∀ q ∈ interior H, 0 < orient A B q) → rayCrossing p d A B = sign

inductive RayIntersections (H : Set Pt) (p d : Pt) : Prop where
  | miss (outside : p ∉ H) (none : ∀ t : ℝ, 0 ≤ t → t • d + p ∉ frontier H)
  | exit {b : ℝ} (inside : p ∈ interior H) (outgoing : SignedRayHit H p d b 1)
      (only : ∀ t : ℝ, 0 ≤ t → t • d + p ∈ frontier H → t = b)
  | entryExit {a b : ℝ} (outside : p ∉ H) (lt : a < b)
      (incoming : SignedRayHit H p d a (-1)) (outgoing : SignedRayHit H p d b 1)
      (only : ∀ t : ℝ, 0 ≤ t → t • d + p ∈ frontier H → t = a ∨ t = b)

namespace LineSection

variable (s : LineSection H p d a b)
include s

theorem mem_iff (t : ℝ) : t • d + p ∈ H ↔ a ≤ t ∧ t ≤ b :=
  Set.ext_iff.mp s.closed t

theorem interior_iff (t : ℝ) : t • d + p ∈ interior H ↔ a < t ∧ t < b :=
  Set.ext_iff.mp s.inside t

theorem frontier_iff (t : ℝ) : t • d + p ∈ frontier H ↔ t = a ∨ t = b :=
  Set.ext_iff.mp s.boundary t

theorem entry (ha : 0 < a) : SignedRayHit H p d a (-1) := by
  obtain ⟨u, au, ub⟩ := exists_between s.lt
  refine ⟨ha, (s.frontier_iff a).mpr (Or.inl rfl), fun hit left => ?_⟩
  exact rayCrossing_entry ha.le hit au (left _ ((s.interior_iff u).mpr ⟨au, ub⟩))

theorem exit (hb : 0 < b) : SignedRayHit H p d b 1 := by
  obtain ⟨u, au, ub⟩ := exists_between s.lt
  refine ⟨hb, (s.frontier_iff b).mpr (Or.inr rfl), fun hit left => ?_⟩
  exact rayCrossing_exit hb.le hit ub (left _ ((s.interior_iff u).mpr ⟨au, ub⟩))

theorem ray_intersections (off : p ∉ frontier H) : RayIntersections H p d := by
  have mem := s.mem_iff 0
  have inside := s.interior_iff 0
  have ends := s.frontier_iff 0
  simp only [zero_smul, zero_add] at mem inside ends
  obtain ⟨na, nb⟩ := not_or.mp (mt ends.mpr off)
  rcases lt_or_gt_of_ne nb with hb | hb
  · rcases lt_or_gt_of_ne na with ha | ha
    · exact .entryExit (fun hp => ha.not_ge (mem.mp hp).1) s.lt (s.entry ha) (s.exit hb)
        (fun t _ => (s.frontier_iff t).mp)
    · refine .exit (inside.mpr ⟨ha, hb⟩) (s.exit hb) ?_
      exact fun t ht hit => ((s.frontier_iff t).mp hit).resolve_left (ha.trans_le ht).ne'
  · refine .miss (fun hp => hb.not_ge (mem.mp hp).2) ?_
    intro t ht hit
    have bt := hb.trans_le ht
    exact ((s.frontier_iff t).mp hit).elim (s.lt.trans bt).ne' bt.ne'

end LineSection

theorem convex_ray_intersections (cv : Convex ℝ H) (compact : IsCompact H)
    (hd : d ≠ 0) (off : p ∉ frontier H)
    (cross : ∀ t : ℝ, 0 ≤ t → t • d + p ∈ frontier H →
      ∃ u : ℝ, u • d + p ∈ interior H) :
    RayIntersections H p d := by
  by_cases through : ∃ u : ℝ, u • d + p ∈ interior H
  · obtain ⟨a, b, sec⟩ := exists_lineSection cv compact hd through
    exact sec.ray_intersections off
  · refine .miss (fun hp => off ⟨subset_closure hp, ?_⟩) (fun t ht hit => through (cross t ht hit))
    exact fun hi => through ⟨0, by simpa using hi⟩

theorem transverse_ray_intersections (cv : Convex ℝ H) (compact : IsCompact H)
    (inside : (interior H).Nonempty) (hd : d ≠ 0)
    (cover : ∀ q ∈ frontier H, ∃ A B, A ∈ H ∧ B ∈ H ∧ TransverseSide p d A B ∧
      q ∈ segment ℝ A B) :
    RayIntersections H p d := by
  refine convex_ray_intersections cv compact hd ?_ ?_
  · intro hp
    obtain ⟨_, _, _, _, s, hit⟩ := cover p hp
    exact s.off hit
  · intro t _ ht
    obtain ⟨_, _, hA, hB, s, hit⟩ := cover _ ht
    exact s.exists_interior cv inside hA hB hit

namespace IndexedFaces

theorem SortedDisk.ray_intersections {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)}
    {P : ι → Pt} {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι}
    {rs : List ℤ} {ws : List ι} (disk : SortedDisk F P b M h β s rs ws)
    (ray : TransverseRay (s.run M rs ws).faces (s.run M rs ws).P p d) :
    let state := s.run M rs ws
    let v := state.P ∘ state.V
    let H := convexHull ℝ (range v)
    RayIntersections H p d ∧ (∀ k, ∀ q ∈ interior H, 0 < orient (v k) (v (k + 1)) q) ∧
      ∃ r ∈ Ico (0 : ℤ) M, BijOn (stepPoint v) (Ico r (r + M) ×ˢ Ico 0 1) (frontier H) := by
  intro state v H
  obtain ⟨n, a, start, blocks⟩ := disk.directionBlocks
  have hull : H = convexHull ℝ (range (fun i => v (a i))) := blocks.boundary_hull disk.lifted
  have turn : BijOn (stepPoint v) (Ico (a 0) (a 0 + M) ×ˢ Ico 0 1) (frontier H) := by
    rw [hull]
    exact blocks.subdivision_traversal disk.lifted
  refine ⟨?_, ?_, a 0, start, turn⟩
  · obtain ⟨compact, inside, _⟩ := disk.boundary_homeomorph
    refine transverse_ray_intersections (convex_convexHull ℝ _) compact inside ray.ne_zero ?_
    intro q hq
    obtain ⟨⟨k, u⟩, ⟨_, hu⟩, rfl⟩ := turn.surjOn hq
    have mem (i : ℤ) : v i ∈ H := subset_convexHull ℝ _ (mem_range_self i)
    exact ⟨_, _, mem k, mem (k + 1), ray.exposed (disk.disk.boundary.exposed k),
      lineMap_mem_segment ℝ _ _ ⟨hu.1, hu.2.le⟩⟩
  · rw [hull]
    exact fun k _ hq => blocks.exposed_interior_left disk.lifted (disk.disk.boundary.exposed k) hq

end IndexedFaces
end DelaunayDirect.DelaunayCompletion
