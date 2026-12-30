module

public import DelaunayDirect.DelaunayCompletion.CornerHull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

theorem interior_hull_of_orient_ne_zero {S : Set Pt} {A B C : Pt}
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (ne : orient A B C ≠ 0) :
    (interior (convexHull ℝ S)).Nonempty := by
  have nc : ¬Collinear ℝ ({A, B, C} : Set Pt) := fun hc => ne (orient_eq_zero_of_collinear hc)
  let T : Affine.Simplex ℝ Pt 2 := ⟨![A, B, C], affineIndependent_iff_not_collinear_set.mpr nc⟩
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply top_unique
  rw [← T.affineSpan_eq_top finrank_euclideanSpace_fin]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hA, hB, hC]

theorem strict_support_inside {H : Set Pt} {f : StrongDual ℝ Pt} {u : ℝ} (ne : f ≠ 0)
    (le : ∀ q ∈ H, f q ≤ u) {q : Pt} (hq : q ∈ interior H) : f q < u := by
  have sub : H ⊆ f ⁻¹' Set.Iic u := fun z hz => le z hz
  have mem := interior_mono sub hq
  rw [← (f.isOpenMap_of_ne_zero ne).preimage_interior_eq_interior_preimage f.continuous,
    interior_Iic] at mem
  exact mem

theorem exists_proper_exposed_of_mem_frontier {H : Set Pt} (cv : Convex ℝ H)
    (cl : IsClosed H) (inside : (interior H).Nonempty) {q : Pt} (hq : q ∈ frontier H) :
    ∃ S, IsExposed ℝ H S ∧ S ≠ H ∧ q ∈ S := by
  obtain ⟨f, ne, le⟩ := geometric_hahn_banach_of_nonempty_interior_point cv hq.2 inside
  have mem : q ∈ H := cl.frontier_subset hq
  refine ⟨f.toExposed H, ContinuousLinearMap.toExposed.isExposed, ?_, mem, le⟩
  intro eq
  obtain ⟨z, hz⟩ := inside
  have hit : z ∈ f.toExposed H := eq.symm ▸ interior_subset hz
  exact (strict_support_inside ne le hz).not_ge (hit.2 q mem)

namespace IndexedFaces

def stepPoint {κ E : Type*} [Add κ] [One κ] [AddCommGroup E] [Module ℝ E]
    (v : κ → E) (z : κ × ℝ) : E :=
  AffineMap.lineMap (v z.1) (v (z.1 + 1)) z.2

variable {ι : Type*} {F : Finset (ι × ι × ι)} {M n : ℕ}
  {V : ℤ → ι} {P : ι → Pt} {h : ℝ} {β : ℤ → ℝ} {a : ℕ → ℤ}

namespace DirectionBlocks

local notation "p" => (fun i => P (V (a i)))
local notation "H" => convexHull ℝ (Set.range p)
local notation "E" => cornerEdge p

variable (b : DirectionBlocks M β n a) (c : LiftedBoundary F M V P h β)
include b c

theorem interior_cornerHull : (interior H).Nonempty := by
  have hn := b.three_le
  exact interior_hull_of_orient_ne_zero (Set.mem_range_self 0) (Set.mem_range_self 1)
    (Set.mem_range_self 2) (b.corner_left c (i := 0) (j := 2) (by decide) (by omega)).ne'

theorem interior_left (i : ℕ) (q : Pt) (hq : q ∈ interior H) :
    0 < orient (p i) (p (i + 1)) q := by
  have hn := b.three_le
  have pos := b.corner_left c (i := i) (j := i + 2) (by omega) (by omega)
  have ne : edgeFunctional (p i) (p (i + 1)) ≠ 0 := by
    intro eq
    simp [orient_eq_edgeFunctional, eq] at pos
  rw [orient_eq_edgeFunctional, sub_pos]
  refine strict_support_inside ne (fun z hz => ?_) hq
  simpa only [orient_eq_edgeFunctional, sub_nonneg] using b.hull_left c i z hz

theorem edge_subset_frontier (i : ℕ) : E i ⊆ frontier H := by
  rw [← b.hull_inter_line c i]
  rintro q ⟨mem, zero⟩
  exact ⟨subset_closure mem, fun hq => (b.interior_left c i q hq).ne' zero⟩

theorem mem_frontier_cornerHull {q : Pt} :
    q ∈ frontier H ↔ ∃ i < n, q ∈ E i := by
  refine ⟨fun hq => ?_, fun ⟨i, _, hi⟩ => b.edge_subset_frontier c i hi⟩
  obtain ⟨S, face, proper, hit⟩ := exists_proper_exposed_of_mem_frontier
    (convex_convexHull ℝ _) (b.compact_cornerHull c).isClosed (b.interior_cornerHull c) hq
  rcases S.subsingleton_or_nontrivial with one | many
  · rw [one.eq_singleton_of_mem hit] at face
    have vertex := face.isExtreme.mem_extremePoints
    rw [b.extremePoints_cornerHull c, ← b.corner_image c 0, zero_add] at vertex
    obtain ⟨i, hi, rfl⟩ := vertex
    exact ⟨i, hi.2, left_mem_segment ℝ _ _⟩
  · obtain ⟨i, hi, rfl⟩ := (b.exposed_edge_iff c).mp ⟨face, many, proper⟩
    exact ⟨i, hi, hit⟩

theorem frontier_cornerHull : frontier H = ⋃ i < n, E i := by
  ext q
  simp only [b.mem_frontier_cornerHull c, Set.mem_iUnion₂, exists_prop]

theorem eq_head_of_mem_edge_inter {i j : ℕ} (lt : i < j) (hi : j < n) {q : Pt}
    (left : q ∈ E i) (right : q ∈ E j) : q = p (i + 1) ∨ q = p (j + 1) := by
  rcases (Nat.succ_le_of_lt lt).eq_or_lt with eq | gap
  · subst j
    left
    exact Set.mem_singleton_iff.mp ((b.edge_inter_next c i) ▸
      (show q ∈ E i ∩ E (i + 1) from ⟨left, right⟩))
  right
  have ne {k : ℕ} (hk : k < j) : p j ≠ p k :=
    fun eq => hk.ne' (b.corner_injOn c 0 ⟨Nat.zero_le _, by omega⟩
      ⟨Nat.zero_le _, by omega⟩ eq)
  have miss : p j ∉ ({p i, p (i + 1)} : Set Pt) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne lt, ne gap⟩
  have hit : q ∈ E j ∩ E i := ⟨right, left⟩
  rw [b.edge_inter c, Set.insert_inter_of_notMem miss] at hit
  exact convexHull_min Set.inter_subset_left (convex_singleton _) hit

theorem corner_step_ne_head (i : ℕ) {t : ℝ} (ht : t < 1) :
    stepPoint p (i, t) ≠ p (i + 1) := by
  have hn := b.three_le
  exact fun eq => ht.ne ((AffineMap.lineMap_eq_right_iff.mp eq).resolve_left
    (b.corner_ne c (Nat.lt_succ_self i) (by omega)))

theorem corner_steps_separate {i j : ℕ} (lt : i < j) (hi : j < n)
    {t u : ℝ} (ht : t ∈ Set.Ico 0 1) (hu : u ∈ Set.Ico 0 1) :
    stepPoint p (i, t) ≠ stepPoint p (j, u) := by
  intro eq
  have left : stepPoint p (i, t) ∈ E i := lineMap_mem_segment ℝ _ _ ⟨ht.1, ht.2.le⟩
  have right : stepPoint p (j, u) ∈ E j := lineMap_mem_segment ℝ _ _ ⟨hu.1, hu.2.le⟩
  exact (b.eq_head_of_mem_edge_inter c lt hi left (eq.symm ▸ right)).elim
    (b.corner_step_ne_head c i ht.2) (fun hq => b.corner_step_ne_head c j hu.2 (eq.symm.trans hq))

theorem corner_traversal :
    Set.BijOn (stepPoint p) (Set.Iio n ×ˢ Set.Ico 0 1) (frontier H) := by
  have hn := b.three_le
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, t⟩ ⟨_, ht⟩
    exact b.edge_subset_frontier c i (lineMap_mem_segment ℝ _ _ ⟨ht.1, ht.2.le⟩)
  · rintro ⟨i, t⟩ ⟨hi, ht⟩ ⟨j, u⟩ ⟨hj, hu⟩ eq
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (b.corner_steps_separate c lt hj ht hu eq).elim
    · exact Prod.ext rfl (AffineMap.lineMap_injective ℝ
        (b.corner_ne c (Nat.lt_succ_self i) (by omega)) eq)
    · exact (b.corner_steps_separate c gt hi hu ht eq.symm).elim
  · intro q hq
    obtain ⟨i, hi, hit⟩ := (b.mem_frontier_cornerHull c).mp hq
    rw [cornerEdge, segment_eq_image_lineMap] at hit
    obtain ⟨t, ⟨lo, up⟩, rfl⟩ := hit
    rcases up.eq_or_lt with rfl | lt
    · refine ⟨((i + 1) % n, 0), ⟨Nat.mod_lt _ (by omega), le_rfl, zero_lt_one⟩, ?_⟩
      simp only [stepPoint, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
      exact (b.corner_periodic c).map_mod_nat _
    · exact ⟨(i, t), ⟨hi, lo, lt⟩, rfl⟩

end DirectionBlocks

theorem SortedDisk.corner_traversal [DecidableEq ι] {b : ℕ} {s : ExchangeState ι}
    {rs : List ℤ} {ws : List ι} (d : SortedDisk F P b M h β s rs ws) :
    let t := s.run M rs ws
    let γ := SortingRun.replay M β rs
    ∃ n a, a 0 ∈ Set.Ico (0 : ℤ) M ∧ DirectionBlocks M γ n a ∧
      let p := fun i => t.P (t.V (a i))
      let H := convexHull ℝ (Set.range p)
      IsCompact H ∧ (interior H).Nonempty ∧ frontier H = ⋃ i < n, cornerEdge p i ∧
      (∀ i, ∀ q ∈ interior H, 0 < orient (p i) (p (i + 1)) q) ∧
      Set.BijOn (stepPoint p) (Set.Iio n ×ˢ Set.Ico 0 1) (frontier H) := by
  obtain ⟨n, a, start, blocks⟩ := d.directionBlocks
  exact ⟨n, a, start, blocks, blocks.compact_cornerHull d.lifted,
    blocks.interior_cornerHull d.lifted, blocks.frontier_cornerHull d.lifted,
    blocks.interior_left d.lifted, blocks.corner_traversal d.lifted⟩

end IndexedFaces
end DelaunayDirect.DelaunayCompletion
