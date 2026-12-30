module

public import DelaunayDirect.LowerGP.SortedCorners
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Convex.Topology

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

variable {h φ : ℝ} {v : List ℝ} {x : Point}

private theorem Icc_eq_iUnion_steps {n : ℕ} (hn : 1 ≤ n) :
    Icc (0 : ℝ) n = ⋃ k : Fin n, Icc (k.val : ℝ) ↑(k.val + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [iUnion_const]
  | succ n _ ih =>
    rw [iUnion_fin_add_one_eq_iUnion_castSucc]
    simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last, ← ih]
    exact (Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (Nat.cast_le.mpr (Nat.le_succ n))).symm

namespace RunWalk

variable {ι : Type*} {s : ι → Site} {fs : List (Face ι)} {o : ι}
    {T : DirectionRun v φ} (A : RunWalk s h o fs T)

def stepMap : ℝ →ᵃ[ℝ] Point :=
  AffineMap.lineMap (s A.start).point (displacement h φ + (s A.start).point)

theorem stepMap_apply (t : ℝ) :
    A.stepMap t = t • displacement h φ + (s A.start).point := by
  rw [stepMap, AffineMap.lineMap_apply_module', add_sub_cancel_right]

theorem stepMap_vertex {k : ℕ} (hk : k < A.vertices.length) :
    A.stepMap k = (s A.vertices[k]).point := by
  rw [A.stepMap_apply, ← A.vertex_vector hk, sub_add_cancel]

theorem image_stepMap_run :
    A.stepMap '' Icc 0 (A.run.length : ℝ) =
      segment ℝ (s A.start).point (s A.stop).point := by
  rw [A.run_length, ← segment_eq_Icc (Nat.cast_nonneg T.count), image_segment,
    A.stepMap_apply, zero_smul, zero_add, A.stepMap_apply, ← A.end_vector, sub_add_cancel]

theorem image_stepMap_step {k : ℕ} (hk : k < A.run.length) :
    A.stepMap '' Icc (k : ℝ) ↑(k + 1) =
      segment ℝ (s A.run[k].src).point (s A.run[k].dst).point := by
  have hl : A.vertices.length = A.run.length + 1 := by simp [vertices]
  have ha := A.stepMap_vertex ((Nat.lt_succ_of_lt hk).trans_eq hl.symm)
  have hb := A.stepMap_vertex ((Nat.succ_lt_succ hk).trans_eq hl.symm)
  have hk' : k < (A.run.map Face.src).length := by simpa using hk
  simp only [vertices, List.getElem_append_left hk', List.getElem_map] at ha
  simp only [vertices, ← A.along.vertices, List.getElem_cons_succ, List.getElem_map] at hb
  rw [← segment_eq_Icc (Nat.cast_le.mpr (Nat.le_succ k)), image_segment, ha, hb]

theorem segment_eq_iUnion_steps :
    segment ℝ (s A.start).point (s A.stop).point =
      ⋃ k : Fin A.run.length, segment ℝ (s A.run[k.val].src).point (s A.run[k.val].dst).point := by
  have hn : 1 ≤ A.run.length := T.pos.trans_eq A.run_length.symm
  rw [← A.image_stepMap_run, Icc_eq_iUnion_steps hn, image_iUnion]
  exact iUnion_congr fun k => A.image_stepMap_step k.isLt

theorem mem_segment_iff_exists_step :
    x ∈ segment ℝ (s A.start).point (s A.stop).point ↔
      ∃ G ∈ A.run, x ∈ segment ℝ (s G.src).point (s G.dst).point := by
  rw [A.segment_eq_iUnion_steps, mem_iUnion]
  refine ⟨fun ⟨k, hx⟩ => ⟨_, List.getElem_mem k.isLt, hx⟩, ?_⟩
  rintro ⟨G, hg, hx⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
  exact ⟨⟨k, hk⟩, hx⟩

end RunWalk

theorem orient_neg_of_mem_interior {a b y : Point} {C : Set Point}
    (hs : ∀ z ∈ C, orient a b z ≤ 0) (hy : orient a b y < 0) (hx : x ∈ interior C) :
    orient a b x < 0 := by
  refine (hs x (interior_subset hx)).lt_of_ne fun he => ?_
  have h := AffineMap.lineMap_apply_zero (k := ℝ) x y
  obtain ⟨t, ht, hm⟩ := AffineMap.lineMap_continuous.tendsto' _ _ h |>.eventually_mem
    (mem_interior_iff_mem_nhds.mp hx) |>.exists_lt
  have hle := hs _ hm
  rw [orient_lineMap, he, mul_zero, zero_add] at hle
  exact (mul_pos_of_neg_of_neg ht hy).not_ge hle

namespace RunWalk

variable {ι : Type*} {s : ι → Site} {fs : List (Face ι)} {o : ι}
    {T : DirectionRun v φ} (A : RunWalk s h o fs T)

theorem interior_right (hx : x ∈ interior (boundaryHull s fs)) :
    orient (s A.start).point (s A.stop).point x < 0 :=
  orient_neg_of_mem_interior (fun _ hz => (A.hull_support hz).1)
    (A.return_right Nat.one_pos A.two_le_return_length) hx

theorem segment_subset_frontier :
    segment ℝ (s A.start).point (s A.stop).point ⊆ frontier (boundaryHull s fs) := by
  intro x hx
  exact (mem_frontier_iff_notMem_interior (A.segment_subset_hull hx)).mpr
    fun hi => (A.interior_right hi).ne (orient_eq_zero_of_mem_segment hx)

end RunWalk

namespace RhombusSort

variable {n k : ℕ} {S : CoreStrip n} {D : RhombusSort S}

namespace Built

variable (H : Built h k D)
include H

theorem range_boundaryParam_eq_iUnion_steps :
    Set.range D.boundaryParam =
      ⋃ G ∈ D.boundary, segment ℝ (D.site G.src).point (D.site G.dst).point := by
  ext x
  simp only [H.mem_range_boundaryParam_iff, mem_iUnion, exists_prop]

theorem boundaryPoints_subset_range_boundaryParam :
    boundaryPoints D.site D.boundary ⊆ Set.range D.boundaryParam := by
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨G, hg, rfl⟩ := List.mem_map.mp hi
  exact H.mem_range_boundaryParam_iff.mpr ⟨G, hg, left_mem_segment ..⟩

theorem segment_subset_range_boundaryParam {T : DirectionRun v φ}
    (A : RunWalk D.site h (D.incl (S.rightIdx S.central.dst)) D.boundary T) :
    segment ℝ (D.site A.start).point (D.site A.stop).point ⊆ Set.range D.boundaryParam := by
  intro x hx
  obtain ⟨G, hg, hx⟩ := A.mem_segment_iff_exists_step.mp hx
  exact H.mem_range_boundaryParam_iff.mpr ⟨G, A.run_subset hg, hx⟩

end Built

namespace Sorted

variable {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) v)

include H

theorem mem_range_boundaryParam_iff_exists_run :
    x ∈ Set.range D.boundaryParam ↔
      ∃ (φ : ℝ) (T : DirectionRun v φ)
        (A : RunWalk D.site h (D.incl (S.rightIdx S.central.dst)) D.boundary T),
        x ∈ segment ℝ (D.site A.start).point (D.site A.stop).point := by
  constructor
  · intro hx
    obtain ⟨G, hg, hs⟩ := H.built.mem_range_boundaryParam_iff.mp hx
    obtain ⟨φ, T, A, ha⟩ := H.exists_side_runWalk hg
    exact ⟨φ, T, A, A.mem_segment_iff_exists_step.mpr ⟨G, ha, hs⟩⟩
  · rintro ⟨_, _, A, ha⟩
    exact H.built.segment_subset_range_boundaryParam A ha

theorem range_boundaryParam_eq_iUnion_runs :
    Set.range D.boundaryParam =
      ⋃ (φ : ℝ) (T : DirectionRun v φ)
        (A : RunWalk D.site h (D.incl (S.rightIdx S.central.dst)) D.boundary T),
        segment ℝ (D.site A.start).point (D.site A.stop).point := by
  ext x
  simp only [mem_iUnion, H.mem_range_boundaryParam_iff_exists_run]

theorem range_boundaryParam_subset_frontier :
    Set.range D.boundaryParam ⊆ frontier (boundaryHull D.site D.boundary) := by
  rw [H.range_boundaryParam_eq_iUnion_runs]
  exact iUnion₂_subset fun _ _ => iUnion_subset fun A => A.segment_subset_frontier

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
