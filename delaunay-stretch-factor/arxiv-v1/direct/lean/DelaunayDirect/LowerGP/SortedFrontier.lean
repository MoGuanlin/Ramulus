module

public import DelaunayDirect.LowerGP.SortedTrace
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set

variable {a b c x : Point}

theorem orient_sum (a b c x : Point) :
    orient b c x + orient c a x + orient a b x = orient a b c := by
  simp only [orient, det₂, PiLp.sub_apply]
  ring

theorem orient_smul_sum (a b c x : Point) :
    orient b c x • a + orient c a x • b + orient a b x • c = orient a b c • x := by
  apply PiLp.ext
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp only [orient, det₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    ring

theorem mem_convexHull_of_orient_nonpos {C : Set Point} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hor : orient a b c < 0) (hab : orient a b x ≤ 0) (hbc : orient b c x ≤ 0)
    (hca : orient c a x ≤ 0) : x ∈ convexHull ℝ C := by
  let w : Fin 3 → ℝ := ![orient b c x, orient c a x, orient a b x]
  let z : Fin 3 → Point := ![a, b, c]
  have hw : ∀ i ∈ Finset.univ, w i ≤ 0 := by
    simp [w, Fin.forall_fin_succ, hbc, hca, hab]
  have hz : ∀ i ∈ Finset.univ, z i ∈ C := by
    simp [z, Fin.forall_fin_succ, ha, hb, hc]
  have hs : ∑ i, w i = orient a b c := by
    rw [Fin.sum_univ_three]
    exact orient_sum a b c x
  have hv : ∑ i, w i • z i = orient a b c • x := by
    rw [Fin.sum_univ_three]
    exact orient_smul_sum a b c x
  have hm := Finset.univ.centerMass_mem_convexHull_of_nonpos hw (hs.trans_lt hor) hz
  rwa [Finset.centerMass, hs, hv, inv_smul_smul₀ hor.ne] at hm

theorem continuous_orient (a b : Point) : Continuous (orient a b) := by
  have coord (i : Fin 2) : Continuous (fun x : Point => (x - a) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp (continuous_id.sub continuous_const)
  exact (continuous_const.mul (coord 1)).sub (continuous_const.mul (coord 0))

variable {ι : Type*} {s : ι → Site} {fs : List (Face ι)} {o i j : ι}

namespace Face.Walk

theorem exists_exit (p : Walk i fs j) {P : ι → Prop} (hi : P i) (hj : ¬ P j) :
    ∃ G ∈ fs, P G.src ∧ ¬ P G.dst := by
  induction p with
  | nil => exact (hj hi).elim
  | cons G _ ih =>
    by_cases hd : P G.dst
    · obtain ⟨J, hJ, h⟩ := ih hd hj
      exact ⟨J, List.mem_cons_of_mem G hJ, h⟩
    · exact ⟨G, List.mem_cons_self, hi, hd⟩

theorem mem_boundaryHull_of_right (p : Walk o fs o)
    (hr : ∀ G ∈ fs, orient (s G.src).point (s G.dst).point x ≤ 0)
    (hs : ∃ G ∈ fs, orient (s G.src).point (s G.dst).point x < 0) :
    x ∈ boundaryHull s fs := by
  obtain ⟨G, hg, ht⟩ := hs
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hg
  let P := fun i => orient (s G.src).point (s i).point x < 0
  have hn : ¬ P G.src := by simp [P, orient, det₂]
  obtain ⟨J, hj, hab, hac⟩ := (p.cut.2.append p.cut.1).exists_exit (P := P) ht hn
  have hj' : J ∈ l ++ G :: r := by
    rcases List.mem_append.mp hj with h | h
    · exact List.mem_append_right _ (List.mem_cons_of_mem G h)
    · exact List.mem_append_left _ h
  have hbc := hr J hj'
  have hca : orient (s J.dst).point (s G.src).point x ≤ 0 := by
    rw [orient_swap_left]
    exact neg_nonpos.mpr (le_of_not_gt hac)
  have hor : orient (s G.src).point (s J.src).point (s J.dst).point < 0 := by
    rw [← orient_sum _ _ _ x]
    exact add_neg_of_nonpos_of_neg (add_nonpos hbc hca) hab
  exact mem_convexHull_of_orient_nonpos ⟨G.src, List.mem_map_of_mem hg, rfl⟩
    ⟨J.src, List.mem_map_of_mem hj', rfl⟩
    ⟨J.dst, p.closed_vertices.mem_iff.mp (List.mem_map_of_mem hj'), rfl⟩ hor
    (le_of_lt hab) hbc hca

theorem mem_interior_boundaryHull_of_strict_right (p : Walk o fs o) (hne : fs ≠ [])
    (hr : ∀ G ∈ fs, orient (s G.src).point (s G.dst).point x < 0) :
    x ∈ interior (boundaryHull s fs) := by
  let U := fun G : Face ι => {y | orient (s G.src).point (s G.dst).point y < 0}
  have ho : IsOpen (⋂ G ∈ fs, U G) :=
    fs.finite_toSet.isOpen_biInter fun _ _ => isOpen_lt (continuous_orient _ _) continuous_const
  refine interior_maximal ?_ ho (mem_iInter₂.mpr hr)
  intro y hy
  have h : ∀ G ∈ fs, orient (s G.src).point (s G.dst).point y < 0 := mem_iInter₂.mp hy
  obtain ⟨G, hg⟩ := fs.exists_mem_of_ne_nil hne
  exact p.mem_boundaryHull_of_right (fun J hj => (h J hj).le) ⟨G, hg, h G hg⟩

theorem sum_orient_sub (p : Walk i fs j) (s : ι → Site) (x y : Point) :
    (fs.map (fun G => orient (s G.src).point (s G.dst).point x)).sum -
      (fs.map (fun G => orient (s G.src).point (s G.dst).point y)).sum =
        orient x y (s j).point - orient x y (s i).point := by
  induction p with
  | nil => simp
  | cons G _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_sub_add_comm, ih]
    simp only [orient, det₂, PiLp.sub_apply]
    ring

end Face.Walk

variable {h φ : ℝ} {v : List ℝ}

namespace RunWalk

variable {T : DirectionRun v φ} (A : RunWalk s h o fs T) {G : Face ι}

theorem orient_eq_count_mul (hg : G ∈ A.run) (x : Point) :
    orient (s A.start).point (s A.stop).point x =
      (T.count : ℝ) * orient (s G.src).point (s G.dst).point x := by
  have hv : (s G.dst).point - (s G.src).point = displacement h φ := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
    have hb := A.run_bearings.get hk (hk.trans_eq A.run_bearings.length_eq)
    simp only [List.get_eq_getElem, List.getElem_replicate] at hb
    exact hb.vector
  calc
    _ = orient (s A.start).point (s A.stop).point x -
        orient (s A.start).point (s A.stop).point (s G.src).point := by
      rw [A.on_line (A.side_endpoints hg).1, sub_zero]
    _ = _ := by
      simp only [orient, A.end_vector, hv, det₂, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring

theorem step_right_iff (hg : G ∈ A.run) :
    orient (s G.src).point (s G.dst).point x < 0 ↔
      orient (s A.start).point (s A.stop).point x < 0 := by
  have hp : (0 : ℝ) < T.count := Nat.cast_pos.mpr T.pos
  rw [A.orient_eq_count_mul hg]
  exact ⟨mul_neg_of_pos_of_neg hp, fun ht => neg_of_mul_neg_right ht hp.le⟩

theorem step_hull_support (hg : G ∈ A.run) (hx : x ∈ boundaryHull s fs) :
    orient (s G.src).point (s G.dst).point x ≤ 0 ∧
    (orient (s G.src).point (s G.dst).point x = 0 ↔
      x ∈ segment ℝ (s A.start).point (s A.stop).point) := by
  have hp : (0 : ℝ) < T.count := Nat.cast_pos.mpr T.pos
  have hs := A.hull_support hx
  rw [A.orient_eq_count_mul hg, mul_eq_zero_iff_left hp.ne'] at hs
  exact ⟨nonpos_of_mul_nonpos_right hs.1 hp, hs.2⟩

end RunWalk

namespace RhombusSort.Sorted

variable {n : ℕ} {S : CoreStrip n} {D : RhombusSort S}
    {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) v) {G : Face D.Vertex}

include H

theorem boundary_support (hg : G ∈ D.boundary) (hx : x ∈ boundaryHull D.site D.boundary) :
    orient (D.site G.src).point (D.site G.dst).point x ≤ 0 ∧
    (orient (D.site G.src).point (D.site G.dst).point x = 0 → x ∈ Set.range D.boundaryParam) := by
  obtain ⟨_, _, A, ha⟩ := H.exists_side_runWalk hg
  obtain ⟨hle, he⟩ := A.step_hull_support ha hx
  exact ⟨hle, fun h => H.built.segment_subset_range_boundaryParam A (he.mp h)⟩

theorem exists_boundary_right (x : Point) :
    ∃ G ∈ D.boundary, orient (D.site G.src).point (D.site G.dst).point x < 0 := by
  obtain ⟨G, hg⟩ := List.exists_mem_of_length_pos
    (lt_of_lt_of_le (by decide : 0 < 4) H.built.four_le_boundary_length)
  obtain ⟨_, _, A, ha⟩ := H.exists_side_runWalk hg
  let J := A.returnPath[1]'A.two_le_return_length
  have hj : J ∈ D.boundary := A.perm.mem_iff.mpr
    (List.mem_append_right _ (List.getElem_mem A.two_le_return_length))
  let y := (D.site J.src).point
  have hy : y ∈ boundaryHull D.site D.boundary := mem_boundaryHull (List.mem_map_of_mem hj)
  have ht : orient (D.site G.src).point (D.site G.dst).point y < 0 :=
    (A.step_right_iff ha).mpr (A.return_right Nat.one_pos A.two_le_return_length)
  by_contra! hn
  have hlt := List.sum_lt_sum
    (fun B : Face D.Vertex => orient (D.site B.src).point (D.site B.dst).point y)
    (fun B => orient (D.site B.src).point (D.site B.dst).point x)
    (fun B hb => (H.boundary_support hb hy).1.trans (hn B hb)) ⟨G, hg, ht.trans_le (hn G hg)⟩
  have he := H.built.closed.sum_orient_sub D.site y x
  rw [sub_self, sub_eq_zero] at he
  exact hlt.ne he

theorem mem_boundaryHull_iff :
    x ∈ boundaryHull D.site D.boundary ↔
      ∀ G ∈ D.boundary, orient (D.site G.src).point (D.site G.dst).point x ≤ 0 :=
  ⟨fun hx _ hg => (H.boundary_support hg hx).1,
    fun hr => H.built.closed.mem_boundaryHull_of_right hr (H.exists_boundary_right x)⟩

theorem mem_interior_boundaryHull_iff :
    x ∈ interior (boundaryHull D.site D.boundary) ↔
      ∀ G ∈ D.boundary, orient (D.site G.src).point (D.site G.dst).point x < 0 := by
  constructor
  · intro hx G hg
    obtain ⟨_, _, A, ha⟩ := H.exists_side_runWalk hg
    exact (A.step_right_iff ha).mpr (A.interior_right hx)
  · exact H.built.closed.mem_interior_boundaryHull_of_strict_right
      (List.ne_nil_of_length_pos ((by decide : 0 < 4).trans_le H.built.four_le_boundary_length))

theorem frontier_subset_range_boundaryParam :
    frontier (boundaryHull D.site D.boundary) ⊆ Set.range D.boundaryParam := by
  intro x hx
  have hm := (isCompact_boundaryHull ..).isClosed.frontier_subset hx
  by_contra hn
  apply (mem_frontier_iff_notMem_interior hm).mp hx
  apply H.mem_interior_boundaryHull_iff.mpr
  intro G hg
  obtain ⟨hle, he⟩ := H.boundary_support hg hm
  exact hle.lt_of_ne fun e => hn (he e)

theorem frontier_eq_range_boundaryParam :
    frontier (boundaryHull D.site D.boundary) = Set.range D.boundaryParam :=
  Subset.antisymm H.frontier_subset_range_boundaryParam H.range_boundaryParam_subset_frontier

theorem frontier_eq_iUnion_runs :
    frontier (boundaryHull D.site D.boundary) =
      ⋃ (φ : ℝ) (T : DirectionRun v φ)
        (A : RunWalk D.site h (D.incl (S.rightIdx S.central.dst)) D.boundary T),
        segment ℝ (D.site A.start).point (D.site A.stop).point :=
  H.frontier_eq_range_boundaryParam.trans H.range_boundaryParam_eq_iUnion_runs

theorem frontier_eq_iUnion_steps :
    frontier (boundaryHull D.site D.boundary) =
      ⋃ G ∈ D.boundary, segment ℝ (D.site G.src).point (D.site G.dst).point :=
  H.frontier_eq_range_boundaryParam.trans H.built.range_boundaryParam_eq_iUnion_steps

end RhombusSort.Sorted

end DelaunayDirect.LowerGP
