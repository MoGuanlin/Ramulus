module

public import DelaunayChains.MeshLimit.MeshGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set Filter Metric
open scoped Topology

def chordArgs : Set ℝ := Icc 0 1 ∩ range (Rat.cast : ℚ → ℝ)

theorem exists_dense_chord_list {ι : Type*} [Countable ι] [Nonempty ι]
    (C : ι → ℝ → Pt × Pt) (hC : ∀ i, ContinuousOn (C i) (Icc 0 1)) :
    ∃ L : ℕ → Pt × Pt, range L = ⋃ i, C i '' chordArgs ∧
      ∀ i, C i 0 ∈ range L ∧ C i 1 ∈ range L ∧
        C i '' Icc 0 1 ⊆ closure (range L ∩ C i '' Icc 0 1) := by
  have hq : chordArgs.Countable := (countable_range _).mono inter_subset_right
  have h0 : 0 ∈ chordArgs := ⟨left_mem_Icc.mpr zero_le_one, 0, Rat.cast_zero⟩
  have h1 : 1 ∈ chordArgs := ⟨right_mem_Icc.mpr zero_le_one, 1, Rat.cast_one⟩
  have listed (i : ι) {t} (ht : t ∈ chordArgs) : C i t ∈ ⋃ j, C j '' chordArgs :=
    mem_iUnion.mpr ⟨i, t, ht, rfl⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨L, hL⟩ := (countable_iUnion fun i => hq.image (C i)).exists_eq_range
    ⟨_, listed j h0⟩
  refine ⟨L, hL.symm, fun i => ?_⟩
  rw [← hL]
  refine ⟨listed i h0, listed i h1, ?_⟩
  have hc : closure chordArgs = Icc 0 1 :=
    (closure_ordConnected_inter_rat ordConnected_Icc
      ⟨0, h0.1, 1, h1.1, zero_ne_one⟩).trans isClosed_Icc.closure_eq
  have hi : ContinuousOn (C i) (closure chordArgs) := hc.symm ▸ hC i
  have him := hi.image_closure
  rw [hc] at him
  refine him.trans (closure_mono ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨listed i ht, t, ht.1, rfl⟩

structure MeshData where
  K : Set Pt
  sigma : Set Pt
  leftTip : Pt
  rightTip : Pt
  compact : IsCompact K
  in_box : K ⊆ frameBox
  tips : leftTip ∈ sigma ∧ rightTip ∈ sigma
  boundary : sigma ∪ frame ∪ axialRays ⊆ K
  chord : ℕ → Pt × Pt
  endpoints : ∀ i, (chord i).1 ∈ sigma ∧ (chord i).2 ∈ sigma
  square : ℕ → OrientedSquare
  inside : ∀ i, (square i).region ⊆ K \ (sigma ∪ frame ∪ axialRays)
  cover : K \ (sigma ∪ frame ∪ axialRays) ⊆ ⋃ i, (square i).region

namespace MeshData

variable (D : MeshData)

def earlier (i : ℕ) : Set Pt := ⋃ j ∈ Iio i, closure (D.square j).region

def patch (i : ℕ) : Set Pt := (D.square i).region \ D.earlier i

theorem closed_earlier (i : ℕ) : IsClosed (D.earlier i) :=
  (finite_Iio i).isClosed_biUnion fun _ _ => isClosed_closure

theorem open_patch (i : ℕ) : IsOpen (D.patch i) :=
  (D.square i).isOpen_region.sdiff (D.closed_earlier i)

theorem patch_unique {i j : ℕ} {p : Pt} (hi : p ∈ D.patch i) (hj : p ∈ D.patch j) : i = j := by
  apply le_antisymm <;> apply le_of_not_gt
  · exact fun h => hi.2 (mem_iUnion₂.mpr ⟨j, h, subset_closure hj.1⟩)
  · exact fun h => hj.2 (mem_iUnion₂.mpr ⟨i, h, subset_closure hi.1⟩)

theorem priority_cover {p : Pt} (hp : p ∈ D.K \ (D.sigma ∪ frame ∪ axialRays)) :
    ∃ i, p ∈ closure (D.patch i) ∧ (p ∈ D.patch i ∨ p ∈ frontier (D.square i).region) := by
  classical
  obtain ⟨k, hk⟩ := mem_iUnion.mp (D.cover hp)
  have h : ∃ i, p ∈ closure (D.square i).region := ⟨k, subset_closure hk⟩
  let i := Nat.find h
  have hc : p ∈ closure (D.square i).region := Nat.find_spec h
  have he : p ∉ D.earlier i := by
    intro he
    obtain ⟨j, hj, hjp⟩ := mem_iUnion₂.mp he
    exact Nat.find_min h hj hjp
  refine ⟨i, (D.closed_earlier i).isOpen_compl.closure_inter ⟨hc, he⟩, ?_⟩
  rw [(D.square i).isOpen_region.frontier_eq]
  exact (em (p ∈ (D.square i).region)).imp (fun h => ⟨h, he⟩) (fun h => ⟨hc, h⟩)

end MeshData

def meshStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem meshStep_pos (n : ℕ) : 0 < meshStep n := by unfold meshStep; positivity

theorem tendsto_meshStep : Tendsto meshStep atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

structure MeshNet (A : Set Pt) (n : ℕ) where
  points : Set Pt
  subset : points ⊆ A
  finite : points.Finite
  cover : A ⊆ ⋃ q ∈ points, ball q (meshStep n)

def MeshNet.of_totallyBounded {A : Set Pt} (h : TotallyBounded A) (n : ℕ) : MeshNet A n :=
  let H := finite_approx_of_totallyBounded h _ (meshStep_pos n)
  ⟨H.choose, H.choose_spec.1, H.choose_spec.2.1, H.choose_spec.2.2⟩

structure FiniteMesh (D : MeshData) where
  figureNet : ∀ n, MeshNet D.sigma n
  frameNet : ∀ n, MeshNet frame n
  axisNet : ∀ n, MeshNet axialRays n

def MeshData.finiteMesh (D : MeshData) : FiniteMesh D :=
  let H := D.compact.totallyBounded.subset D.boundary
  ⟨MeshNet.of_totallyBounded (H.subset (subset_union_left.trans subset_union_left)),
   MeshNet.of_totallyBounded (H.subset (subset_union_right.trans subset_union_left)),
   MeshNet.of_totallyBounded (H.subset subset_union_right)⟩

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D)

def netSites (n : ℕ) : Set Pt :=
  (M.figureNet n).points ∪ (M.frameNet n).points ∪ (M.axisNet n).points

def boundarySites (n : ℕ) : Set Pt :=
  {D.leftTip, D.rightTip} ∪ frameCorners ∪ M.netSites n ∪
    ⋃ i ∈ Iic n, {(D.chord i).1, (D.chord i).2}

theorem boundarySites_subset (n : ℕ) :
    M.boundarySites n ⊆ D.sigma ∪ frame ∪ axialRays := by
  have hs : D.sigma ⊆ D.sigma ∪ frame ∪ axialRays := subset_union_left.trans subset_union_left
  refine union_subset (union_subset (union_subset ((pair_subset_iff.mpr D.tips).trans hs)
    (frameCorners_subset_frame.trans (subset_union_right.trans subset_union_left))) ?_)
    (iUnion₂_subset fun i _ => (pair_subset_iff.mpr (D.endpoints i)).trans hs)
  exact union_subset_union (union_subset_union (M.figureNet n).subset (M.frameNet n).subset)
    (M.axisNet n).subset

def grid (D : MeshData) (n i : ℕ) : Set Pt :=
  D.patch i ∩ range ((D.square i).latticePoint (meshStep n))

theorem finite_sites (n : ℕ) :
    (M.boundarySites n ∪ ⋃ i ∈ Iic n, grid D n i).Finite := by
  have hnet := ((M.figureNet n).finite.union (M.frameNet n).finite).union (M.axisNet n).finite
  have hp (a b : Pt) : ({a, b} : Set Pt).Finite := (finite_singleton b).insert a
  exact ((((hp _ _).union finite_frameCorners).union hnet).union
    ((finite_Iic n).biUnion fun _ _ => hp _ _)).union
      ((finite_Iic n).biUnion fun i _ =>
        (D.square i).finite_lattice sdiff_subset (meshStep_pos n))

def sites (n : ℕ) : Finset Pt := (M.finite_sites n).toFinset

theorem mem_sites {n : ℕ} {p : Pt} :
    p ∈ M.sites n ↔ p ∈ M.boundarySites n ∨ ∃ i ≤ n, p ∈ grid D n i := by
  simp only [sites, Set.Finite.mem_toFinset, mem_union, mem_iUnion₂, mem_Iic, exists_prop]

theorem boundary_mem (n : ℕ) : M.boundarySites n ⊆ (M.sites n : Set Pt) :=
  fun _ hp => M.mem_sites.mpr (.inl hp)

theorem tips_mem (n : ℕ) : D.leftTip ∈ M.sites n ∧ D.rightTip ∈ M.sites n :=
  pair_subset_iff.mp ((subset_union_left.trans subset_union_left).trans
    (subset_union_left.trans (M.boundary_mem n)))

theorem corners_mem (n : ℕ) : frameCorners ⊆ (M.sites n : Set Pt) :=
  subset_union_right.trans (subset_union_left.trans (subset_union_left.trans (M.boundary_mem n)))

theorem chord_mem {i n : ℕ} (hi : i ≤ n) :
    (D.chord i).1 ∈ M.sites n ∧ (D.chord i).2 ∈ M.sites n :=
  pair_subset_iff.mp fun _ hp => M.boundary_mem n (.inr (mem_iUnion₂.mpr ⟨i, hi, hp⟩))

theorem subset_K (n : ℕ) : (M.sites n : Set Pt) ⊆ D.K := by
  intro p hp
  rcases M.mem_sites.mp hp with h | ⟨i, _, h⟩
  · exact D.boundary (M.boundarySites_subset n h)
  · exact (D.inside i h.1.1).1

theorem mem_sites_in_patch {i n : ℕ} {p : Pt} (hp : p ∈ D.patch i) :
    p ∈ M.sites n ↔ i ≤ n ∧ p ∈ range ((D.square i).latticePoint (meshStep n)) := by
  rw [M.mem_sites]
  constructor
  · rintro (hb | ⟨j, hj, hg⟩)
    · exact ((D.inside i hp.1).2 (M.boundarySites_subset n hb)).elim
    · obtain rfl := D.patch_unique hp hg.1
      exact ⟨hj, hg.2⟩
  · exact fun h => .inr ⟨i, h.1, hp, h.2⟩

theorem hull (n : ℕ) : convexHull ℝ (M.sites n : Set Pt) = frameBox :=
  subset_antisymm (convexHull_min ((M.subset_K n).trans D.in_box) convex_frameBox)
    (convexHull_frameCorners ▸ convexHull_mono (M.corners_mem n))

theorem noncollinear (n : ℕ) : ¬Collinear ℝ (M.sites n : Set Pt) :=
  fun h => not_collinear_frameCorners (h.subset (M.corners_mem n))

end FiniteMesh

end DelaunayChains.MeshLimit
