module

public import DelaunayDirect.GPMotion.ForcedGraph
import DelaunayDirect.GPMotion.PolygonCover
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Topology.Baire.Lemmas

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open AffineMap AffineSubspace
open scoped InnerProductSpace

theorem open_dense_off_subspaces {κ : Type*} [Finite κ] (A : κ → AffineSubspace ℝ Pt)
    (h : ∀ k, A k ≠ ⊤) :
    IsOpen {x | ∀ k, x ∉ A k} ∧ Dense {x | ∀ k, x ∉ A k} := by
  let U (k : κ) := (A k : Set Pt)ᶜ
  have ho : ∀ k, IsOpen (U k) := fun k => (A k).isClosed_of_finiteDimensional.isOpen_compl
  rw [Set.ofPred_forall]
  refine ⟨isOpen_iInter_of_finite ho, ?_⟩
  rw [← Set.sInter_range]
  refine (Set.finite_range U).dense_sInter (Set.forall_mem_range.mpr ho)
    (Set.forall_mem_range.mpr fun k => ?_)
  rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
  intro hi
  exact h k (top_unique ((isOpen_interior.affineSpan_eq_top hi).ge.trans
    (affineSpan_le.mpr interior_subset)))

variable {ι : Type*} {q : ι → Pt} {x y z : Pt}

def tripleCenters (q : ι → Pt) : Set Pt :=
  {z | ∃ i j k, i ≠ j ∧ k ≠ i ∧ k ≠ j ∧
    dist (q j) z = dist (q i) z ∧ dist (q k) z = dist (q i) z}

theorem finite_tripleCenters [Finite ι] (hq : Function.Injective q) :
    (tripleCenters q).Finite := by
  simp only [tripleCenters, Set.ofPred_exists]
  refine Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.finite_iUnion fun k =>
    Set.Subsingleton.finite ?_
  rintro u ⟨hij, hki, hkj, hju, hku⟩ v ⟨_, _, _, hjv, hkv⟩
  by_contra huv
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      finrank_euclideanSpace_fin huv (hq.ne hij) rfl hju hku rfl hjv hkv with h | h
  · exact hki (hq h)
  · exact hkj (hq h)

def OffBisectors (q : ι → Pt) (z : Pt) : Prop :=
  ∀ i j, i ≠ j → dist (q i) z ≠ dist (q j) z

theorem open_dense_offBisectors [Finite ι] (hq : Function.Injective q) :
    IsOpen {z | OffBisectors q z} ∧ Dense {z | OffBisectors q z} := by
  let A (e : {ij : ι × ι // ij.1 ≠ ij.2}) := perpBisector (q e.val.1) (q e.val.2)
  have he : {z | OffBisectors q z} = {z | ∀ e, z ∉ A e} := by
    ext z
    simp only [Set.mem_ofPred, A, mem_perpBisector_iff_dist_eq']
    exact ⟨fun h e => h _ _ e.property, fun h i j hij => h ⟨(i, j), hij⟩⟩
  rw [he]
  exact open_dense_off_subspaces A fun e h => hq.ne e.property (perpBisector_eq_top.mp h)

structure GenericSegment (q : ι → Pt) (x y : Pt) : Prop where
  left : OffBisectors q x
  right : OffBisectors q y
  avoids : Disjoint (segment ℝ x y) (tripleCenters q)

theorem exists_genericSegment [Finite ι] (hq : Function.Injective q) (U V : Disk) :
    ∃ x ∈ U.openDisk, ∃ y ∈ V.openDisk, GenericSegment q x y := by
  obtain ⟨ho, hd⟩ := open_dense_offBisectors hq
  obtain ⟨x, hx, hU⟩ := hd.exists_mem_open (U := U.openDisk) Metric.isOpen_ball
    ⟨U.center, Metric.mem_ball_self U.radius_pos⟩
  let _ := (finite_tripleCenters hq).to_subtype
  let A (z : tripleCenters q) := affineSpan ℝ ({x, z.val} : Set Pt)
  have hl := (open_dense_off_subspaces A fun z h =>
    affineSpan_eq_top_iff_not_collinear.mp h (collinear_pair ℝ _ _)).2
  obtain ⟨y, ⟨hy, hlines⟩, hV⟩ := (hd.inter_of_isOpen_left hl ho).exists_mem_open
    (U := V.openDisk) Metric.isOpen_ball ⟨V.center, Metric.mem_ball_self V.radius_pos⟩
  refine ⟨x, hU, y, hV, hx, hy, Set.disjoint_left.mpr fun z hz ht => ?_⟩
  have hxz : x ≠ z := by
    rintro rfl
    obtain ⟨i, j, _, hij, _, _, he, _⟩ := ht
    exact hx i j hij he.symm
  exact hlines ⟨z, ht⟩ ((mem_segment_iff_wbtw.mp hz).right_mem_affineSpan_of_left_ne hxz)

def bisectorTimes (q : ι → Pt) (x y : Pt) : Set ℝ :=
  {t | ∃ i j, i ≠ j ∧ dist (q i) (lineMap x y t) = dist (q j) (lineMap x y t)}

theorem OffBisectors.finite_bisectorTimes [Finite ι] (hx : OffBisectors q x) (y : Pt) :
    (bisectorTimes q x y).Finite := by
  simp only [bisectorTimes, Set.ofPred_exists]
  refine Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.Subsingleton.finite ?_
  rintro u ⟨hij, hu⟩ v ⟨_, hv⟩
  have eqn (t : ℝ) (h : dist (q i) (lineMap x y t) = dist (q j) (lineMap x y t)) :
      dist (q i) x ^ 2 - dist (q j) x ^ 2 = t * (2 * ⟪q i - q j, y - x⟫_ℝ) := by
    rwa [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sub_eq_zero, lineMap_apply_module',
      add_comm (_ • _), dist_sq_diff_shift, sub_eq_zero] at h
  refine mul_right_cancel₀ (fun he => hx i j hij ?_) ((eqn u hu).symm.trans (eqn v hv))
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sub_eq_zero, eqn u hu, he, mul_zero]

theorem GenericSegment.exactTie (h : GenericSegment q x y) (hz : z ∈ segment ℝ x y)
    {i j : ι} (hij : i ≠ j) (hi : z ∈ cell q i) (hj : z ∈ cell q j) :
    ExactTie q i j z := by
  have he := (hi j).antisymm (hj i)
  refine ⟨hij, he, fun k hki hkj => (hi k).lt_of_ne fun hk => ?_⟩
  exact Set.disjoint_left.mp h.avoids hz ⟨i, j, k, hij, hki, hkj, he.symm, hk.symm⟩

end DelaunayDirect.GPMotion
