module

public import DelaunayChains.IntegerCoordinates.MinimumHeight
public import DelaunayChains.ChainReduction.Faces
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped InnerProductSpace

variable {S t : Finset Pt} {T : Triangle} {O : Disk} {z : Pt}

def plane (O : Disk) : Pt →ᵃ[ℝ] ℝ where
  toFun p := 2 * ⟪O.center, p⟫_ℝ - ‖O.center‖ ^ 2 + O.radius ^ 2
  linear := (2 : ℝ) • innerₗ Pt O.center
  map_vadd' p v := by
    rw [vadd_eq_add, vadd_eq_add, inner_add_right, LinearMap.smul_apply, smul_eq_mul,
      innerₗ_apply_apply]
    ring

theorem Q_sub_plane (O : Disk) (p : Pt) : Q p - plane O p = O.power p := by
  simp only [Q, plane, AffineMap.coe_mk, Disk.power, dist_eq_norm, norm_sub_sq_real,
    real_inner_comm p O.center]
  ring

theorem plane_eq_Q {p : Pt} (hp : p ∈ O.circle) : plane O p = Q p :=
  (sub_eq_zero.mp ((Q_sub_plane O p).trans ((O.power_eq_zero_iff p).mpr hp))).symm

def EmptyTriple (S : Finset Pt) (T : Triangle) : Prop :=
  T.vertices ⊆ S ∧ ∀ p ∈ S, p ∉ T.circumdisk.openDisk

theorem emptyTriple_iff : EmptyTriple S T ↔
    T.vertices ⊆ S ∧ ∀ p ∈ S, plane T.circumdisk p ≤ Q p := by
  simp only [EmptyTriple, ← Disk.power_neg_iff, not_lt, ← Q_sub_plane, sub_nonneg]

private theorem plane_coordinates (hspan : affineSpan ℝ (t : Set Pt) = ⊤)
    (hon : (t : Set Pt) ⊆ O.circle) (v : Pt) :
    ∃ g : Pt → ℝ, ∑ p ∈ t, g p = 1 ∧ ∑ p ∈ t, g p • p = v ∧
      ∑ p ∈ t, g p * Q p = plane O v := by
  have hv : v ∈ affineSpan ℝ (Set.range ((↑) : t → Pt)) := by simp [hspan]
  obtain ⟨a, ha, he⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hv
  rw [affineCombination_eq_linear_combination _ _ _ ha] at he
  let g := Function.extend ((↑) : t → Pt) a 0
  have hg : ∑ p ∈ t, g p = 1 := by
    simpa only [← sum_coe_sort t, g, Subtype.val_injective.extend_apply] using ha
  have hv' : ∑ p ∈ t, g p • p = v := by
    simpa only [← sum_coe_sort t, g, Subtype.val_injective.extend_apply] using he.symm
  refine ⟨g, hg, hv', ?_⟩
  rw [← hv', ← affineCombination_eq_linear_combination t (fun p => p) g hg,
    map_affineCombination _ _ _ hg, affineCombination_eq_linear_combination _ _ _ hg]
  exact sum_congr rfl fun p hp => by simp [plane_eq_Q (hon hp)]

private theorem test_site {w : Pt → ℝ} {c : ℝ} (ht : t ⊆ S) (hw : Combination t w z c)
    (hp : ∀ p ∈ t, 0 < w p) (hspan : affineSpan ℝ (t : Set Pt) = ⊤)
    (hon : (t : Set Pt) ⊆ O.circle)
    (hmin : ∀ u ⊆ S, ∀ f d, Combination u f z d → c ≤ d) (v : Pt) (hv : v ∈ S) :
    plane O v ≤ Q v := by
  classical
  by_cases hvt : v ∈ t
  · exact (plane_eq_Q (hon hvt)).le
  obtain ⟨g, hg, hv', hq⟩ := plane_coordinates hspan hon v
  have hpos : ∃ p ∈ t, 0 < g p := by
    by_contra! hn
    exact zero_lt_one.not_ge (hg ▸ sum_nonpos hn)
  obtain ⟨i, hi, hgi, hk⟩ := first_zero_step hw.nonneg hpos
  let r := w i / g i
  have hr : 0 < r := div_pos (hp i hi) hgi
  let k := Function.update (fun p => w p - r * g p) v r
  have add_site {E : Type} [AddCommMonoid E] (F : Pt → ℝ → E) :
      ∑ p ∈ insert v t, F p (k p) = F v r + ∑ p ∈ t, F p (w p - r * g p) := by
    rw [sum_insert hvt, show k v = r from Function.update_self ..]
    exact congrArg _ (sum_congr rfl fun p h => by simp [k, ne_of_mem_of_not_mem h hvt])
  have hnew : Combination (insert v t) k z (c + r * (Q v - plane O v)) := by
    constructor
    · intro p h
      rcases mem_insert.mp h with rfl | h
      · simpa [k] using hr.le
      · simpa [k, ne_of_mem_of_not_mem h hvt, r] using hk p h
    · rw [add_site (fun _ a => a), sum_sub_distrib, ← mul_sum, hw.mass, hg, mul_one,
        add_sub_cancel]
    · rw [add_site (fun p a => a • p)]
      simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hv', hw.proj, add_sub_cancel]
    · rw [add_site (fun p a => a * Q p)]
      simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, hq, hw.height]
      ring
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hr).mp
    ((le_add_iff_nonneg_right _).mp (hmin _ (insert_subset hv ht) _ _ hnew)))

private theorem triangle_of_support (hi : AffineIndependent ℝ ((↑) : t → Pt))
    (hs : affineSpan ℝ (t : Set Pt) = ⊤) : ∃ T : Triangle, T.vertices = t := by
  have hc : Fintype.card t = 3 := by
    simpa [finrank_euclideanSpace_fin] using
      hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp (by simpa using hs)
  let e := (Fintype.equivFinOfCardEq hc).symm
  let A : Affine.Simplex ℝ Pt 2 := ⟨_, hi.comp_embedding e.toEmbedding⟩
  refine ⟨⟨t, by simpa using hc, ⟨A.circumcenter, A.circumradius, A.circumradius_pos⟩, ?_⟩, rfl⟩
  intro p hp
  obtain ⟨i, he⟩ := e.surjective ⟨p, hp⟩
  rw [show p = A.points i from congrArg Subtype.val he.symm]
  exact A.dist_circumcenter_eq_circumradius i

theorem vertices_injective : Function.Injective Triangle.vertices := by
  intro T U he
  have ho := T.circumdisk_eq_of_vertices_subset_circle (O := U.circumdisk)
    (by rw [he]; exact U.on_circle)
  cases T
  cases U
  congr

theorem emptyTriples_finite (S : Finset Pt) : {T | EmptyTriple S T}.Finite := by
  apply Set.Finite.of_finite_image _ vertices_injective.injOn
  exact S.powerset.finite_toSet.subset (Set.image_subset_iff.mpr fun _ h => mem_powerset.mpr h.1)

private theorem dense_regular (S : Finset Pt) :
    Dense {z | ∀ t ⊆ S, z ∈ convexHull ℝ (t : Set Pt) → affineSpan ℝ (t : Set Pt) = ⊤} := by
  classical
  let L (t : Finset Pt) := affineSpan ℝ (t : Set Pt)
  let B := S.powerset.filter fun t => L t ≠ ⊤
  have hd : Dense (⋂ t ∈ (B : Set (Finset Pt)), (L t : Set Pt)ᶜ) := by
    rw [← Set.sInter_image]
    refine (B.finite_toSet.image _).dense_sInter (Set.forall_mem_image.mpr fun t _ =>
      (L t).isClosed_of_finiteDimensional.isOpen_compl) (Set.forall_mem_image.mpr fun t ht =>
      interior_eq_empty_iff_dense_compl.mp ?_)
    refine Set.not_nonempty_iff_eq_empty.mp fun h => (mem_filter.mp ht).2 ?_
    simpa using (L t).convex.interior_nonempty_iff_affineSpan_eq_top.mp h
  refine hd.mono fun z hz t ht hm => ?_
  by_contra hn
  exact Set.mem_iInter₂.mp hz t (mem_filter.mpr ⟨mem_powerset.mpr ht, hn⟩)
    (convexHull_subset_affineSpan _ hm)

theorem emptyTriple_cover (hs : affineSpan ℝ (S : Set Pt) = ⊤)
    (hz : z ∈ convexHull ℝ (S : Set Pt)) : ∃ T, EmptyTriple S T ∧ z ∈ T.region := by
  let U := ⋃ T ∈ {T | EmptyTriple S T}, T.region
  have hclosed : IsClosed U := (emptyTriples_finite S).isClosed_biUnion fun T _ => T.isClosed_region
  suffices z ∈ U by simpa only [U, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using this
  have hcl := (convex_convexHull ℝ (S : Set Pt)).closure_interior_eq_closure_of_nonempty_interior
    (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hs)
  have hz' : z ∈ closure (interior (convexHull ℝ (S : Set Pt))) := hcl.symm ▸ subset_closure hz
  refine closure_minimal (fun _ hp => closure_minimal ?_ hclosed
    ((dense_regular S).open_subset_closure_inter isOpen_interior hp)) hclosed hz'
  rintro q ⟨hq, hreg⟩
  obtain ⟨t, ht, w, c, hw, hpos, hi, hmin⟩ := exists_lowest_combination (interior_subset hq)
  have hm := mem_convexHull'.mpr ⟨w, hw.nonneg, hw.mass, hw.proj⟩
  have hspan := hreg t ht hm
  obtain ⟨T, rfl⟩ := triangle_of_support hi hspan
  exact Set.mem_iUnion₂.mpr ⟨T, emptyTriple_iff.mpr
    ⟨ht, test_site ht hw hpos hspan T.on_circle hmin⟩, hm⟩

end DelaunayChains.IntegerCoordinates
