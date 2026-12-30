module

public import DelaunayDirect.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Matrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases

public noncomputable section
namespace DelaunayDirect.RetentionBridge

open Filter Topology

private theorem eventually_mem_interior_basis {ι : Type*} [Fintype ι]
    (b : AffineBasis ι ℝ Pt) {z : Pt} (hz : z ∈ interior (convexHull ℝ (Set.range b))) :
    ∀ᶠ r : (ι → Pt) × Pt in 𝓝 (⇑b, z), r.2 ∈ interior (convexHull ℝ (Set.range r.1)) := by
  classical
  rw [b.interior_convexHull, Set.mem_ofPred_eq] at hz
  let A := fun r : (ι → Pt) × Pt => b.toMatrix r.1
  have hA : Continuous A := continuous_matrix fun i j =>
    (continuous_barycentric_coord b j).comp ((continuous_apply i).comp continuous_fst)
  have hd : ∀ᶠ r in 𝓝 (⇑b, z), 0 < (A r).det :=
    continuousAt_const.eventually_lt hA.matrix_det.continuousAt (by simp [A])
  let C := fun r : (ι → Pt) × Pt => (A r).transpose.cramer (b.coords r.2)
  have hC : Continuous C := hA.matrix_transpose.matrix_cramer
    (continuous_pi fun i => (continuous_barycentric_coord b i).comp continuous_snd)
  have hc : ∀ᶠ r in 𝓝 (⇑b, z), ∀ i, 0 < C r i := by
    apply eventually_all.mpr
    intro i
    refine continuousAt_const.eventually_lt ((continuous_apply i).comp hC).continuousAt ?_
    simpa [C, A] using hz i
  filter_upwards [hd, hc] with r hdet hpos
  have hunit : IsUnit (b.toMatrix r.1) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
  obtain ⟨hi, ht⟩ := (b.isUnit_toMatrix_iff r.1).mp hunit
  let b' : AffineBasis ι ℝ Pt := ⟨r.1, hi, ht⟩
  change r.2 ∈ interior (convexHull ℝ (Set.range b'))
  rw [b'.interior_convexHull, Set.mem_ofPred_eq]
  intro i
  have h : 0 < (b.toMatrix b').transpose.cramer (b.coords r.2) i := hpos i
  rw [← b.det_smul_coords_eq_cramer_coords, Pi.smul_apply, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left hdet).mp h

theorem eventually_segment_meets_interior {ι : Type*} {p : ι → Pt} {i j a b c : ι}
    (hn : ¬Collinear ℝ ({p a, p b, p c} : Set Pt))
    (h : ¬Disjoint (segment ℝ (p i) (p j))
      (interior (convexHull ℝ ({p a, p b, p c} : Set Pt)))) :
    ∀ᶠ q in 𝓝 p, ¬Disjoint (segment ℝ (q i) (q j))
      (interior (convexHull ℝ ({q a, q b, q c} : Set Pt))) := by
  obtain ⟨_, ⟨s, t, hs, ht, hst, rfl⟩, hz⟩ := Set.not_disjoint_iff.mp h
  let z := fun q : ι → Pt => s • q i + t • q j
  let v := fun q : ι → Pt => ![q a, q b, q c]
  have hv (q) : Set.range (v q) = ({q a, q b, q c} : Set Pt) := by
    unfold v
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
  have hi : AffineIndependent ℝ (v p) := affineIndependent_iff_not_collinear_set.mpr hn
  let B : AffineBasis (Fin 3) ℝ Pt := ⟨v p, hi,
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin])⟩
  have hzB : z p ∈ interior (convexHull ℝ (Set.range B)) := by
    change z p ∈ interior (convexHull ℝ (Set.range (v p)))
    rw [hv]
    exact hz
  have hcont : Continuous v := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_apply a
    · exact continuous_apply b
    · exact continuous_apply c
  have hpoint : Continuous z := by
    unfold z
    fun_prop
  have hlim := (hcont.tendsto p).prodMk_nhds (hpoint.tendsto p)
  filter_upwards [hlim.eventually (eventually_mem_interior_basis B hzB)] with q hq
  refine Set.not_disjoint_iff.mpr ⟨z q, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
  rw [← hv q]
  exact hq

end DelaunayDirect.RetentionBridge
