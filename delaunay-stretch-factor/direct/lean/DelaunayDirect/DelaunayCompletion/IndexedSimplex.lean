module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

variable {ι : Type*} {s t : Finset ι} {w : ι → ℝ}

def simplex (s : Finset ι) : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∀ i ∉ s, w i = 0) ∧ ∑ i ∈ s, w i = 1}

theorem simplex_mono (h : s ⊆ t) : simplex s ⊆ simplex t := by
  intro w hw
  refine ⟨hw.1, fun i hi => hw.2.1 i (fun his => hi (h his)), ?_⟩
  exact (Finset.sum_subset h (fun i _ hi => hw.2.1 i hi)).symm.trans hw.2.2

theorem convex_simplex (s : Finset ι) : Convex ℝ (simplex s) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_, ?_⟩
  · intro i hi
    simp [hu.2.1 i hi, hv.2.1 i hi]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu.2.2, hv.2.2, mul_one, hab]

section
variable [DecidableEq ι] {x : ι}

theorem simplex_inter (s t : Finset ι) : simplex s ∩ simplex t = simplex (s ∩ t) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (simplex_mono Finset.inter_subset_left)
    (simplex_mono Finset.inter_subset_right))
  rintro w ⟨hs, ht⟩
  have hz (i : ι) (hi : i ∉ s ∩ t) : w i = 0 := by
    by_cases his : i ∈ s
    · exact ht.2.1 i fun hit => hi (Finset.mem_inter.mpr ⟨his, hit⟩)
    · exact hs.2.1 i his
  exact ⟨hs.1, hz, (Finset.sum_subset Finset.inter_subset_left
    (fun i _ hi => hz i hi)).trans hs.2.2⟩

def basisVertex (x : ι) : ι → ℝ := Pi.single x 1

theorem basisVertex_affineIndependent : AffineIndependent ℝ (basisVertex (ι := ι)) :=
  (Pi.linearIndependent_single_one ι ℝ).affineIndependent

@[simp] theorem basisVertex_mem_simplex : basisVertex x ∈ simplex s ↔ x ∈ s := by
  constructor
  · intro h
    by_contra hx
    simpa [basisVertex] using h.2.1 x hx
  · intro hx
    refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
    · by_cases h : i = x <;> simp [basisVertex, h]
    · have hix : i ≠ x := fun e => hi (e ▸ hx)
      simp [basisVertex, hix]
    · simp [basisVertex, Pi.single_apply, hx]

theorem sum_basisVertex (hw : w ∈ simplex s) : ∑ i ∈ s, w i • basisVertex i = w := by
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVertex, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  exact ite_eq_left_iff.mpr fun hj => (hw.2.1 j hj).symm

theorem simplex_eq_convexHull (s : Finset ι) :
    simplex s = convexHull ℝ (basisVertex '' (s : Set ι)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_simplex s))
  · intro w hw
    rw [← sum_basisVertex hw]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2.2
      (fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    exact basisVertex_mem_simplex.mpr hi

end

theorem isCompact_simplex (s : Finset ι) : IsCompact (simplex s) := by
  classical
  rw [simplex_eq_convexHull]
  exact (s.finite_toSet.image basisVertex).isCompact_convexHull ℝ

theorem isClosed_simplex (s : Finset ι) : IsClosed (simplex s) :=
  (isCompact_simplex s).isClosed

@[simp] theorem simplex_eq_empty_iff : simplex s = ∅ ↔ s = ∅ := by
  classical
  simp [simplex_eq_convexHull]

@[simp] theorem simplex_empty : simplex (∅ : Finset ι) = ∅ := simplex_eq_empty_iff.mpr rfl

variable [DecidableEq ι] {x y : ι}

theorem disjoint_simplex_iff : Disjoint (simplex s) (simplex t) ↔ Disjoint s t := by
  rw [Set.disjoint_iff_inter_eq_empty, simplex_inter, simplex_eq_empty_iff,
    Finset.disjoint_iff_inter_eq_empty]

@[simp] theorem simplex_singleton (x : ι) : simplex {x} = {basisVertex x} := by
  simp [simplex_eq_convexHull]

theorem simplex_pair (x y : ι) :
    simplex {x, y} = segment ℝ (basisVertex x) (basisVertex y) := by
  rw [simplex_eq_convexHull, Finset.coe_insert, Finset.coe_singleton, Set.image_pair,
    convexHull_pair]

def edgeParam (h : x ≠ y) : unitInterval ≃ₜ segment ℝ (basisVertex x) (basisVertex y) :=
  let p := Path.segment (basisVertex x) (basisVertex y)
  have hi : Function.Injective p :=
    Path.segment_injective_of_ne (basisVertex_affineIndependent.injective.ne h)
  (p.continuous.isClosedEmbedding hi).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (Path.range_segment _ _))

theorem edgeParam_apply (h : x ≠ y) (u : unitInterval) :
    (edgeParam h u).val = Path.segment (basisVertex x) (basisVertex y) u := rfl

@[simp] theorem edgeParam_zero (h : x ≠ y) : (edgeParam h 0).val = basisVertex x :=
  (Path.segment _ _).source

@[simp] theorem edgeParam_one (h : x ≠ y) : (edgeParam h 1).val = basisVertex y :=
  (Path.segment _ _).target

theorem edgeParam_reverse (h : x ≠ y) (u : unitInterval) :
    (edgeParam h.symm u).val = (edgeParam h (unitInterval.symm u)).val := by
  rw [edgeParam_apply, edgeParam_apply, ← Path.segment_symm]
  rfl

end DelaunayDirect.DelaunayCompletion.IndexedFaces
