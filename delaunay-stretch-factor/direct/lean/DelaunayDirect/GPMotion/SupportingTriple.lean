module

public import DelaunayDirect.GPMotion.EnvelopeContacts
import Mathlib.Geometry.Euclidean.Circumcenter

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

def polygonPlanes (S : Set Pt) : Set LiftPlane :=
  {L | L.Below S ∧ ∃ a b c, a ∈ L.contacts S ∧ b ∈ L.contacts S ∧ c ∈ L.contacts S ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c}

variable {ι : Type*} {p : ι → Pt}

theorem LiftPlane.exists_through [Finite ι] [Nonempty ι] (hp : AffineIndependent ℝ p) :
    ∃ L : LiftPlane, ∀ i, L.eval (p i) = height (p i) := by
  obtain ⟨O, ⟨_, hO⟩, _⟩ := hp.existsUnique_dist_eq
  refine ⟨radial O.center O.radius, fun i => ?_⟩
  have hi : dist (p i) O.center = O.radius := hO (Set.mem_range_self i)
  rw [eq_comm, ← sub_eq_zero, radial_slack, hi, sub_self]

variable [Fintype ι] {x : Pt} {w v : ι → ℝ}

theorem liftCost_le_height_of_affine_coords (hw : w ∈ feasibleWeights p x)
    (hc : liftCost p w = lowerEnvelope p x) (j : ι)
    (hs : ∑ i, v i = 1) (hp : ∑ i, v i • p i = p j)
    (hpos : ∀ i, 0 < v i → 0 < w i) : liftCost p v ≤ height (p j) := by
  classical
  let d (i : ι) := v i - if i = j then 1 else 0
  have hsum : ∑ i, d i = 0 := by simp [d, Finset.sum_sub_distrib, hs]
  have hpoint : ∑ i, d i • p i = 0 := by
    simp [d, sub_smul, ite_smul, Finset.sum_sub_distrib, hp]
  have hdecr (i) (hi : 0 < d i) : 0 < w i :=
    hpos i (hi.trans_le (sub_le_self _ (by split <;> simp)))
  have h := liftCost_nonpos_of_variation hw hc hsum hpoint hdecr
  simpa [liftCost, d, sub_mul, ite_mul, Finset.sum_sub_distrib, sub_nonpos] using h

theorem LiftPlane.below_of_minimizer {L : LiftPlane} (hw : w ∈ feasibleWeights p x)
    (hc : liftCost p w = lowerEnvelope p x)
    (hspan : affineSpan ℝ (Set.range fun i : positiveSupport w => p i) = ⊤)
    (hL : ∀ i : positiveSupport w, L.eval (p i) = height (p i)) :
    L.Below (Set.range p) := by
  rintro _ ⟨j, rfl⟩
  have hj : p j ∈ affineSpan ℝ (Set.range fun i : positiveSupport w => p i) := by
    rw [hspan]
    exact AffineSubspace.mem_top ℝ Pt _
  obtain ⟨u, hu, huj⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hj
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hu] at huj
  obtain ⟨v, _, hz, hv, hvp⟩ := exists_weight_extension p (positiveSupport w : Set ι) u
  have hs := hv.trans hu
  have hp := hvp.trans huj.symm
  have hsupp (i) (hi : v i ≠ 0) : i ∈ positiveSupport w :=
    by_contra fun hn => hi (hz i hn)
  calc
    L.eval (p j) = ∑ i, v i * L.eval (p i) := by rw [← hp, eval_sum _ _ hs]
    _ = liftCost p v := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : v i = 0
      · rw [hi, zero_mul, zero_mul]
      · rw [hL ⟨i, hsupp i hi⟩]
    _ ≤ height (p j) := liftCost_le_height_of_affine_coords hw hc j hs hp
      fun i hi => mem_positiveSupport.mp (hsupp i hi.ne')

theorem MinimalWeights.exists_polygonPlane (hw : MinimalWeights p x w)
    (hc : (positiveSupport w).card = 3) :
    ∃ L ∈ polygonPlanes (Set.range p), ∀ i, 0 < w i → p i ∈ L.contacts (Set.range p) := by
  let q : positiveSupport w → Pt := fun i => p i
  have hi : AffineIndependent ℝ q := hw.affineIndepOn
  have hcard : Fintype.card (positiveSupport w) = 3 := (Fintype.card_coe _).trans hc
  have hspan := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by rw [hcard, finrank_euclideanSpace_fin])
  have hthree : 2 < Fintype.card (positiveSupport w) := by rw [hcard]; decide
  obtain ⟨i, j, k, hij, hik, hjk⟩ := Fintype.two_lt_card_iff.mp hthree
  have : Nonempty (positiveSupport w) := ⟨i⟩
  obtain ⟨L, hL⟩ := LiftPlane.exists_through hi
  have hmem (a : positiveSupport w) : q a ∈ L.contacts (Set.range p) :=
    ⟨Set.mem_range_self _, hL a⟩
  exact ⟨L, ⟨LiftPlane.below_of_minimizer hw.feasible hw.optimal hspan hL,
    q i, q j, q k, hmem i, hmem j, hmem k, hi.injective.ne hij, hi.injective.ne hik,
    hi.injective.ne hjk⟩, fun a ha => hmem ⟨a, mem_positiveSupport.mpr ha⟩⟩

theorem exists_polygonPlane_off_pair_lines [Nontrivial ι] (hx : x ∈ convexHull ℝ (Set.range p))
    (hoff : ∀ i j, i ≠ j → x ∉ affineSpan ℝ ({p i, p j} : Set Pt)) :
    ∃ L ∈ polygonPlanes (Set.range p), x ∈ convexHull ℝ (L.contacts (Set.range p)) := by
  obtain ⟨w, hw⟩ := exists_minimalWeights hx
  obtain ⟨L, hL, hmem⟩ := hw.exists_polygonPlane (hw.card_eq_three hoff)
  exact ⟨L, hL, mem_convexHull_of_feasibleWeights hw.feasible hmem⟩

end DelaunayDirect.GPMotion
