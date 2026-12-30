module

public import DelaunayDirect.GPMotion.QuadraticLift
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.Group.Indicator

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

variable {ι : Type*} [Fintype ι]

def feasibleWeights (p : ι → Pt) (x : Pt) : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = x}

def liftCost (p : ι → Pt) (w : ι → ℝ) : ℝ := ∑ i, w i * height (p i)

def lowerEnvelope (p : ι → Pt) (x : Pt) : ℝ :=
  sInf (liftCost p '' feasibleWeights p x)

def positiveSupport (w : ι → ℝ) : Finset ι := Finset.univ.filter fun i => 0 < w i

@[simp] theorem mem_positiveSupport {w : ι → ℝ} {i : ι} :
    i ∈ positiveSupport w ↔ 0 < w i := by simp [positiveSupport]

variable {p : ι → Pt} {x : Pt} {w d : ι → ℝ} {A : Set Pt}

theorem feasibleWeights_nonempty_iff :
    (feasibleWeights p x).Nonempty ↔ x ∈ convexHull ℝ (Set.range p) := by
  constructor
  · rintro ⟨w, hw, hs, hx⟩
    exact mem_convexHull_of_exists_fintype w p hw hs (fun i => Set.mem_range_self i) hx
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s, w, hw, hs, hx⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hx
    refine ⟨(s : Set ι).indicator w, Set.indicator_nonneg hw,
      (Finset.sum_indicator_subset w s.subset_univ).trans hs, ?_⟩
    rw [← Set.indicator_smul_left, Finset.sum_indicator_subset _ s.subset_univ, hx]

theorem exists_weight_extension (p : ι → Pt) (s : Set ι) [Fintype s] (v : s → ℝ) :
    ∃ d : ι → ℝ, (∀ i : s, d i = v i) ∧ (∀ j ∉ s, d j = 0) ∧
      ∑ j, d j = ∑ i, v i ∧ ∑ j, d j • p j = ∑ i : s, v i • p i := by
  classical
  let d : ι → ℝ := fun j => if hj : j ∈ s then v ⟨j, hj⟩ else 0
  have he (i : s) : d i = v i := dite_eq_left i.property
  have hz (j) (hj : j ∉ s) : d j = 0 := dite_eq_right hj
  refine ⟨d, he, hz, ?_, ?_⟩
  · exact (Fintype.sum_of_injective Subtype.val Subtype.val_injective v d
      (by rwa [Subtype.range_val]) (fun i => (he i).symm)).symm
  · symm
    refine Fintype.sum_of_injective (Subtype.val : s → ι) Subtype.val_injective _ _ ?_ ?_
    · rw [Subtype.range_val]
      exact fun j hj => by rw [hz j hj, zero_smul]
    · exact fun i => by rw [he i]

theorem mem_convexHull_of_feasibleWeights (hw : w ∈ feasibleWeights p x)
    (hA : ∀ i, 0 < w i → p i ∈ A) : x ∈ convexHull ℝ A := by
  have hz (i) (hi : i ∉ positiveSupport w) : w i = 0 :=
    (not_lt.mp (mt mem_positiveSupport.mpr hi)).antisymm (hw.1 i)
  have hs : ∑ i ∈ positiveSupport w, w i = 1 :=
    (Finset.sum_subset (positiveSupport w).subset_univ (fun i _ hi => hz i hi)).trans hw.2.1
  have hp : ∑ i ∈ positiveSupport w, w i • p i = x := by
    refine (Finset.sum_subset (positiveSupport w).subset_univ ?_).trans hw.2.2
    exact fun i _ hi => by rw [hz i hi, zero_smul]
  rw [← hp]
  exact (convex_convexHull ℝ A).sum_mem (fun i _ => hw.1 i) hs
    (fun i hi => subset_convexHull ℝ _ (hA i (mem_positiveSupport.mp hi)))

theorem exists_feasibleWeights_on (hA : A ⊆ Set.range p) (hx : x ∈ convexHull ℝ A) :
    ∃ w ∈ feasibleWeights p x, ∀ i, 0 < w i → p i ∈ A := by
  classical
  rw [← Set.image_preimage_eq_of_subset hA, Set.image_eq_range] at hx
  obtain ⟨v, hv, hs, hp⟩ := feasibleWeights_nonempty_iff.mpr hx
  obtain ⟨w, he, hz, hw, hwp⟩ := exists_weight_extension p (p ⁻¹' A) v
  refine ⟨w, ⟨fun i => ?_, hw.trans hs, hwp.trans hp⟩, fun i hi => ?_⟩
  · by_cases hi : p i ∈ A
    · exact (he ⟨i, hi⟩).symm ▸ hv ⟨i, hi⟩
    · exact (hz i hi).ge
  · exact by_contra fun h => hi.ne' (hz i h)

theorem isCompact_feasibleWeights (p : ι → Pt) (x : Pt) :
    IsCompact (feasibleWeights p x) := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · simp only [feasibleWeights, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  · rintro w ⟨hw, hs, _⟩
    refine ⟨hw, fun i => ?_⟩
    exact (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans_eq hs

theorem isLeast_lowerEnvelope (hx : x ∈ convexHull ℝ (Set.range p)) :
    IsLeast (liftCost p '' feasibleWeights p x) (lowerEnvelope p x) := by
  have hc : Continuous (liftCost p) := by
    unfold liftCost
    fun_prop
  obtain ⟨w, hw, hmin⟩ := (isCompact_feasibleWeights p x).exists_isMinOn
    (feasibleWeights_nonempty_iff.mpr hx) hc.continuousOn
  have h : IsLeast (liftCost p '' feasibleWeights p x) (liftCost p w) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact isMinOn_iff.mp hmin v hv
  rwa [lowerEnvelope, h.csInf_eq]

theorem lowerEnvelope_le (hw : w ∈ feasibleWeights p x) :
    lowerEnvelope p x ≤ liftCost p w :=
  (isLeast_lowerEnvelope (feasibleWeights_nonempty_iff.mp ⟨w, hw⟩)).2 ⟨w, hw, rfl⟩

structure MinimalWeights (p : ι → Pt) (x : Pt) (w : ι → ℝ) : Prop where
  feasible : w ∈ feasibleWeights p x
  optimal : liftCost p w = lowerEnvelope p x
  min_card : ∀ v ∈ feasibleWeights p x, liftCost p v = lowerEnvelope p x →
    (positiveSupport w).card ≤ (positiveSupport v).card

theorem exists_minimalWeights (hx : x ∈ convexHull ℝ (Set.range p)) :
    ∃ w, MinimalWeights p x w := by
  let A := {v ∈ feasibleWeights p x | liftCost p v = lowerEnvelope p x}
  have hA : A.Nonempty := (isLeast_lowerEnvelope hx).1
  let n := fun v : ι → ℝ => (positiveSupport v).card
  obtain ⟨hw, hc⟩ := Function.argminOn_mem n A hA
  exact ⟨_, hw, hc, fun v hv he => Function.argminOn_le n A (a := v) ⟨hv, he⟩⟩

theorem liftCost_sub_smul (p : ι → Pt) (w d : ι → ℝ) (t : ℝ) :
    liftCost p (w - t • d) = liftCost p w - t * liftCost p d := by
  simp only [liftCost, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem exists_feasible_step (hw : w ∈ feasibleWeights p x)
    (hs : ∑ i, d i = 0) (hp : ∑ i, d i • p i = 0)
    (hpos : ∀ i, 0 < d i → 0 < w i) (hne : ∃ i, d i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ w - t • d ∈ feasibleWeights p x ∧
      ∃ i, 0 < w i ∧ (w - t • d) i = 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero d hs (by simpa using hne)
  obtain ⟨k, hk, hmin⟩ := (positiveSupport d).exists_min_image (fun i => w i / d i)
    ⟨j, mem_positiveSupport.mpr hj⟩
  have hd := mem_positiveSupport.mp hk
  let t := w k / d k
  have ht : 0 < t := div_pos (hpos k hd) hd
  refine ⟨t, ht, ⟨fun i => ?_, ?_, ?_⟩, k, hpos k hd, ?_⟩
  · change 0 ≤ w i - t * d i
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (d i) with hi | hi
    · exact (le_div_iff₀ hi).mp (hmin i (mem_positiveSupport.mpr hi))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hi).trans (hw.1 i)
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hs, hw.2.1, mul_zero, sub_zero]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hp, hw.2.2, smul_zero, sub_zero]
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd.ne').symm

theorem liftCost_nonpos_of_variation (hw : w ∈ feasibleWeights p x)
    (hc : liftCost p w = lowerEnvelope p x) (hs : ∑ i, d i = 0)
    (hp : ∑ i, d i • p i = 0) (hpos : ∀ i, 0 < d i → 0 < w i) :
    liftCost p d ≤ 0 := by
  by_cases hne : ∃ i, d i ≠ 0
  · obtain ⟨t, ht, hv, _⟩ := exists_feasible_step hw hs hp hpos hne
    have h := hc.le.trans (lowerEnvelope_le hv)
    rw [liftCost_sub_smul, le_sub_self_iff] at h
    exact le_of_not_gt fun hcost => h.not_gt (mul_pos ht hcost)
  · push Not at hne
    simp [liftCost, hne]

theorem liftCost_eq_zero_of_dependence (hw : w ∈ feasibleWeights p x)
    (hc : liftCost p w = lowerEnvelope p x) (hs : ∑ i, d i = 0)
    (hp : ∑ i, d i • p i = 0) (hsupp : ∀ i, d i ≠ 0 → 0 < w i) :
    liftCost p d = 0 := by
  refine le_antisymm (liftCost_nonpos_of_variation hw hc hs hp (fun i hi => hsupp i hi.ne')) ?_
  have h := liftCost_nonpos_of_variation hw hc (d := -d) (by simp [hs])
    (by simp [neg_smul, hp]) (fun i hi => hsupp i (neg_ne_zero.mp hi.ne'))
  simpa [liftCost, neg_mul] using h

theorem MinimalWeights.eq_zero_of_relation (hw : MinimalWeights p x w)
    (hs : ∑ i, d i = 0) (hp : ∑ i, d i • p i = 0)
    (hsupp : ∀ i, d i ≠ 0 → 0 < w i) (i : ι) : d i = 0 := by
  by_contra hi
  obtain ⟨t, _, hv, k, hk, he⟩ := exists_feasible_step hw.feasible hs hp
    (fun j hj => hsupp j hj.ne') ⟨i, hi⟩
  have hc : liftCost p (w - t • d) = lowerEnvelope p x := by
    rw [liftCost_sub_smul, liftCost_eq_zero_of_dependence hw.feasible hw.optimal hs hp hsupp,
      mul_zero, sub_zero, hw.optimal]
  refine (hw.min_card _ hv hc).not_gt (Finset.card_lt_card ⟨?_, ?_⟩)
  · intro j hj
    by_cases hd : d j = 0
    · simpa [hd] using hj
    · exact mem_positiveSupport.mpr (hsupp j hd)
  · intro h
    exact (mem_positiveSupport.mp (h (mem_positiveSupport.mpr hk))).ne' he

theorem MinimalWeights.affineIndepOn (hw : MinimalWeights p x w) :
    AffineIndepOn ℝ p (positiveSupport w : Set ι) := by
  rw [AffineIndepOn, affineIndependent_iff_of_fintype]
  intro v hs hp i
  rw [Finset.weightedVSub_eq_linear_combination _ hs] at hp
  obtain ⟨d, he, hz, hd, hdp⟩ := exists_weight_extension p _ v
  rw [← he i]
  exact hw.eq_zero_of_relation (hd.trans hs) (hdp.trans hp)
    (fun j hj => mem_positiveSupport.mp (by_contra fun hn => hj (hz j hn))) i

theorem MinimalWeights.card_le_three (hw : MinimalWeights p x w) :
    (positiveSupport w).card ≤ 3 := by
  have hi : AffineIndependent ℝ (fun i : positiveSupport w => p i) := hw.affineIndepOn
  have h := hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  rw [Fintype.card_coe, finrank_euclideanSpace_fin] at h
  exact h

theorem MinimalWeights.card_eq_three [Nontrivial ι] (hw : MinimalWeights p x w)
    (hx : ∀ i j, i ≠ j → x ∉ affineSpan ℝ ({p i, p j} : Set Pt)) :
    (positiveSupport w).card = 3 := by
  classical
  refine hw.card_le_three.antisymm (le_of_not_gt fun hlt => ?_)
  have htwo : (positiveSupport w).card ≤ 2 := Nat.le_of_lt_succ hlt
  obtain ⟨s, hsub, hs⟩ := Finset.exists_superset_card_eq htwo Fintype.one_lt_card
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
  refine hx i j hij (convexHull_subset_affineSpan _
    (mem_convexHull_of_feasibleWeights hw.feasible ?_))
  intro k hk
  have h := hsub (mem_positiveSupport.mpr hk)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> simp

end DelaunayDirect.GPMotion
