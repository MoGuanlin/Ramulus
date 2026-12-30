module

public import DelaunayChains.MeshLimit.LiftingCells
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set

variable {S V : Finset Pt} {p z : Pt} {w u d : Pt → ℝ}

structure ConvexWeights (V : Finset Pt) (p : Pt) (w : Pt → ℝ) : Prop where
  nonneg : ∀ z ∈ V, 0 ≤ w z
  mass : ∑ z ∈ V, w z = 1
  barycenter : ∑ z ∈ V, w z • z = p

theorem mem_convexHull_iff_weights :
    p ∈ convexHull ℝ (V : Set Pt) ↔ ∃ w, ConvexWeights V p w := by
  rw [Finset.mem_convexHull']
  exact exists_congr fun _ => ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩,
    fun h => ⟨h.nonneg, h.mass, h.barycenter⟩⟩

theorem ConvexWeights.mem_convexHull (hw : ConvexWeights V p w) :
    p ∈ convexHull ℝ (V : Set Pt) :=
  mem_convexHull_iff_weights.mpr ⟨w, hw⟩

def liftCost (V : Finset Pt) (w : Pt → ℝ) : ℝ := ∑ z ∈ V, w z * J₂ z

def weightFiber (S : Finset Pt) (p : Pt) : Set (Pt → ℝ) :=
  Icc 0 ((S : Set Pt).indicator (fun _ => 1)) ∩
    ({w | ∑ z ∈ S, w z = 1} ∩ {w | ∑ z ∈ S, w z • z = p})

theorem isCompact_weightFiber (S : Finset Pt) (p : Pt) : IsCompact (weightFiber S p) := by
  apply isCompact_Icc.inter_right
  exact (isClosed_eq (continuous_finsetSum S fun z _ => continuous_apply z)
    continuous_const).inter (isClosed_eq
      (continuous_finsetSum S fun z _ => (continuous_apply z).smul continuous_const)
      continuous_const)

theorem ConvexWeights.extend (hw : ConvexWeights V p w) (hVS : V ⊆ S) :
    ∃ u ∈ weightFiber S p, liftCost S u = liftCost V w := by
  have hbound (z) (hz : z ∈ V) : w z ≤ 1 :=
    (Finset.single_le_sum hw.nonneg hz).trans_eq hw.mass
  refine ⟨(V : Set Pt).indicator w, ⟨⟨indicator_nonneg hw.nonneg, ?_⟩, ?_, ?_⟩, ?_⟩
  · refine le_trans ?_ (indicator_le_indicator_of_subset (Finset.coe_subset.mpr hVS)
      (fun _ => zero_le_one))
    exact fun z => indicator_le_indicator' (hbound z)
  · exact (Finset.sum_indicator_subset w hVS).trans hw.mass
  · exact (Finset.sum_indicator_subset_of_eq_zero w (fun z a => a • z) hVS
      (fun _ => zero_smul ℝ _)).trans hw.barycenter
  · exact Finset.sum_indicator_subset_of_eq_zero w (fun z a => a * J₂ z) hVS
      (fun _ => zero_mul _)

theorem exists_min_liftCost (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    ∃ w, ConvexWeights S p w ∧ ∀ ⦃U u⦄, U ⊆ S → ConvexWeights U p u →
      liftCost S w ≤ liftCost U u := by
  obtain ⟨v, hv⟩ := mem_convexHull_iff_weights.mp hp
  obtain ⟨v', hv', _⟩ := hv.extend (Finset.Subset.refl S)
  have hc : Continuous (liftCost S) :=
    continuous_finsetSum S fun z _ => (continuous_apply z).mul continuous_const
  obtain ⟨w, hw, hmin⟩ := (isCompact_weightFiber S p).exists_isMinOn ⟨v', hv'⟩ hc.continuousOn
  refine ⟨w, ⟨fun z _ => hw.1.1 z, hw.2.1, hw.2.2⟩, ?_⟩
  intro U u hUS hu
  obtain ⟨u', hu', he⟩ := hu.extend hUS
  exact (isMinOn_iff.mp hmin u' hu').trans_eq he

structure MinimalLift (S V : Finset Pt) (p : Pt) (w : Pt → ℝ) : Prop
    extends ConvexWeights V p w where
  subset : V ⊆ S
  cost_le : ∀ ⦃U u⦄, U ⊆ S → ConvexWeights U p u → liftCost V w ≤ liftCost U u
  card_le : ∀ ⦃U u⦄, U ⊆ S → ConvexWeights U p u → liftCost U u = liftCost V w →
    V.card ≤ U.card

theorem exists_minimalLift (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    ∃ V w, MinimalLift S V p w := by
  classical
  obtain ⟨v, hv, hmin⟩ := exists_min_liftCost hp
  let supports := S.powerset.filter fun V =>
    ∃ w, ConvexWeights V p w ∧ liftCost V w = liftCost S v
  have hS : S ∈ supports := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl S), v, hv, rfl⟩
  obtain ⟨V, hV, hcard⟩ := supports.exists_min_image Finset.card ⟨S, hS⟩
  obtain ⟨hVS, w, hw, he⟩ := Finset.mem_filter.mp hV
  refine ⟨V, w, hw, Finset.mem_powerset.mp hVS, ?_, ?_⟩
  · intro U u hUS hu
    exact he.trans_le (hmin hUS hu)
  · intro U u hUS hu hu'
    exact hcard U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUS, u, hu, hu'.trans he⟩)

theorem MinimalLift.pos_of_cost_le (h : MinimalLift S V p w) (hu : ConvexWeights V p u)
    (hle : liftCost V u ≤ liftCost V w) (hz : z ∈ V) : 0 < u z := by
  classical
  refine lt_of_le_of_ne (hu.nonneg z hz) fun he => ?_
  have hzero : u z = 0 := he.symm
  have hsmall : ConvexWeights (V.erase z) p u := by
    refine ⟨fun y hy => hu.nonneg y (Finset.mem_erase.mp hy).2,
      (Finset.sum_erase V hzero).trans hu.mass, ?_⟩
    exact (Finset.sum_erase V (f := fun y => u y • y) (a := z)
      (by rw [hzero, zero_smul])).trans hu.barycenter
  have heq : liftCost (V.erase z) u = liftCost V u :=
    Finset.sum_erase V (f := fun y => u y * J₂ y) (a := z) (by rw [hzero, zero_mul])
  exact (Finset.card_lt_card (Finset.erase_ssubset hz)).not_ge
    (h.card_le ((Finset.erase_subset z V).trans h.subset) hsmall
      (heq.trans (le_antisymm hle (h.cost_le h.subset hu))))

theorem MinimalLift.pos (h : MinimalLift S V p w) (z) (hz : z ∈ V) : 0 < w z :=
  h.pos_of_cost_le h.toConvexWeights le_rfl hz

theorem exists_descent_relation (h : ¬AffineIndependent ℝ ((↑) : V → Pt)) :
    ∃ d : Pt → ℝ, ∑ z ∈ V, d z = 0 ∧ ∑ z ∈ V, d z • z = 0 ∧
      0 ≤ liftCost V d ∧ ∃ z ∈ V, 0 < d z := by
  obtain ⟨d, hvec, hsum, hne⟩ := exists_nontrivial_relation_sum_zero_of_not_affine_ind h
  rcases le_total 0 (liftCost V d) with hc | hc
  · exact ⟨d, hsum, hvec, hc, Finset.exists_pos_of_sum_zero_of_exists_nonzero d hsum hne⟩
  obtain ⟨z, hz, hd⟩ := hne
  have hneg : ∑ y ∈ V, (-d) y = 0 := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hsum, neg_zero]
  refine ⟨-d, hneg, ?_, ?_, Finset.exists_pos_of_sum_zero_of_exists_nonzero (-d) hneg
    ⟨z, hz, neg_ne_zero.mpr hd⟩⟩
  · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hvec, neg_zero]
  · simpa only [liftCost, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using neg_nonneg.mpr hc

theorem exists_step_to_zero (hw : ∀ z ∈ V, 0 < w z) (hd : ∃ z ∈ V, 0 < d z) :
    ∃ t : ℝ, 0 < t ∧ (∀ z ∈ V, 0 ≤ (w - t • d) z) ∧ ∃ z ∈ V, (w - t • d) z = 0 := by
  obtain ⟨z, hz, hd⟩ := hd
  obtain ⟨a, ha, hmin⟩ := (V.filter fun y => 0 < d y).exists_min_image
    (fun y => w y / d y) ⟨z, Finset.mem_filter.mpr ⟨hz, hd⟩⟩
  obtain ⟨haV, hda⟩ := Finset.mem_filter.mp ha
  have ht := div_pos (hw a haV) hda
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨w a / d a, ht, ?_, a, haV, ?_⟩
  · intro y hy
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (d y) with hdy | hdy
    · exact (le_div_iff₀ hdy).mp (hmin y (Finset.mem_filter.mpr ⟨hy, hdy⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hdy).trans (hw y hy).le
  · rw [div_mul_cancel₀ _ hda.ne', sub_self]

theorem weightSum_sub_smul (V : Finset Pt) (w d : Pt → ℝ) (t : ℝ) :
    ∑ z ∈ V, (w - t • d) z = (∑ z ∈ V, w z) - t * ∑ z ∈ V, d z := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]

theorem moment_sub_smul (V : Finset Pt) (w d : Pt → ℝ) (t : ℝ) :
    ∑ z ∈ V, (w - t • d) z • z = (∑ z ∈ V, w z • z) - t • ∑ z ∈ V, d z • z := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
    Finset.sum_sub_distrib, Finset.smul_sum]

theorem liftCost_sub_smul (V : Finset Pt) (w d : Pt → ℝ) (t : ℝ) :
    liftCost V (w - t • d) = liftCost V w - t * liftCost V d := by
  simp only [liftCost, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem MinimalLift.independent (h : MinimalLift S V p w) :
    AffineIndependent ℝ ((↑) : V → Pt) := by
  by_contra hdep
  obtain ⟨d, hsum, hvec, hc, hd⟩ := exists_descent_relation hdep
  obtain ⟨t, ht, hnonneg, z, hz, he⟩ := exists_step_to_zero h.pos hd
  have hu : ConvexWeights V p (w - t • d) := by
    refine ⟨hnonneg, ?_, ?_⟩
    · rw [weightSum_sub_smul, h.mass, hsum, mul_zero, sub_zero]
    · rw [moment_sub_smul, h.barycenter, hvec, smul_zero, sub_zero]
  have hle : liftCost V (w - t • d) ≤ liftCost V w := by
    rw [liftCost_sub_smul]
    exact sub_le_self _ (mul_nonneg ht.le hc)
  exact (h.pos_of_cost_le hu hle hz).ne' he

theorem MinimalLift.card_le_three (h : MinimalLift S V p w) : V.card ≤ 3 := by
  have hc := h.independent.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rwa [Fintype.card_coe, finrank_euclideanSpace_fin] at hc

end DelaunayChains.MeshLimit
