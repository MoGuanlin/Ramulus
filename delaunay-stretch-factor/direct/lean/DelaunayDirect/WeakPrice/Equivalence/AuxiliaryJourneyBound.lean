module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourneyCharge
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryThreshold

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set

variable {n M B B' : ℕ} {i j : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ} {Z : ℂ}

namespace AuxiliaryDevelopment

variable {D : AuxiliaryDevelopment n} {x y : D.boundary.Vertex}

theorem TransversePortion.d_H_le_auxiliarySupremum_pred_mul_dist
    (P : D.TransversePortion i j p x y) (h : D.StrictlyLegal) (hM : 3 ≤ M)
    (hm : j.val - i.val < n) (hB : D.boundary.charge M ≤ B')
    (hb : BddAbove (auxiliaryDistances M (B' - 1))) :
    D.boundary.d_H D.develop x y ≤
      auxiliarySupremum M (B' - 1) * dist (p i.castSucc) (p j.succ) :=
  (P.d_H_le_test_distance_mul h).trans (mul_le_mul_of_nonneg_right
    (P.test_distance_le_auxiliarySupremum_pred h hM hm hB hb) dist_nonneg)

theorem ShortestCornerJourney.d_H_le_of_proper_block
    (g : D.ShortestCornerJourney i j p x y) (h : D.StrictlyLegal) (hM : 3 ≤ M)
    (hm : j.val - i.val < n) (hB : D.boundary.charge M ≤ B')
    (hb : BddAbove (auxiliaryDistances M (B' - 1))) :
    D.boundary.d_H D.develop x y ≤ auxiliarySupremum M (B' - 1) * journeyLength i j p := by
  apply g.d_H_le_of_transverse_portions (one_le_auxiliarySupremum hb)
  intro k l hik hlj u v g' ho hne ht
  have P : D.TransversePortion k l p u v := ⟨g', ho, hne, ht⟩
  exact P.d_H_le_auxiliarySupremum_pred_mul_dist h hM (by omega) hB hb

end AuxiliaryDevelopment

open AuxiliaryDevelopment

theorem AuxiliaryTest.distance_le_of_endpoint (T : AuxiliaryTest n) (hM : 3 ≤ M)
    (hB : T.boundary.charge M ≤ B') (hb : BddAbove (auxiliaryDistances M (B' - 1)))
    (hp : p ∈ T.fullJourneys)
    (hv : p r.castSucc.succ = (T.separator r).L ∨ p r.castSucc.succ = (T.separator r).U) :
    T.distance ≤ auxiliarySupremum M (B' - 1) * journeyLength 0 (Fin.last n) p := by
  obtain ⟨v, _, _, q, s, hq, hs, hle⟩ := T.exists_shortestCorner_split_of_endpoint hp hv
  have hl := hq.d_H_le_of_proper_block T.strictlyLegal hM r.isLt hB hb
  have hr := hs.d_H_le_of_proper_block T.strictlyLegal hM
    (Nat.sub_lt (Nat.zero_lt_of_lt r.isLt) (Nat.succ_pos r.val)) hB hb
  refine (T.boundary.d_H_triangle T.develop _ v _).trans ((add_le_add hl hr).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hle (zero_le_one.trans (one_le_auxiliarySupremum hb))

namespace AuxiliaryDevelopment

theorem journeyLength_update_sub (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (p : Fin (n + 2) → ℂ) (Z : ℂ) :
    journeyLength i j (Function.update p r.castSucc.succ Z) - journeyLength i j p =
      journeyLength r.castSucc r.succ (Function.update p r.castSucc.succ Z) -
        journeyLength r.castSucc r.succ p := by
  unfold journeyLength
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc hi hj) fun k _ hk => ?_
  have hl : k.castSucc ≠ r.castSucc.succ := (Fin.castSucc_injective _).ne
    (show k ≠ r.succ from fun e => hk (e.symm ▸ Finset.right_mem_Icc.mpr r.castSucc_le_succ))
  have hr : k.succ ≠ r.castSucc.succ := (Fin.succ_injective _).ne
    (fun e => hk (e.symm ▸ Finset.left_mem_Icc.mpr r.castSucc_le_succ))
  rw [Function.update_of_ne hl, Function.update_of_ne hr, sub_self]

theorem abs_journeyLength_update_sub_le (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (p : Fin (n + 2) → ℂ) (Z : ℂ) :
    |journeyLength i j (Function.update p r.castSucc.succ Z) - journeyLength i j p| ≤
      2 * dist Z (p r.castSucc.succ) := by
  have hc := internal_cut_mem (r := r) le_rfl le_rfl
  rw [journeyLength_update_sub hi hj, journeyLength_pair, journeyLength_pair,
    Function.update_self, Function.update_of_ne hc.1.ne, Function.update_of_ne hc.2.ne',
    dist_comm (p r.castSucc.castSucc) Z, dist_comm (p r.castSucc.castSucc) (p r.castSucc.succ),
    add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (abs_dist_sub_le _ _ _) (abs_dist_sub_le _ _ _))

variable (D : AuxiliaryDevelopment n)

theorem update_mem_fullJourneys_iff (hp : p ∈ D.fullJourneys) :
    Function.update p r.castSucc.succ Z ∈ D.fullJourneys ↔
      Z ∈ segment ℝ (D.separator r).L (D.separator r).U := by
  have ha := internal_cut_mem (Fin.zero_le r.castSucc) r.succ.le_last
  unfold fullJourneys journeyMarks at hp ⊢
  rw [update_mem_pi_iff_of_mem hp, ite_eq_right ha.1.not_ge, ite_eq_right ha.2.not_ge,
    D.closedCut_internal]
  simp

theorem journeyLength_update_axisMarks_le (r : Fin n) (Z : ℂ) :
    journeyLength 0 (Fin.last n) (Function.update D.axisMarks r.castSucc.succ Z) ≤
      1 + 2 * dist Z (D.separator r).u := by
  have h := abs_journeyLength_update_sub_le (Fin.zero_le r.castSucc) r.succ.le_last D.axisMarks Z
  rw [D.journeyLength_axisMarks, axisMarks, D.mark_internal] at h
  exact sub_le_iff_le_add'.mp (le_of_abs_le h)

end AuxiliaryDevelopment

variable {r₀ : ℝ} {T : AuxiliaryTest n}

def separatorClearance (M B : ℕ) (r₀ : ℝ) : ℝ :=
  (r₀ / auxiliarySupremum M (leastBudget M B - 1) - 1) / 2

theorem IsAuxiliaryThreshold.separatorClearance_pos (hr : IsAuxiliaryThreshold M B r₀)
    (hw : weakPrices.Nonempty) : 0 < separatorClearance M B r₀ := by
  have hpos := zero_lt_one.trans_le (one_le_auxiliarySupremum
    (bddAbove_auxiliaryDistances hw M (leastBudget M B - 1)))
  exact half_pos (sub_pos.mpr ((one_lt_div hpos).mpr hr.previous_lt))

theorem journeyLength_ge_of_endpoint (hw : weakPrices.Nonempty) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀) (hp : p ∈ T.fullJourneys)
    (hv : p r.castSucc.succ = (T.separator r).L ∨ p r.castSucc.succ = (T.separator r).U) :
    1 + 2 * separatorClearance M B r₀ ≤ journeyLength 0 (Fin.last n) p := by
  have hb := bddAbove_auxiliaryDistances hw M (leastBudget M B - 1)
  have hpos := zero_lt_one.trans_le (one_le_auxiliarySupremum hb)
  rw [separatorClearance, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel, div_le_iff₀ hpos,
    mul_comm]
  exact hT.2.trans (T.distance_le_of_endpoint hM hT.1 hb hp hv)

theorem separatorClearance_le_dist (hw : weakPrices.Nonempty) (hM : 3 ≤ M)
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (hv : Z = (T.separator r).L ∨ Z = (T.separator r).U) :
    separatorClearance M B r₀ ≤ dist Z (T.separator r).u := by
  have hp := (T.update_mem_fullJourneys_iff (r := r) (Z := Z) T.axisMarks_mem_fullJourneys).mpr
    (hv.elim (fun h => h.symm ▸ left_mem_segment ℝ _ _)
      (fun h => h.symm ▸ right_mem_segment ℝ _ _))
  have hl := journeyLength_ge_of_endpoint (r := r) hw hM hT hp (by rwa [Function.update_self])
  have h := hl.trans (T.journeyLength_update_axisMarks_le r Z)
  rwa [add_le_add_iff_left, mul_le_mul_iff_right₀ zero_lt_two] at h

theorem IsAuxiliaryThreshold.separator_separation (hr : IsAuxiliaryThreshold M B r₀)
    (hw : weakPrices.Nonempty) (hM : 3 ≤ M) (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀)
    (r : Fin n) :
    0 < separatorClearance M B r₀ ∧
      separatorClearance M B r₀ ≤ dist (T.separator r).L (T.separator r).u ∧
      separatorClearance M B r₀ ≤ dist (T.separator r).U (T.separator r).u :=
  ⟨hr.separatorClearance_pos hw, separatorClearance_le_dist hw hM hT (.inl rfl),
    separatorClearance_le_dist hw hM hT (.inr rfl)⟩

end DelaunayDirect.SaturatedPrice
