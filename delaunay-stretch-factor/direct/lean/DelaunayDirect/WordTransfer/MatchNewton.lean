import DelaunayDirect.WordTransfer.MatchContraction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace DelaunayDirect.WordTransfer.Match

open DirectModel Function Set

noncomputable section

theorem row_apply (a b c : ℝ) (z : Triple) :
    row a b c z = a * z.1 + b * z.2.1 + c * z.2.2 := rfl

theorem norm_row_le (r : Row) (z : Triple) : ‖r z‖ ≤ rowSum r * ‖z‖ := by
  have he : r z = z.1 • r (1, 0, 0) + z.2.1 • r (0, 1, 0) + z.2.2 • r (0, 0, 1) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  have hx := (norm_fst_le z.2).trans (norm_snd_le z)
  have hy := (norm_snd_le z.2).trans (norm_snd_le z)
  rw [he, rowSum, mul_comm, mul_add, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le z) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem opNorm_le_maxRowSum (A : Operator) : ‖A‖ ≤ maxRowSum A := by
  refine A.opNorm_le_bound (by unfold maxRowSum rowSum; positivity) fun z => ?_
  rw [Prod.norm_def, Prod.norm_def, maxRowSum, max_mul_of_nonneg _ _ (norm_nonneg z),
    max_mul_of_nonneg _ _ (norm_nonneg z)]
  exact max_le_max (norm_row_le (coordC.comp A) z)
    (max_le_max (norm_row_le (coordX.comp A) z) (norm_row_le (coordY.comp A) z))

variable {J : Operator}

theorem JacobianBound.norm_lt (h : JacobianBound J) :
    ‖ContinuousLinearMap.id ℝ Triple - Y.comp J‖ < 1 / 5 :=
  (opNorm_le_maxRowSum _).trans_lt h

theorem JacobianBound.injective_comp (h : JacobianBound J) : Injective (Y.comp J) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have he := ContinuousLinearMap.le_of_opNorm_le _ h.norm_lt.le v
  change ‖v - (Y.comp J) v‖ ≤ 1 / 5 * ‖v‖ at he
  rw [hv, sub_zero] at he
  exact norm_le_zero_iff.mp (by linarith only [he])

theorem JacobianBound.bijective_Y (h : JacobianBound J) : Bijective Y := by
  have hcomp : Surjective (Y ∘ J) :=
    LinearMap.surjective_of_injective (f := (Y.comp J).toLinearMap) h.injective_comp
  have hs : Surjective Y := hcomp.of_comp
  exact ⟨(LinearMap.injective_iff_surjective (f := Y.toLinearMap)).mpr hs, hs⟩

theorem convex_boxE : Convex ℝ boxE :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

def newton (F : Triple → Triple) (z : Triple) : Triple := z - Y (F z)

variable {F : Triple → Triple} {D : Triple → Operator}

theorem newton_fixed_iff (hY : Injective Y) (z : Triple) :
    newton F z = z ↔ F z = 0 := by
  rw [newton, sub_eq_self, map_eq_zero_iff Y hY]

theorem newton_dist (F : Triple → Triple) (z : Triple) :
    dist (newton F z) z = ‖Y (F z)‖ := by
  rw [dist_eq_norm, newton, sub_sub_cancel_left, norm_neg]

theorem newton_lipschitz (hd : ∀ z ∈ boxE, HasFDerivWithinAt F (D z) boxE z)
    (hJ : ∀ z ∈ boxE, JacobianBound (D z)) :
    LipschitzOnWith (1 / 5) (newton F) boxE := by
  have hT (z) (hz : z ∈ boxE) : HasFDerivWithinAt (newton F)
      (ContinuousLinearMap.id ℝ Triple - Y.comp (D z)) boxE z :=
    (hasFDerivWithinAt_id z boxE).sub (Y.comp_hasFDerivWithinAt (hd z hz))
  apply convex_boxE.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hT
  intro z hz
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  exact (hJ z hz).norm_lt.le

theorem zero_in_boxE (hd : ∀ z ∈ boxE, HasFDerivWithinAt F (D z) boxE z)
    (hJ : ∀ z ∈ boxE, JacobianBound (D z)) (hm : DisplacementBound (F m)) :
    ∃ p ∈ interior boxE, F p = 0 ∧ (∀ z ∈ boxE, F z = 0 → z = p) ∧
      dist p m < ρ / 8 ∧ C_lo15 < p.1 ∧ p.1 < C_hi15 := by
  have hY := (hJ m m_mem_boxE).bijective_Y.1
  obtain ⟨p, hp, he, hu, hb⟩ := fixedPoint_in_boxE (newton_lipschitz hd hJ)
    (by rw [newton_dist]; exact hm)
  exact ⟨p, hp, (newton_fixed_iff hY p).mp he,
    fun z hz h => hu z hz ((newton_fixed_iff hY z).mpr h), hb⟩

end

end DelaunayDirect.WordTransfer.Match
