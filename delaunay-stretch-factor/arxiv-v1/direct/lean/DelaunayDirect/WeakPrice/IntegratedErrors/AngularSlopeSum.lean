module

public import DelaunayDirect.WeakPrice.IntegratedErrors.CellPartials
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

namespace Grid

variable {n : ℕ}

theorem sum_forwardSlope_unitNode (g : Fin (n + 1) → ℝ) :
    1 / (n : ℝ) * ∑ i, forwardSlope unitNode g i = g (Fin.last n) - g 0 := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : Fin n, (g i.succ - g i.castSucc) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [forwardSlope, unitNode_step]
      exact mul_div_cancel₀ _ (one_div_pos.mpr (Nat.cast_pos.mpr i.pos)).ne'
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

variable (F : Node n → ℝ) (j h : Fin n) (b : EdgeChoice)

theorem sum_cellT_eq :
    1 / (n : ℝ) * ∑ i, cellT F (i, j, h) b =
      F (Fin.last n, endpoint j b.1, endpoint h b.2) -
        F (0, endpoint j b.1, endpoint h b.2) :=
  sum_forwardSlope_unitNode fun i => F (i, endpoint j b.1, endpoint h b.2)

private theorem abs_eq_add_twice_negPart (T : ℝ) : |T| = T + 2 * max (-T) 0 := by
  rw [add_comm, ← sub_eq_iff_eq_add, abs_sub_eq_two_nsmul_negPart, two_nsmul, two_mul]
  rfl

theorem sum_abs_cellT_eq :
    1 / (n : ℝ) * ∑ i, |cellT F (i, j, h) b| =
      F (Fin.last n, endpoint j b.1, endpoint h b.2) -
        F (0, endpoint j b.1, endpoint h b.2) +
        2 / (n : ℝ) * ∑ i, max (-cellT F (i, j, h) b) 0 := by
  simp_rw [abs_eq_add_twice_negPart, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_add, sum_cellT_eq]
  ring

theorem sum_transverseArea (hn : 0 < n) :
    ∑ _q : Fin n × Fin n, 2 / (n : ℝ) ^ 2 = 2 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  field_simp

theorem sum_cellVolume_mul_eq (f : Cell n → ℝ) :
    ∑ C, cellVolume n * f C =
      ∑ q : Fin n × Fin n, 2 / (n : ℝ) ^ 2 * (1 / (n : ℝ) * ∑ i, f (i, q)) := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, cellVolume]
  ring

theorem sum_cellVolume_mul_le_of_lines (hn : 0 < n) {f g : Cell n → ℝ} {A B : ℝ}
    (hfg : ∀ j h : Fin n, 1 / (n : ℝ) * ∑ i, f (i, j, h) ≤
      A + B / (n : ℝ) * ∑ i, g (i, j, h)) :
    ∑ C, cellVolume n * f C ≤ 2 * A + B * ∑ C, cellVolume n * g C := by
  rw [sum_cellVolume_mul_eq, sum_cellVolume_mul_eq]
  conv_rhs => lhs; lhs; rw [← sum_transverseArea hn]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ⟨j, h⟩ _ => ?_
  refine (mul_le_mul_of_nonneg_left (hfg j h) (by positivity : 0 ≤ 2 / (n : ℝ) ^ 2)).trans_eq ?_
  ring

end Grid

open Grid

namespace Trial.Feasible

variable {m : ℕ} {p : Trial m}

theorem sum_abs_cellT_le (hp : p.Feasible) (j h : Fin (m ^ 2)) (b : EdgeChoice) :
    1 / (m : ℝ) ^ 2 * ∑ i, |cellT p.values (i, j, h) b| ≤
      4 + 2 / (m : ℝ) ^ 2 * ∑ i, p.monoSlack (i, j, h) := by
  rw [← Nat.cast_pow, sum_abs_cellT_eq]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    max_le (hp.neg_t_le _ _) (hp.monoSlack_nonneg _)) (by positivity))
  refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
  have hf := hp.toNodalLaws.abs_le_two hp.grid_pos
  exact (add_le_add (hf _) (hf _)).trans (by norm_num)

theorem sum_cellVolume_mul_monoSlack_le_J (hp : p.Feasible) :
    ∑ C, cellVolume (m ^ 2) * p.monoSlack C ≤ p.J := by
  refine Finset.sum_le_sum fun C _ => ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp.s_nonneg C))
    (cellVolume_pos hp.grid_pos).le

theorem sum_cellVolume_mul_abs_cellT_le (hp : p.Feasible) (b : EdgeChoice) :
    ∑ C, cellVolume (m ^ 2) * |cellT p.values C b| ≤ 8 + 2 * p.J := by
  calc
    _ ≤ 2 * 4 + 2 * ∑ C, cellVolume (m ^ 2) * p.monoSlack C := by
      apply sum_cellVolume_mul_le_of_lines hp.grid_pos
      intro j h
      simpa only [Nat.cast_pow] using hp.sum_abs_cellT_le j h b
    _ ≤ _ := add_le_add (by norm_num)
      (mul_le_mul_of_nonneg_left hp.sum_cellVolume_mul_monoSlack_le_J zero_le_two)

theorem sum_cellVolume_mul_cellMaxT_le (hp : p.Feasible) :
    ∑ C, cellVolume (m ^ 2) * cellMaxT p.values C ≤ 32 + 8 * p.J := by
  calc
    _ ≤ ∑ C, cellVolume (m ^ 2) * ∑ b, |cellT p.values C b| :=
      Finset.sum_le_sum fun C _ => mul_le_mul_of_nonneg_left
        (cellMaxT_le_sum_abs_cellT p.values C) (cellVolume_pos hp.grid_pos).le
    _ = ∑ b, ∑ C, cellVolume (m ^ 2) * |cellT p.values C b| := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _b : EdgeChoice, (8 + 2 * p.J) :=
      Finset.sum_le_sum fun b _ => hp.sum_cellVolume_mul_abs_cellT_le b
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, EdgeChoice, Fintype.card_prod,
        Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

end Trial.Feasible

end DelaunayDirect.WeakPrice.IntegratedErrors
