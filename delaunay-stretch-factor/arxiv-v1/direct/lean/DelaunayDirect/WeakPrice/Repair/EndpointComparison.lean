module

public import DelaunayDirect.WeakPrice.Repair.EndpointFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set

variable {V A k r σ : ℝ}

namespace Level

variable (l : Level)

theorem angle_le_two_mul_S (ha : A ∈ Icc 0 (π / 2)) (hx : sin A ≤ l.S) :
    A ≤ 2 * l.S := by
  calc
    A = π / 2 * (2 / π * A) := by
      rw [← mul_assoc, div_mul_div_cancel₀ two_ne_zero, div_self pi_pos.ne', one_mul]
    _ ≤ π / 2 * l.S := mul_le_mul_of_nonneg_left ((mul_le_sin ha.1 ha.2).trans hx)
      pi_div_two_pos.le
    _ ≤ _ := mul_le_mul_of_nonneg_right pi_div_two_le_two l.S_pos.le

theorem abs_A₀_sub_A₀_le (hV : V ∈ Icc (3/2) (8/5)) (A A' : ℝ) :
    |l.A₀ V A - l.A₀ V A'| ≤ 2 * |A - A'| := by
  have h := l.endpointRate_mem hV
  rw [A₀, A₀, ← mul_sub, abs_mul, abs_of_pos (l.W_pos hV)]
  refine mul_le_mul (l.W_lt_two hV).le ((abs_sin_sub_sin_le _ _).trans ?_)
    (abs_nonneg _) zero_le_two
  rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_pos h.1, abs_sub_comm A' A]
  exact mul_le_of_le_one_left (abs_nonneg _) h.2.le

theorem b₀_sub_four_mul_S_le_A₀ (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2))
    (hx : sin A ≤ l.S) : l.b₀ V - 4 * l.S ≤ l.A₀ V A := by
  have h := l.abs_A₀_sub_A₀_le hV 0 A
  rw [l.A₀_zero hV, zero_sub, abs_neg, abs_of_nonneg ha.1] at h
  linarith only [(abs_le.mp h).2, l.angle_le_two_mul_S ha hx]

theorem b₀_sub_four_mul_S (V : ℝ) :
    l.b₀ V - 4 * l.S = V + l.ε + 3 * l.ε / 16 := by
  rw [b₀, S]
  ring

theorem le_A₀_of_sin_le_S (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2))
    (hx : sin A ≤ l.S) : V + l.ε + 3 * l.ε / 16 ≤ l.A₀ V A :=
  (l.b₀_sub_four_mul_S V).symm.trans_le (l.b₀_sub_four_mul_S_le_A₀ hV ha hx)

theorem y_pos_of_ζ₀_le (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ₀ ≤ l.ζ A r) : 0 < y r :=
  pos_of_mul_pos_right (l.ζ₀_pos.trans_le hz) (l.s_pos.le.trans (l.s_le_min_sin_S ha))

theorem abs_lt_one_of_ζ₀_le (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ₀ ≤ l.ζ A r) :
    |r| < 1 := sub_pos.mp (l.y_pos_of_ζ₀_le ha hz)

theorem η_le_ε_mul_y (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ₀ ≤ l.ζ A r) :
    l.η ≤ l.ε * y r / 256 := by
  have hy := hz.trans (l.ζ_le_y A (l.abs_lt_one_of_ζ₀_le ha hz).le)
  exact l.η_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy l.ε_pos.le)
    (by norm_num))

theorem abs_endpointD_sub_le (hV : V ∈ Icc (3/2) (8/5)) (ha : A ∈ Icc 0 (π / 2))
    (hr : |r| ≤ 1) (hσr : σ * r = |r|) (k : ℝ) :
    |l.endpointD V σ A k r - σ * k| ≤ 2 * y r := by
  rw [l.endpointD_eq V A k hσr, add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg (y_nonneg hr) (l.A₀_nonneg hV ha)), mul_comm]
  exact mul_le_mul_of_nonneg_right ((l.A₀_le_W hV A).trans (l.W_lt_two hV).le) (y_nonneg hr)

end Level

variable {l : Level} {R : Rounding l} {F : Nodal l} {i : Cell l}

theorem Feasible.abs_truncatedE_sub_endpointD_le (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hk : |k| ≤ 1) (hz : l.ζ₀ ≤ l.ζ A r)
    (hσ : IsSign σ) (hσr : σ * r = |r|) :
    |truncatedE F A k r - l.endpointD V σ A k r| ≤ 11 * y r := by
  have hr := (l.abs_lt_one_of_ζ₀_le ha hz).le
  have he := hF.truncatedE_endpoint (l.mem_truncatedBox_of_ζ₀_le ha hk hr hz) hσ
  have hd := l.abs_endpointD_sub_le hF.price (l.truncatedAngle_subset ha) hr hσr k
  rw [← y_eq_of_sign hσr] at he
  rw [abs_sub_comm] at hd
  exact (abs_sub_le _ (σ * k) _).trans ((add_le_add he hd).trans_eq (by ring))

theorem Feasible.abs_truncatedE_sub_le_of_ζ₀_le (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hk : |k| ≤ 1) (hz : l.ζ₀ ≤ l.ζ A r)
    (hσ : IsSign σ) (hσr : σ * r = |r|) :
    |truncatedE F A k r - σ * k| ≤ (V + l.ε + 9 * l.ε / 256) * y r := by
  have hr := (l.abs_lt_one_of_ζ₀_le ha hz).le
  have ht := l.mem_truncatedBox_of_ζ₀_le ha hk hr hz
  have hp : 0 ≤ V + l.ε := by linarith only [hF.price.1, l.ε_pos]
  calc
    _ ≤ 9 * l.η + (V + l.ε) * (y r - l.η) := by
      rw [y_eq_of_sign hσr, Level.η, sub_sub_sub_cancel_left]
      exact hF.truncatedE_endpoint_from_cut ht hσ
    _ ≤ _ := by linarith only [l.η_le_ε_mul_y ha hz, mul_nonneg hp l.η_pos.le]

theorem Feasible.truncatedE_le_endpointD (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hk : |k| ≤ 1) (hz : l.ζ₀ ≤ l.ζ A r)
    (hσ : IsSign σ) (hσr : σ * r = |r|) (hx : sin A ≤ l.S) :
    truncatedE F A k r ≤ l.endpointD V σ A k r := by
  have hA := l.le_A₀_of_sin_le_S hF.price (l.truncatedAngle_subset ha) hx
  rw [l.endpointD_eq V A k hσr, add_comm, ← sub_le_iff_le_add, mul_comm (y r)]
  refine (abs_le.mp (hF.abs_truncatedE_sub_le_of_ζ₀_le ha hk hz hσ hσr)).2.trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hA, l.ε_pos]) (l.y_pos_of_ζ₀_le ha hz).le

theorem Feasible.endpoint_comparison (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hk : |k| ≤ 1) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁) :
    let σ : ℝ := SignType.sign r
    |truncatedE F A k r - l.endpointD V σ A k r| ≤ 11 * y r ∧
    truncatedE F A k r - σ * k ≤ (V + l.ε + 9 * l.ε / 256) * y r ∧
    (sin A ≤ l.S → truncatedE F A k r ≤ l.endpointD V σ A k r) := by
  have hσ := l.isSign_sign_of_ζ_le_ζ₁ ha hz.2
  exact ⟨hF.abs_truncatedE_sub_endpointD_le ha hk hz.1 hσ (sign_mul_self r),
    (abs_le.mp (hF.abs_truncatedE_sub_le_of_ζ₀_le ha hk hz.1 hσ (sign_mul_self r))).2,
    hF.truncatedE_le_endpointD ha hk hz.1 hσ (sign_mul_self r)⟩

theorem Feasible.cellE_endpoint_comparison (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hz : l.ζ A r ∈ Icc l.ζ₀ l.ζ₁)
    (hi : (w A, k, u r) ∈ cellBox i) :
    let σ : ℝ := SignType.sign r
    |cellE F i A k r - l.endpointD V σ A k r| ≤ 11 * y r ∧
    (sin A ≤ l.S → cellE F i A k r ≤ l.endpointD V σ A k r) := by
  have hk := abs_le.mpr (cellBox_subset_programBox i hi).2.1
  obtain ⟨hb, _, ho⟩ := hF.endpoint_comparison ha hk hz
  rw [← truncatedE_eq_cellE F hi]
  exact ⟨hb, ho⟩

end DelaunayDirect.WeakPrice.Repair
