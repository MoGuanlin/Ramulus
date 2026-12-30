module

public import DelaunayStretch.LowerBound.HexSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real

variable {i j a b : ℤ} {m : ℕ}

def hexForm (i j : ℤ) : ℤ := i ^ 2 + i * j + j ^ 2

theorem hexForm_comm (i j : ℤ) : hexForm i j = hexForm j i := by
  unfold hexForm
  ring

theorem four_mul_hexForm (i j : ℤ) :
    4 * hexForm i j = (2 * i + j) ^ 2 + 3 * j ^ 2 := by
  unfold hexForm
  ring

theorem three_mul_sq_le_four_mul_hexForm (i j : ℤ) : 3 * j ^ 2 ≤ 4 * hexForm i j := by
  rw [four_mul_hexForm]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem hexForm_nonneg (i j : ℤ) : 0 ≤ hexForm i j := by
  linarith only [three_mul_sq_le_four_mul_hexForm i j, sq_nonneg j]

theorem hexForm_eq_zero_iff (i j : ℤ) : hexForm i j = 0 ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro h
    have hj : j ^ 2 ≤ 0 := by linarith only [three_mul_sq_le_four_mul_hexForm i j, h]
    obtain rfl := sq_eq_zero_iff.mp (hj.antisymm (sq_nonneg j))
    simpa [hexForm] using h
  · rintro ⟨rfl, rfl⟩
    decide

theorem one_le_hexForm (hne : (i, j) ≠ (0, 0)) : 1 ≤ hexForm i j := by
  rw [Ne, Prod.mk.injEq, ← hexForm_eq_zero_iff] at hne
  have := hexForm_nonneg i j
  omega

def hexNeighborOffsets : Finset (ℤ × ℤ) :=
  {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

private theorem index_of_hexForm_le_one (h : hexForm i j ≤ 1) :
    j = -1 ∨ j = 0 ∨ j = 1 := by
  have hsq : j ^ 2 ≤ 1 := by
    have := three_mul_sq_le_four_mul_hexForm i j
    omega
  have := abs_le.mp ((sq_le_one_iff_abs_le_one j).mp hsq)
  omega

theorem hexForm_eq_one_iff (i j : ℤ) :
    hexForm i j = 1 ↔ (i, j) ∈ hexNeighborOffsets := by
  constructor
  · intro h
    have hi := index_of_hexForm_le_one ((hexForm_comm j i).trans h).le
    have hj := index_of_hexForm_le_one h.le
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> revert h <;> decide
  · have h : ∀ z ∈ hexNeighborOffsets, hexForm z.1 z.2 = 1 := by decide
    exact h (i, j)

theorem two_le_hexForm (hne : (i, j) ≠ (0, 0)) (hfar : (i, j) ∉ hexNeighborOffsets) :
    2 ≤ hexForm i j := by
  have h₁ := one_le_hexForm hne
  have h₂ := mt (hexForm_eq_one_iff i j).mp hfar
  omega

theorem x_hexLattice (i j : ℤ) : x (hexLattice i j) = 3 * (i : ℝ) / 2 := by
  simp [hexLattice, x]
  ring

theorem y_hexLattice (i j : ℤ) : y (hexLattice i j) = ((i : ℝ) / 2 + j) * √3 := by
  simp [hexLattice, y]
  ring

theorem hexLattice_sub (i j a b : ℤ) :
    hexLattice i j - hexLattice a b = hexLattice (i - a) (j - b) := by
  simp only [hexLattice, Int.cast_sub, sub_smul, add_sub_add_comm]

theorem norm_hexLattice_sq (i j : ℤ) : ‖hexLattice i j‖ ^ 2 = 3 * (hexForm i j : ℝ) := by
  rw [← dist_zero_right, dist_sq_coordinates, x_hexLattice, y_hexLattice,
    show x 0 = 0 from rfl, show y 0 = 0 from rfl, sub_zero, sub_zero, mul_pow,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hexForm]
  push_cast
  ring

theorem hexLattice_eq_zero_iff (i j : ℤ) : hexLattice i j = 0 ↔ i = 0 ∧ j = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_hexLattice_sq]
  simp [hexForm_eq_zero_iff]

theorem sqrt_three_le_norm_hexLattice (hne : (i, j) ≠ (0, 0)) : √3 ≤ ‖hexLattice i j‖ := by
  rw [sqrt_le_left (norm_nonneg _), norm_hexLattice_sq]
  exact le_mul_of_one_le_right (by norm_num) (by exact_mod_cast one_le_hexForm hne)

theorem norm_hexLattice_eq_sqrt_three_iff (i j : ℤ) :
    ‖hexLattice i j‖ = √3 ↔ (i, j) ∈ hexNeighborOffsets := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _), norm_hexLattice_sq, sq_sqrt (by norm_num),
    mul_eq_left₀ (by norm_num : (3 : ℝ) ≠ 0), ← hexForm_eq_one_iff]
  norm_cast

theorem sqrt_six_le_norm_hexLattice (hne : (i, j) ≠ (0, 0))
    (hfar : (i, j) ∉ hexNeighborOffsets) : √6 ≤ ‖hexLattice i j‖ := by
  rw [sqrt_le_left (norm_nonneg _), norm_hexLattice_sq]
  have h : (2 : ℝ) ≤ hexForm i j := by exact_mod_cast two_le_hexForm hne hfar
  linarith only [h]

theorem two_lt_sqrt_six : 2 < √6 := lt_sqrt_of_sq_lt (by norm_num)

variable (R : ODERootData)

theorem hexCenter_sub_hexCenter (m : ℕ) (i j a b : ℤ) :
    hexCenter R m i j - hexCenter R m a b = (m : ℝ)⁻¹ • hexLattice (i - a) (j - b) := by
  rw [hexCenter, hexCenter, add_sub_add_left_eq_sub, ← smul_sub, hexLattice_sub]

theorem hexCenter_add (m : ℕ) (a b i j : ℤ) :
    hexCenter R m (a + i) (b + j) = hexCenter R m a b + (m : ℝ)⁻¹ • hexLattice i j := by
  rw [← sub_eq_iff_eq_add', hexCenter_sub_hexCenter, add_sub_cancel_left, add_sub_cancel_left]

theorem dist_hexCenter (m : ℕ) (i j a b : ℤ) :
    dist (hexCenter R m i j) (hexCenter R m a b) = ‖hexLattice (i - a) (j - b)‖ / m := by
  rw [dist_eq_norm, hexCenter_sub_hexCenter, norm_smul_of_nonneg (by positivity), inv_mul_eq_div]

theorem hexCenter_eq_iff (hm : 0 < m) (i j a b : ℤ) :
    hexCenter R m i j = hexCenter R m a b ↔ i = a ∧ j = b := by
  rw [← sub_eq_zero, hexCenter_sub_hexCenter, smul_eq_zero]
  simp [hm.ne', hexLattice_eq_zero_iff, sub_eq_zero]

theorem sqrt_three_div_le_dist_hexCenter (hm : 0 < m) (hne : (i, j) ≠ (a, b)) :
    √3 / m ≤ dist (hexCenter R m i j) (hexCenter R m a b) := by
  rw [dist_hexCenter, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hm)]
  apply sqrt_three_le_norm_hexLattice
  simpa only [Ne, Prod.mk.injEq, sub_eq_zero] using hne

theorem dist_hexCenter_eq_sqrt_three_div_iff (hm : 0 < m) (i j a b : ℤ) :
    dist (hexCenter R m i j) (hexCenter R m a b) = √3 / m ↔
      (i - a, j - b) ∈ hexNeighborOffsets := by
  rw [dist_hexCenter, div_left_inj₀ (Nat.cast_pos.mpr hm).ne', norm_hexLattice_eq_sqrt_three_iff]

theorem sqrt_six_div_le_dist_hexCenter (hm : 0 < m) (hne : (i, j) ≠ (a, b))
    (hfar : (i - a, j - b) ∉ hexNeighborOffsets) :
    √6 / m ≤ dist (hexCenter R m i j) (hexCenter R m a b) := by
  rw [dist_hexCenter, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hm)]
  apply sqrt_six_le_norm_hexLattice _ hfar
  simpa only [Ne, Prod.mk.injEq, sub_eq_zero] using hne

theorem two_div_lt_dist_hexCenter (hm : 0 < m) (hne : (i, j) ≠ (a, b))
    (hfar : (i - a, j - b) ∉ hexNeighborOffsets) :
    2 / (m : ℝ) < dist (hexCenter R m i j) (hexCenter R m a b) :=
  (div_lt_div_of_pos_right two_lt_sqrt_six (Nat.cast_pos.mpr hm)).trans_le
    (sqrt_six_div_le_dist_hexCenter R hm hne hfar)

theorem dist_hexCenter_le_two_div_iff (hm : 0 < m) (i j a b : ℤ) :
    dist (hexCenter R m i j) (hexCenter R m a b) ≤ 2 / (m : ℝ) ↔
      (i, j) = (a, b) ∨ (i - a, j - b) ∈ hexNeighborOffsets := by
  constructor
  · intro h
    by_cases he : (i, j) = (a, b)
    · exact Or.inl he
    · right
      by_contra hfar
      exact (two_div_lt_dist_hexCenter R hm he hfar).not_ge h
  · rintro (he | hnear)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [dist_self]
      positivity
    · rw [(dist_hexCenter_eq_sqrt_three_div_iff R hm i j a b).mpr hnear,
        div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hm)]
      exact sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

end DelaunayStretch.LowerBound.TwoWingChain
