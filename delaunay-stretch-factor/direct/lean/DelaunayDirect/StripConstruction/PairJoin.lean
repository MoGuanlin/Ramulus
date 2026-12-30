import DelaunayDirect.StripConstruction.FanPairAngles
import DelaunayDirect.StripConstruction.PairRemainder

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set
open scoped EuclideanGeometry

namespace PairControl

variable (q : PairControl)

theorem j_lt_div : q.j < q.t / cos q.v :=
  (arctan_lt_self (div_pos q.sin_pos q.cos_pos)).trans_le
    (div_le_div_of_nonneg_right (sin_le q.ht.le) q.cos_pos.le)

theorem j_cubic_error :
    |q.j - q.t / cos q.v| ≤ 2 / 3 * (q.t / cos q.v) ^ 3 := by
  have hj := q.ht.trans q.j_mem.1
  have hsin : cos q.v * sin q.j = sin q.t * cos q.j := by
    rw [q.sin_j, ← mul_assoc, mul_div_cancel₀ _ q.cos_pos.ne']
  have h₁ := mul_le_mul_of_nonneg_left (sin_le hj.le) q.cos_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := q.j)) q.sin_pos.le
  have h₃ := mul_le_mul_of_nonneg_right (sin_le q.ht.le) (sq_nonneg q.j)
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.ht.le q.j_mem.1.le 2) q.ht.le
  have h : q.t - cos q.v * q.j ≤ 2 / 3 * q.t * q.j ^ 2 := by
    linarith only [hsin, h₁, h₂, h₃, h₄, sin_ge_sub_cube q.ht.le]
  calc
    _ = (q.t - cos q.v * q.j) / cos q.v := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr q.j_lt_div), sub_div,
        mul_div_cancel_left₀ _ q.cos_pos.ne']
    _ ≤ (2 / 3 * q.t * q.j ^ 2) / cos q.v := div_le_div_of_nonneg_right h q.cos_pos.le
    _ = 2 / 3 * (q.t / cos q.v) * q.j ^ 2 := by ring
    _ ≤ 2 / 3 * (q.t / cos q.v) * (q.t / cos q.v) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj.le q.j_lt_div.le 2)
        (mul_nonneg (by norm_num) (div_pos q.ht q.cos_pos).le)
    _ = _ := by ring

end PairControl

namespace GroupProfile

variable (p : GroupProfile)

def secBound : ℝ := 1 / cos (p.β (82 / 100))

theorem secBound_pos : 0 < p.secBound := one_div_pos.mpr p.control_lower_pos.2

theorem sec_le {v : ℝ} (hv : v ∈ Icc (p.β p.x_star) (p.β (82 / 100))) :
    1 / cos v ≤ p.secBound :=
  one_div_le_one_div_of_le p.control_lower_pos.2 (p.control_lower_bounds hv).2

theorem sec_sub_le {v w : ℝ}
    (hv : v ∈ Icc (p.β p.x_star) (p.β (82 / 100)))
    (hw : w ∈ Icc (p.β p.x_star) (p.β (82 / 100))) :
    |1 / cos v - 1 / cos w| ≤ p.secBound ^ 2 * |v - w| := by
  have hc := p.control_lower_pos.2
  have hv' := (p.control_lower_bounds hv).2
  have hw' := (p.control_lower_bounds hw).2
  have hcv := hc.trans_le hv'
  have hcw := hc.trans_le hw'
  rw [div_sub_div 1 1 hcv.ne' hcw.ne', one_mul, mul_one, abs_div,
    abs_of_pos (mul_pos hcv hcw), abs_sub_comm (cos w), secBound, div_pow, one_pow,
    div_mul_eq_mul_div, one_mul]
  exact div_le_div₀ (abs_nonneg _) (abs_cos_sub_cos_le v w) (pow_pos hc 2)
    (by rw [sq]; exact mul_le_mul hv' hw' hc.le hcv.le)

theorem sec_sum_error {a b v : ℝ}
    (ha : a ∈ Icc (p.β p.x_star) (p.β (82 / 100)))
    (hb : b ∈ Icc (p.β p.x_star) (p.β (82 / 100))) (hv : v ∈ Icc a b) :
    |1 / cos a + 1 / cos b - 2 * (1 / cos v)| ≤ p.secBound ^ 2 * (b - a) := by
  have hv' : v ∈ Icc (p.β p.x_star) (p.β (82 / 100)) :=
    ⟨ha.1.trans hv.1, hv.2.trans hb.2⟩
  rw [two_mul, add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (p.sec_sub_le ha hv') (p.sec_sub_le hb hv')).trans_eq ?_)
  rw [abs_of_nonpos (sub_nonpos.mpr hv.1), abs_of_nonneg (sub_nonneg.mpr hv.2)]
  ring

end GroupProfile

namespace PairSchedule

variable {p : GroupProfile} {n : ℕ} (s : PairSchedule p n)

def joinSum (i j : Fin n) : ℝ :=
  ∠ (s.state i.succ).A (s.state i.castSucc).A (s.state i.succ).B +
    ∠ (s.state i.succ).B (s.state j.succ).B (s.state i.succ).A

theorem join_gap (i j : Fin n) (hij : i.succ = j.castSucc) :
    π - s.joinSum i j = p.β (s.μ j) - p.β (s.μ i) + (s.q j).j + (s.q i).j := by
  rw [joinSum, s.state_succ j, ← hij, s.state_succ i, ActiveEdge.pair_outgoing_angle,
    add_comm, sub_add_eq_sub_sub, ActiveEdge.pair_incoming_supplement]
  change p.β (s.μ j) + (s.q j).j - (p.β (s.μ i) - (s.q i).j) = _
  ring

theorem join_gap_eq_midpoint (i j : Fin n) (hij : i.succ = j.castSucc) :
    let μ := s.μ i
    let J := fun r => arctan (sin s.t / cos (p.β r))
    π - s.joinSum i j = p.β (μ + 2 * s.t) - p.β μ + J (μ + 2 * s.t) + J μ := by
  dsimp only
  rw [s.join_gap i j hij, ← s.midpoint_step i j hij]
  rfl

theorem div_cos_le (i : Fin n) : s.t / cos (p.β (s.μ i)) ≤ s.t * p.secBound := by
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (p.sec_le (Ioo_subset_Icc_self (s.beta_bounds i))) s.t_pos.le

theorem j_lt_mesh (i : Fin n) : (s.q i).j < p.secBound / n := by
  calc
    _ < s.t * p.secBound := (s.q i).j_lt_div.trans_le (s.div_cos_le i)
    _ < 1 / (n : ℝ) * p.secBound := mul_lt_mul_of_pos_right s.t_lt_one_div p.secBound_pos
    _ = _ := by rw [mul_comm, mul_one_div]

theorem j_error (i : Fin n) :
    |(s.q i).j - s.t / cos (p.β (s.μ i))| ≤ 2 / 3 * p.secBound ^ 3 * s.t ^ 3 := by
  calc
    _ ≤ 2 / 3 * (s.t / cos (p.β (s.μ i))) ^ 3 := (s.q i).j_cubic_error
    _ ≤ 2 / 3 * (s.t * p.secBound) ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_pos s.t_pos (s.q i).cos_pos).le (s.div_cos_le i) 3) (by norm_num)
    _ = _ := by ring

theorem j_sum_error (i j : Fin n) :
    |(s.q j).j + (s.q i).j - s.t * (1 / cos (p.β (s.μ j)) + 1 / cos (p.β (s.μ i)))| ≤
      4 / 3 * p.secBound ^ 3 * s.t ^ 2 := by
  rw [mul_add, mul_one_div, mul_one_div, add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (s.j_error j) (s.j_error i)).trans ?_)
  have ht := pow_le_pow_of_le_one s.t_pos.le s.t_lt_one.le (by decide : 2 ≤ 3)
  have hK := pow_pos p.secBound_pos 3
  linarith only [mul_le_mul_of_nonneg_left ht hK.le]

theorem join_gap_error (i j : Fin n) (hij : i.succ = j.castSucc) :
    |π - s.joinSum i j - (p.β (s.μ j) - p.β (s.μ i) +
      s.t * (1 / cos (p.β (s.μ j)) + 1 / cos (p.β (s.μ i))))| ≤
      4 / 3 * p.secBound ^ 3 * s.t ^ 2 := by
  rw [s.join_gap i j hij, add_assoc, add_sub_add_left_eq_sub]
  exact s.j_sum_error i j

theorem join_gap_error_mesh (i j : Fin n) (hij : i.succ = j.castSucc) :
    let μ := s.μ i
    |π - s.joinSum i j - (p.β (μ + 2 * s.t) - p.β μ +
      s.t * (1 / cos (p.β (μ + 2 * s.t)) + 1 / cos (p.β μ)))| ≤
      4 / 3 * p.secBound ^ 3 / (n : ℝ) ^ 2 := by
  dsimp only
  rw [← s.midpoint_step i j hij]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.t_pos.le s.t_lt_one_div.le 2)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (pow_pos p.secBound_pos 3).le)
  rw [one_div_pow, mul_one_div] at h
  exact (s.join_gap_error i j hij).trans h

theorem join_gap_error_at (i j : Fin n) (hij : i.succ = j.castSucc) {v B : ℝ}
    (hv : v ∈ Icc (p.β (s.μ j)) (p.β (s.μ i)))
    (hβ : p.β (s.μ i) - p.β (s.μ j) ≤ 2 * s.t * B) :
    |π - s.joinSum i j - (p.β (s.μ j) - p.β (s.μ i) + 2 * s.t / cos v)| ≤
      (4 / 3 * p.secBound ^ 3 + 2 * B * p.secBound ^ 2) * s.t ^ 2 := by
  have hs := p.sec_sum_error (Ioo_subset_Icc_self (s.beta_bounds j))
    (Ioo_subset_Icc_self (s.beta_bounds i)) hv
  have h := hs.trans (mul_le_mul_of_nonneg_left hβ (sq_nonneg _))
  rw [add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (s.join_gap_error i j hij) ?_)
  rw [add_sub_add_left_eq_sub, show 2 * s.t / cos v = s.t * (2 * (1 / cos v)) by ring,
    ← mul_sub, abs_mul, abs_of_pos s.t_pos]
  exact (mul_le_mul_of_nonneg_left h s.t_pos.le).trans_eq (by ring)

end PairSchedule
end DelaunayDirect.StripConstruction
