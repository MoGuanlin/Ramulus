import DelaunayDirect.StripConstruction.MidpointPotential

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set

namespace PairControl

variable (q : PairControl)

def sineErrorNumerator : ℝ :=
  sin q.v * (q.t - sin q.t) + q.t * sin q.t

theorem sineErrorNumerator_nonneg : 0 ≤ q.sineErrorNumerator :=
  add_nonneg (mul_nonneg (q.sin_pos.trans q.sin_lt).le (sub_nonneg.mpr (sin_le q.ht.le)))
    (mul_nonneg q.ht.le q.sin_pos.le)

theorem sineErrorNumerator_le (ht : q.t ≤ 1) :
    q.sineErrorNumerator ≤ 3 / 2 * q.t ^ 2 := by
  have hh := sin_le q.ht.le
  have hc := pow_le_pow_of_le_one q.ht.le ht (by decide : 2 ≤ 3)
  unfold sineErrorNumerator
  linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hh) (sin_le_one q.v),
    sin_ge_sub_cube q.ht.le, hc, sq_nonneg q.t, mul_le_mul_of_nonneg_left hh q.ht.le]

theorem one_sub_dAt : 1 - dAt q.v q.t = 2 * sin q.t / (sin q.v + sin q.t) := by
  have hd := q.denom_pos
  unfold dAt
  field_simp
  ring

theorem dAt_remainder :
    1 - 2 * q.t / sin q.v - dAt q.v q.t =
      -(2 * q.sineErrorNumerator / (sin q.v * (sin q.v + sin q.t))) := by
  have hs := q.sin_pos.trans q.sin_lt
  have hd := q.denom_pos
  rw [sub_right_comm, q.one_sub_dAt, sineErrorNumerator]
  field_simp
  ring

theorem lAt_remainder :
    lAt q.v q.t - q.t * tan (q.v / 2) / cos q.v =
      -((q.sineErrorNumerator * (1 - cos q.v) + sin q.v * sin q.t * (1 - cos q.t)) /
        (sin q.v * (sin q.v + sin q.t) * cos q.v)) := by
  have hs := q.sin_pos.trans q.sin_lt
  have hd := q.denom_pos
  have hc := q.cos_pos
  have hp := sin_mul_tan_half (q.ht.trans q.htv) (q.hv.trans (half_lt_self pi_pos))
  unfold lAt sineErrorNumerator
  field_simp
  linear_combination -q.t * (sin q.v + sin q.t) * hp

theorem dAt_error (ht : q.t ≤ 1) :
    |1 - 2 * q.t / sin q.v - dAt q.v q.t| ≤
      3 * q.t ^ 2 / (sin q.v * (sin q.v + sin q.t)) := by
  have hd := mul_pos (q.sin_pos.trans q.sin_lt) q.denom_pos
  have he := q.sineErrorNumerator_nonneg
  rw [q.dAt_remainder, abs_neg, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by linarith only [q.sineErrorNumerator_le ht]) hd.le

theorem lAt_error (ht : q.t ≤ 1) :
    |lAt q.v q.t - q.t * tan (q.v / 2) / cos q.v| ≤
      2 * q.t ^ 2 / (sin q.v * (sin q.v + sin q.t) * cos q.v) := by
  have hs := q.sin_pos.trans q.sin_lt
  have hd := mul_pos (mul_pos hs q.denom_pos) q.cos_pos
  have he := q.sineErrorNumerator_nonneg
  have hv := sub_nonneg.mpr (cos_le_one q.v)
  have hc := sub_nonneg.mpr (cos_le_one q.t)
  have hprod := mul_pos hs q.sin_pos
  rw [q.lAt_remainder, abs_neg, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ hd.le
  have h₁ := mul_le_of_le_one_right he (sub_le_self 1 q.cos_pos.le)
  have h₂ := mul_le_of_le_one_left hc
    ((mul_le_of_le_one_left q.sin_pos.le (sin_le_one q.v)).trans (sin_le_one q.t))
  linarith only [h₁, q.sineErrorNumerator_le ht, h₂, one_sub_sq_div_two_le_cos (x := q.t)]

end PairControl

namespace GroupProfile

variable (p : GroupProfile)

theorem control_lower_pos :
    0 < sin (p.β p.x_star) ∧ 0 < cos (p.β (82 / 100)) := by
  have hx := p.beta_mem _ (interior_subset p.x_interior)
  have ha := p.beta_mem _ (left_mem_Icc.mpr (by norm_num))
  exact ⟨sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self pi_pos)),
    cos_pos_of_mem_Ioo ⟨by linarith [ha.1, pi_pos], ha.2⟩⟩

theorem control_lower_bounds {v : ℝ} (hv : v ∈ Icc (p.β p.x_star) (p.β (82 / 100))) :
    sin (p.β p.x_star) ≤ sin v ∧ cos (p.β (82 / 100)) ≤ cos v := by
  have hm := p.control_range hv
  have hu := p.control_range (right_mem_Icc.mpr (hv.1.trans hv.2))
  exact ⟨sin_le_sin_of_le_of_le_pi_div_two (by linarith [p.beta_x_pos, pi_pos]) hm.2.le hv.1,
    cos_le_cos_of_nonneg_of_le_pi hm.1.le (hu.2.trans (half_lt_self pi_pos)).le hv.2⟩

def pairDenomLower : ℝ := sin (p.β p.x_star) ^ 2 * cos (p.β (82 / 100))

theorem pairDenomLower_pos : 0 < p.pairDenomLower :=
  mul_pos (pow_pos p.control_lower_pos.1 2) p.control_lower_pos.2

theorem pairDenomLower_le (q : PairControl)
    (hv : q.v ∈ Icc (p.β p.x_star) (p.β (82 / 100))) :
    p.pairDenomLower ≤ sin q.v * (sin q.v + sin q.t) * cos q.v := by
  obtain ⟨hs, hc⟩ := p.control_lower_bounds hv
  obtain ⟨hs₀, hc₀⟩ := p.control_lower_pos
  have hv₀ := q.sin_pos.trans q.sin_lt
  rw [pairDenomLower, sq]
  exact mul_le_mul (mul_le_mul hs (hs.trans (le_add_of_nonneg_right q.sin_pos.le))
    hs₀.le hv₀.le) hc hc₀.le (mul_pos hv₀ q.denom_pos).le

def pairErrorConst : ℝ := 3 / p.pairDenomLower

theorem pairErrorConst_pos : 0 < p.pairErrorConst := div_pos (by norm_num) p.pairDenomLower_pos

end GroupProfile

namespace PairSchedule

open PairControl

variable {p : GroupProfile} {n : ℕ} (s : PairSchedule p n)

theorem t_lt_one : s.t < 1 :=
  s.t_lt_one_div.trans_le ((div_le_one s.n_pos).mpr (Nat.one_le_cast.mpr s.hn))

theorem coefficient_errors (i : Fin n) :
    let v := (s.q i).v
    |1 - 2 * s.t / sin v - dAt v s.t| ≤ p.pairErrorConst * s.t ^ 2 ∧
    |lAt v s.t - s.t * tan (v / 2) / cos v| ≤ p.pairErrorConst * s.t ^ 2 ∧
    0 ≤ 1 - dAt v s.t ∧ 1 - dAt v s.t ≤ p.pairErrorConst * s.t := by
  let q := s.q i
  have hd := p.pairDenomLower_le q (Ioo_subset_Icc_self (s.beta_bounds i))
  have hs := hd.trans (mul_le_of_le_one_right
    (mul_pos (q.sin_pos.trans q.sin_lt) q.denom_pos).le (cos_le_one q.v))
  have hh := hs.trans (mul_le_of_le_one_left q.denom_pos.le (sin_le_one q.v))
  have ht : q.t ≤ 1 := s.t_lt_one.le
  refine ⟨(q.dAt_error ht).trans ?_, (q.lAt_error ht).trans ?_, sub_nonneg.mpr q.d_mem.2.le, ?_⟩
  · rw [GroupProfile.pairErrorConst, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) p.pairDenomLower_pos hs
  · rw [GroupProfile.pairErrorConst, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) (sq_nonneg q.t))
      p.pairDenomLower_pos hd
  · change 1 - dAt q.v q.t ≤ p.pairErrorConst * q.t
    rw [q.one_sub_dAt, GroupProfile.pairErrorConst, div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg (by norm_num) q.ht.le)
      (by linarith only [sin_le q.ht.le, q.ht]) p.pairDenomLower_pos hh

theorem coefficient_errors_mesh (i : Fin n) :
    let q := s.q i
    |1 - 2 * s.t / sin q.v - q.d_p| ≤ p.pairErrorConst / (n : ℝ) ^ 2 ∧
    |q.l - s.t * tan (q.v / 2) / cos q.v| ≤ p.pairErrorConst / (n : ℝ) ^ 2 ∧
    0 ≤ 1 - q.d_p ∧ 1 - q.d_p ≤ p.pairErrorConst / n := by
  obtain ⟨hd, hl, h₀, h₁⟩ := s.coefficient_errors i
  have hK := p.pairErrorConst_pos.le
  have ht := mul_le_mul_of_nonneg_left s.t_lt_one_div.le hK
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.t_pos.le s.t_lt_one_div.le 2) hK
  rw [one_div_pow, mul_one_div] at hsq
  rw [mul_one_div] at ht
  exact ⟨hd.trans hsq, hl.trans hsq, h₀, h₁.trans ht⟩

theorem drop_le_of_cancel (i : Fin n) {C : ℝ} {V : ℝ → ℝ}
    (hc : linearCoeff C V (s.μ i) (s.q i).v = 0) :
    let μ := s.μ i
    let v := (s.q i).v
    |drop C V μ v s.t| ≤
      |V (μ - s.t) - (V μ - s.t * deriv V μ)| +
      |V (μ + s.t) - (V μ + s.t * deriv V μ)| +
      p.pairErrorConst * s.t ^ 2 * (|V μ| + |deriv V μ| + |1 + C * cos (μ + v)|) := by
  obtain ⟨hd, hl, h₀, h₁⟩ := s.coefficient_errors i
  have ht : |(1 - dAt (s.q i).v s.t) * s.t| ≤ p.pairErrorConst * s.t ^ 2 := by
    rw [abs_mul, abs_of_nonneg h₀, abs_of_pos s.t_pos, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ s.t_pos.le
  have hmul {a b k : ℝ} (ha : |a| ≤ k) : |a * b| ≤ k * |b| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  dsimp only
  rw [drop_eq_remainders hc]
  conv_rhs => rw [mul_add, mul_add, ← add_assoc, ← add_assoc]
  refine (abs_sub _ _).trans (add_le_add ?_ (hmul hl))
  refine (abs_add_le _ _).trans (add_le_add ?_ (hmul ht))
  refine (abs_add_le _ _).trans (add_le_add ?_ (hmul hd))
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos (show 0 < dAt (s.q i).v s.t from (s.q i).d_mem.1)]
  exact mul_le_of_le_one_left (abs_nonneg _) (s.q i).d_mem.2.le

end PairSchedule

end DelaunayDirect.StripConstruction
