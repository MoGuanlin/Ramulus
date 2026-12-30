import DelaunayDirect.DirectModel
import DelaunayDirect.WordTransfer.FanBracket

namespace DelaunayDirect.WordTransfer

open DirectModel Real Set
open scoped Topology

variable {a₀ a₁ c r : ℝ}

theorem strictAntiOn_fan :
    StrictAntiOn (fun a => cos a - a) (Icc (7 / 10 : ℝ) (75 / 100)) := by
  intro a ha b hb hab
  have ha₀ : 0 ≤ a := le_trans (by norm_num) ha.1
  have hbπ : b ≤ π := hb.2.trans (by linarith only [pi_gt_three])
  exact sub_lt_sub (cos_lt_cos_of_nonneg_of_le_pi ha₀ hbπ hab) hab

theorem exists_cosineRoot_in_bracket :
    ∃ a, a ∈ Ioo FanBracket.lo FanBracket.hi ∧ IsCosineRoot a := by
  obtain ⟨hl, h, hu⟩ := FanBracket.bounds
  have hc : Continuous (fun a => cos a - a) := continuous_cos.sub continuous_id
  obtain ⟨a, ha, hz⟩ := intermediate_value_Ioo' h.le hc.continuousOn
    (show (0 : ℝ) ∈ Ioo (cos FanBracket.hi - FanBracket.hi)
      (cos FanBracket.lo - FanBracket.lo) from
      ⟨sub_neg.mpr FanBracket.cos_hi_lt, sub_pos.mpr FanBracket.lo_lt_cos⟩)
  exact ⟨a, ha, hl.trans ha.1, ha.2.trans hu, sub_eq_zero.mp hz⟩

theorem cosineRoot_unique (ha : IsCosineRoot a₀) (hb : IsCosineRoot a₁) : a₀ = a₁ := by
  apply strictAntiOn_fan.injOn ⟨ha.1.le, ha.2.1.le⟩ ⟨hb.1.le, hb.2.1.le⟩
  exact (sub_eq_zero.mpr ha.2.2).trans (sub_eq_zero.mpr hb.2.2).symm

theorem existsUnique_cosineRoot : ∃! a₀, IsCosineRoot a₀ := by
  obtain ⟨a, _, ha⟩ := exists_cosineRoot_in_bracket
  exact ⟨a, ha, fun _ hb => cosineRoot_unique hb ha⟩

theorem cosineRoot_mem_bracket (ha : IsCosineRoot a₀) :
    a₀ ∈ Ioo FanBracket.lo FanBracket.hi := by
  obtain ⟨a, hm, hroot⟩ := exists_cosineRoot_in_bracket
  exact cosineRoot_unique hroot ha ▸ hm

theorem r0_of_bounds (ha : IsCosineRoot a₀) :
    8317 / 10000 < r0_of a₀ ∧ r0_of a₀ < 8318 / 10000 := by
  obtain ⟨hl, hu⟩ := cosineRoot_mem_bracket ha
  obtain ⟨hπl, hπu⟩ := FanBracket.pi_bounds
  have hlo := sub_lt_sub (div_lt_div_of_pos_right hπl zero_lt_two) hu
  have hhi := sub_lt_sub (div_lt_div_of_pos_right hπu zero_lt_two) hl
  exact ⟨lt_trans (by norm_num [FanBracket.hi, FanBracket.lo]) hlo,
    hhi.trans (by norm_num [FanBracket.lo])⟩

theorem domR_eq_grid : domR = Icc (1640 / 2000 : ℝ) (2700 / 2000) := by
  norm_num [domR]

theorem r0_mem_split_cell (ha : IsCosineRoot a₀) :
    r0_of a₀ ∈ Ioo (1663 / 2000 : ℝ) (1664 / 2000) := by
  obtain ⟨hl, hu⟩ := r0_of_bounds ha
  exact ⟨lt_trans (by norm_num) hl, hu.trans (by norm_num)⟩

theorem domR_mem_nhds_r0 (ha : IsCosineRoot a₀) : domR ∈ 𝓝 (r0_of a₀) := by
  obtain ⟨hl, hu⟩ := r0_mem_split_cell ha
  rw [domR_eq_grid]
  exact Icc_mem_nhds (lt_trans (by norm_num) hl) (hu.trans (by norm_num))

theorem r0_mem_domR (ha : IsCosineRoot a₀) : r0_of a₀ ∈ domR :=
  mem_of_mem_nhds (domR_mem_nhds_r0 ha)

theorem sin_r0_of (ha : IsCosineRoot a₀) : sin (r0_of a₀) = a₀ :=
  (sin_pi_div_two_sub a₀).trans ha.2.2

theorem one_lt_mul_sin_domR (hc : c ∈ boxI) (hr : r ∈ domR) : 1 < c * sin r := by
  have hs := FanBracket.sin_left_gt.trans_le (sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [pi_pos]) (by linarith only [hr.2, pi_gt_three]) hr.1)
  have hc' : 0 < c := lt_of_lt_of_le (by norm_num) hc.1
  linarith only [hc.1, mul_lt_mul_of_pos_left hs hc']

theorem initial_value_pos (ha : IsCosineRoot a₀) (hc : c ∈ boxI) :
    0 < c * cos (r0_of a₀) - 1 := by
  rw [r0_of, P_pi2, cos_pi_div_two_sub]
  have hs := (sin_gt_sub_cube (x := 7 / 10) (by norm_num)).trans
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [pi_pos])
      (by linarith only [ha.2.1, pi_gt_three]) ha.1)
  have hc' : 0 < c := lt_of_lt_of_le (by norm_num) hc.1
  linarith only [hc.1, mul_lt_mul_of_pos_left hs hc']

theorem hasDerivAt_r0 {V : ℝ → ℝ} (ha : IsCosineRoot a₀) (hV : IsRegularODE a₀ c domR V) :
    HasDerivAt V (odeRHS c (r0_of a₀) (c * cos (r0_of a₀) - 1)) (r0_of a₀) := by
  rw [← hV.1]
  exact (hV.2 _ (r0_mem_domR ha)).2.hasDerivAt (domR_mem_nhds_r0 ha)

end DelaunayDirect.WordTransfer
