import DelaunayDirect.StripConstruction.SwitchReturn

namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

variable {b : ℝ}

theorem cos_T_pos (hb : 0 < b) (h1 : b ≤ 1) : 0 < cos (T_b b) := by
  obtain ⟨hr, hrt, ht, _⟩ := return_angles hb h1
  exact cos_pos_of_mem_Ioo ⟨by linarith, ht⟩

theorem return_cos_sum_pos (hb : 0 < b) (h1 : b ≤ 1) :
    0 < cos (T_b b) + cos (R_b b) := by
  obtain ⟨hr, hrt, ht, _⟩ := return_angles hb h1
  exact add_pos (cos_T_pos hb h1) (cos_pos_of_mem_Ioo ⟨by linarith, hrt.trans ht⟩)

private theorem differentiableAt_R_b (hb : 0 < b) (h1 : b ≤ 1) :
    DifferentiableAt ℝ R_b b := by
  obtain ⟨hr, _, ht, _⟩ := return_angles hb h1
  let g (x : ℝ) := x / (2 * cos (x / 2))
  have ha : arcsin (g b) ∈ Ioo (-(π / 2)) (π / 2) := by
    rw [show arcsin (g b) = R_b b + b / 2 by rw [R_b, sub_add_cancel]]
    rw [T_b] at ht
    constructor <;> linarith
  have hg : g b ∈ sinPartialHomeomorph.target :=
    ⟨neg_pi_div_two_lt_arcsin.mp ha.1, arcsin_lt_pi_div_two.mp ha.2⟩
  have hd := sinPartialHomeomorph.hasDerivAt_symm hg (cos_pos_of_mem_Ioo ha).ne'
    (hasDerivAt_sin _)
  have hc : 0 < cos (b / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  have dg : DifferentiableAt ℝ g b := by unfold g; fun_prop (disch := positivity)
  exact (hd.differentiableAt.comp b dg).sub ((hasDerivAt_id' b).differentiableAt.div_const 2)

theorem hasDerivAt_R_b (hb : 0 < b) (h1 : b ≤ 1) :
    HasDerivAt R_b ((1 - cos (T_b b)) / (cos (T_b b) + cos (R_b b))) b := by
  have dr := (differentiableAt_R_b hb h1).hasDerivAt
  have dt : HasDerivAt T_b (1 + deriv R_b b) b := (hasDerivAt_id' b).fun_add dr
  have ds : HasDerivWithinAt (fun x => sin (T_b x) + sin (R_b x)) 1 (Ioc 0 1) b :=
    (hasDerivAt_id' b).hasDerivWithinAt.congr (fun _ hx => (return_angles hx.1 hx.2).2.2.2)
      (return_angles hb h1).2.2.2
  have he := (uniqueDiffOn_Ioc 0 1 b ⟨hb, h1⟩).eq_deriv _
    (dt.sin.fun_add dr.sin).hasDerivWithinAt ds
  refine dr.congr_deriv ((eq_div_iff (return_cos_sum_pos hb h1).ne').mpr ?_)
  linarith only [he]

theorem deriv_R_b_pos (hb : 0 < b) (h1 : b ≤ 1) : 0 < deriv R_b b := by
  obtain ⟨hr, hrt, ht, _⟩ := return_angles hb h1
  rw [(hasDerivAt_R_b hb h1).deriv]
  refine div_pos (sub_pos.mpr ?_) (return_cos_sum_pos hb h1)
  simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl ht.le (hr.trans hrt)

theorem R_b_strictMonoOn : StrictMonoOn R_b (Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun _ hx => (hasDerivAt_R_b hx.1 hx.2).continuousAt.continuousWithinAt) ?_
  intro x hx
  obtain ⟨h0, h1⟩ := interior_subset hx
  exact deriv_R_b_pos h0 h1

theorem R_b_le_one_turn (hb : 0 < b) (h1 : b ≤ 1) : R_b b ≤ R_b 1 :=
  R_b_strictMonoOn.monotoneOn ⟨hb, h1⟩ ⟨one_pos, le_rfl⟩ h1

theorem R_one_lt_one_fifth : R_b 1 < 1 / 5 := by
  obtain ⟨hr, hrt, ht, hs⟩ := return_angles one_pos le_rfl
  rw [T_b] at ht hs
  by_contra! h
  have hT := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ 1 + 1 / 5)
    ht.le (add_le_add_right h 1)
  have hR := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hrt.trans ht).le h
  linarith [sin_gt_sub_cube (show (0 : ℝ) < 1 + 1 / 5 by norm_num),
    sin_gt_sub_cube (show (0 : ℝ) < 1 / 5 by norm_num)]

end DelaunayDirect.StripConstruction
