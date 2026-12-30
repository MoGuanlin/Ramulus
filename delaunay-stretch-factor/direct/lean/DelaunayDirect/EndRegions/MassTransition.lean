import DelaunayDirect.EndRegions.MassSigns

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set Topology

lemma lt_of_pos_right_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ico a b, ∃ d, 0 < d ∧ HasDerivWithinAt f d (Ici x) x) :
    f a < f b := by
  have step (x : ℝ) (hx : x ∈ Ico a b) : ∃ y ∈ Icc a b, f x < f y := by
    obtain ⟨d, hd₀, hdx⟩ := hd x hx
    have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hdx.Ioi_of_Ici
    obtain ⟨y, hy, hs⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Ioc_mem_nhdsGT hx.2) (ht (Ioi_mem_nhds hd₀)))
    exact ⟨y, ⟨hx.1.trans hy.1.le, hy.2⟩, (slope_pos_iff_of_le hy.1.le).mp hs⟩
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  rcases hx.2.eq_or_lt with h | h
  · subst x
    obtain ⟨y, hy, hlt⟩ := step a ⟨le_rfl, hab⟩
    exact hlt.trans_le (hm hy)
  obtain ⟨y, hy, hlt⟩ := step x ⟨hx.1, h⟩
  exact (hlt.not_ge (hm hy)).elim

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x y a b d : ℝ}

lemma B'_continuousOn : ContinuousOn (B' P) (Icc (T M) (F M)) := by
  rw [← Icc_union_Icc_eq_Icc (T_lt_R P).le (R_lt_F P).le]
  exact ContinuousOn.union_of_isClosed
    (fun _ hx => (B'_hasDeriv_regular P hx).continuousWithinAt)
    (fun _ hx => (B'_hasDeriv_quad P hx).continuousWithinAt) isClosed_Icc isClosed_Icc

private lemma B'_right_deriv (hx : x ∈ Ico (T M) (F M)) :
    ∃ d, -0.03 < d ∧ HasDerivWithinAt (B' P) d (Ici x) x := by
  rcases lt_or_ge x P.R_zero with h | h
  · have hx' : x ∈ Ico (T M) P.R_zero := ⟨hx.1, h⟩
    have hd := B'_hasDeriv_regular P (Ico_subset_Icc_self hx')
    exact ⟨_, by linarith [P.hV_ext_convex x (mem_ext P (Ico_subset_Icc_self hx'))],
      hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx')⟩
  have hd := B'_hasDeriv_quad P ⟨h, hx.2.le⟩
  exact ⟨_, by linarith [(curvature_bounds P).2],
    hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨h, hx.2⟩)⟩

private def lineTest (u x : ℝ) :=
  -1 - M.C_circ * cos (x + (x - u)) + cos (x - u) * B P x + sin (x - u) * B' P x

private lemma lineTest_continuousOn (u : ℝ) :
    ContinuousOn (lineTest P u) (Icc (T M) (F M)) := by
  have hb : ContinuousOn (B P) (Icc (T M) (F M)) :=
    fun _ hx => (B_hasDerivWithinAt P hx).continuousWithinAt
  have hd := B'_continuousOn P
  unfold lineTest
  fun_prop

private lemma lineTest_hasDeriv (u : ℝ) (hx : x ∈ Ico (T M) (F M))
    (hd : HasDerivWithinAt (B' P) d (Ici x) x) :
    HasDerivWithinAt (lineTest P u)
      (2 * M.C_circ * sin (x + (x - u)) - sin (x - u) * B P x +
        2 * cos (x - u) * B' P x + sin (x - u) * d) (Ici x) x := by
  have hb := (B_hasDerivWithinAt P (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hx)
  have ha := (hasDerivAt_id' x).sub_const u
  have hq := (((hasDerivAt_id' x).fun_add ha).cos.const_mul M.C_circ).const_sub (-1)
  convert (hq.hasDerivWithinAt.add (ha.cos.hasDerivWithinAt.mul hb)).add
    (ha.sin.hasDerivWithinAt.mul hd) using 1
  · rfl
  ring

private lemma lineTest_deriv_pos (hx : x ∈ Icc (T M) (F M)) (ha : a ∈ Ioc 0 bCap)
    (ht : x + a ∈ Icc (2.1 : ℝ) 2.5) (hd : -0.03 < d) :
    0 < 2 * M.C_circ * sin (x + a) - sin a * B P x + 2 * cos a * B' P x + sin a * d := by
  have hs : 1 / 2 ≤ sin (x + a) := by
    rw [← cos_sub_pi_div_two]
    have h₀ : 0 ≤ x + a - π / 2 := by linarith [ht.1, pi_lt_d4]
    have h₁ : x + a - π / 2 ≤ 1 := by linarith [ht.2, pi_gt_d4]
    nlinarith [one_sub_sq_div_two_le_cos (x := x + a - π / 2)]
  have hb := B_bounds P hx
  have hb' := B'_bounds P hx
  linarith [mul_le_mul_of_nonneg_left hs (C_pos M).le, (C_bounds M).1,
    mul_le_mul_of_nonneg_right (sin_le_one a) hb.1, hb.2,
    mul_le_mul_of_nonpos_right (cos_le_one a) hb'.2, hb'.1,
    mul_lt_mul_of_pos_left hd (sin_pos_on_cap ha), sin_le_one a]

lemma mass_test_strictMonoOn (u : ℝ) :
    StrictMonoOn (fun x => (1 + cos (x - u)) * (m P x (x - u) - 1))
      {x | x ∈ Icc (T M) (F M) ∧ x - u ∈ Ioc 0 bCap ∧ x + (x - u) ∈ Icc (2.1 : ℝ) 2.5} := by
  rintro x ⟨hx, ha, hl⟩ y ⟨hy, hb, hu⟩ hxy
  dsimp only
  rw [mass_test_middle P hx ha, mass_test_middle P hy hb]
  change lineTest P u x < lineTest P u y
  have hc := (lineTest_continuousOn P u).mono (Icc_subset_Icc hx.1 hy.2)
  refine lt_of_pos_right_deriv hxy hc fun t ht => ?_
  have hmid : t ∈ Ico (T M) (F M) := ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩
  have hj : t - u ∈ Ioc 0 bCap :=
    ⟨ha.1.trans_le (sub_le_sub ht.1 le_rfl), (sub_le_sub ht.2.le le_rfl).trans hb.2⟩
  have hsum : t + (t - u) ∈ Icc (2.1 : ℝ) 2.5 :=
    ⟨by linarith [hl.1, ht.1], by linarith [hu.2, ht.2]⟩
  obtain ⟨d, hd, hderiv⟩ := B'_right_deriv P hmid
  exact ⟨_, lineTest_deriv_pos P (Ico_subset_Icc_self hmid) hj hsum hd,
    lineTest_hasDeriv P u hmid hderiv⟩

lemma m_single_crossing (ha : a ∈ Ioc 0 bCap) (hb : b ∈ Ioc 0 bCap)
    (hxy : x < y) (hy : y ≤ π) (hu : x - a = y - b) :
    m P x a < 1 ∨ 1 < m P y b := by
  rcases lt_or_ge x (T M) with ht | ht
  · left
    rw [m_below P ht]
    exact zero_lt_one
  rcases le_or_gt (F M) y with hf | hf
  · exact Or.inr (one_lt_m_above P ⟨hf, hy⟩ hb)
  have hx' : x ∈ Icc (T M) (F M) := ⟨ht, (hxy.trans hf).le⟩
  have hy' : y ∈ Icc (T M) (F M) := ⟨ht.trans hxy.le, hf.le⟩
  rcases le_or_gt (x + a) 2.1 with hl | hl
  · exact Or.inl (m_lt_one_of_add_le P hx' ha hl)
  rcases le_or_gt 2.5 (y + b) with hh | hh
  · exact Or.inr (one_lt_m_of_le_add P hy' hb hh)
  have he : y - (x - a) = b := by rw [hu, sub_sub_cancel]
  have hlt := mass_test_strictMonoOn P (x - a) (a := x) (b := y)
    (by rw [mem_ofPred_eq, sub_sub_cancel]; exact ⟨hx', ha, hl.le, by linarith⟩)
    (by rw [mem_ofPred_eq, he]; exact ⟨hy', hb, by linarith, hh.le⟩) hxy
  dsimp only at hlt
  rw [sub_sub_cancel, he] at hlt
  have hca := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  have hcb := cos_pos_on_cap (Ioc_subset_Icc_self hb)
  rcases lt_or_ge (m P x a) 1 with hm | hm
  · exact Or.inl hm
  have hpos := (mul_nonneg (by positivity : 0 ≤ 1 + cos a) (sub_nonneg.mpr hm)).trans_lt hlt
  exact Or.inr (sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < 1 + cos b)).mp hpos))

lemma label_mass_single_crossing {φ z ζ σ : ℝ} (hφ : φ ∈ Icc 0 π)
    (hz : z ∈ Icc (-1) 1) (hζ : ζ ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) (hlt : z < ζ) :
    m P (r φ z σ) (j z σ) < 1 ∨ 1 < m P (r φ ζ σ) (j ζ σ) :=
  m_single_crossing P (j_mem hz hs) (j_mem hζ hs) (r_strictMono φ hs hlt)
    (r_mem hφ hζ hs).2 (by simp only [r, add_sub_cancel_right])

end DelaunayDirect.EndRegions
