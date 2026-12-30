import DelaunayDirect.EndRegions.MassTransition

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z ζ σ a : ℝ}

def mRight (x a : ℝ) :=
  if x = F M then massWith P x a (M.C_circ * sin x) else m P x a

lemma mRight_test (x : ℝ) (ha : a ∈ Ioc 0 bCap) :
    (mRight P x a < 1 ↔ m P x a < 1) ∧ (1 < mRight P x a ↔ 1 < m P x a) := by
  by_cases h : x = F M
  · subst x
    obtain ⟨hl, hj⟩ := m_F_bounds P ha
    have hr := hl.trans hj
    simp only [mRight, ite_true, hl.not_gt, hr.not_gt, hl, hr, iff_self, and_self]
  simp only [mRight, ite_eq_right h, iff_self, and_self]

lemma w_hasDerivWithinAt_right (φ : ℝ) (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    HasDerivWithinAt (fun y => w P φ y σ) (mRight P (r φ z σ) (j z σ)) (Ici z) z := by
  by_cases hf : r φ z σ = F M
  · rw [hf, mRight, ite_eq_left rfl]
    exact (w_hasDerivWithinAt_F P hz hs hf).2
  rw [mRight, ite_eq_right hf]
  by_cases ht : r φ z σ = T M
  · rw [ht]
    exact (w_hasDerivWithinAt_T P hz hs ht).2
  exact (w_hasDerivAt P hz hs ht hf).hasDerivWithinAt

private lemma w_sub_hasDerivWithinAt_right (φ : ℝ) (hz : z ∈ Icc (-1) 1)
    (hs : σ ∈ Ioc 0 bCap) :
    HasDerivWithinAt (fun y => w P φ y σ - y) (mRight P (r φ z σ) (j z σ) - 1) (Ici z) z :=
  (w_hasDerivWithinAt_right P φ hz hs).fun_sub (hasDerivWithinAt_id z (Ici z))

lemma w_sub_right_deriv_single_crossing (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (hζ : ζ ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) (hlt : z < ζ) :
    derivWithin (fun y => w P φ y σ - y) (Ici z) z < 0 ∨
      0 < derivWithin (fun y => w P φ y σ - y) (Ici ζ) ζ := by
  rw [(w_sub_hasDerivWithinAt_right P φ hz hs).derivWithin (uniqueDiffWithinAt_Ici z),
    (w_sub_hasDerivWithinAt_right P φ hζ hs).derivWithin (uniqueDiffWithinAt_Ici ζ),
    sub_neg, sub_pos, (mRight_test P _ (j_mem hz hs)).1, (mRight_test P _ (j_mem hζ hs)).2]
  exact label_mass_single_crossing P hφ hz hζ hs hlt

private lemma w_sub_continuousOn (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (hζ : ζ ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    ContinuousOn (fun y => w P φ y σ - y) (Icc z ζ) :=
  ((w_continuousOn_label P hφ hs).mono (Icc_subset_Icc hz.1 hζ.2)).sub continuousOn_id

lemma w_sub_lt_of_m_le (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hζ : ζ ∈ Icc (-1) 1)
    (hs : σ ∈ Ioc 0 bCap) (hlt : z < ζ) (hm : m P (r φ ζ σ) (j ζ σ) ≤ 1) :
    w P φ ζ σ - ζ < w P φ z σ - z := by
  apply neg_lt_neg_iff.mp
  refine lt_of_pos_right_deriv (f := fun y => -(w P φ y σ - y)) hlt
    (w_sub_continuousOn P hφ hz hζ hs).neg fun y hy => ?_
  have hy' := Icc_subset_Icc hz.1 hζ.2 (Ico_subset_Icc_self hy)
  have ht := (label_mass_single_crossing P hφ hy' hζ hs hy.2).resolve_right hm.not_gt
  have hr := (mRight_test P _ (j_mem hy' hs)).1.mpr ht
  exact ⟨_, neg_pos.mpr (sub_neg.mpr hr), (w_sub_hasDerivWithinAt_right P φ hy' hs).neg⟩

lemma w_sub_lt_of_one_lt_m (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hζ : ζ ∈ Icc (-1) 1)
    (hs : σ ∈ Ioc 0 bCap) (hlt : z < ζ) (hm : 1 < m P (r φ z σ) (j z σ)) :
    w P φ z σ - z < w P φ ζ σ - ζ := by
  refine lt_of_pos_right_deriv (f := fun y => w P φ y σ - y) hlt
    (w_sub_continuousOn P hφ hz hζ hs) fun y hy => ?_
  have hy' := Icc_subset_Icc hz.1 hζ.2 (Ico_subset_Icc_self hy)
  have ht : 1 < m P (r φ y σ) (j y σ) := by
    rcases hy.1.eq_or_lt with he | he
    · rwa [← he]
    exact (label_mass_single_crossing P hφ hz hy' hs he).resolve_left hm.not_gt
  have hr := (mRight_test P _ (j_mem hy' hs)).2.mpr ht
  exact ⟨_, sub_pos.mpr hr, w_sub_hasDerivWithinAt_right P φ hy' hs⟩

lemma w_sub_split (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    ∃ c ∈ Icc z 1, AntitoneOn (fun y => w P φ y σ - y) (Icc z c) ∧
      MonotoneOn (fun y => w P φ y σ - y) (Icc c 1) := by
  have h₁ : (1 : ℝ) ∈ Icc (-1) 1 := right_mem_Icc.mpr (by norm_num)
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hz.2)
    (w_sub_continuousOn P hφ hz h₁ hs)
  have sub := Icc_subset_Icc hz.1 (le_refl (1 : ℝ))
  refine ⟨c, hc, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ Icc z 1 := ⟨hx.1, hx.2.trans hc.2⟩
    rcases hy.2.eq_or_lt with h | h
    · subst y
      exact hmin hx'
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    have hy' : y ∈ Icc z 1 := ⟨hy.1, hy.2.trans hc.2⟩
    have hm : m P (r φ y σ) (j y σ) ≤ 1 := le_of_not_gt fun hgt =>
      (w_sub_lt_of_one_lt_m P hφ (sub hy') (sub hc) hs h hgt).not_ge (hmin hy')
    exact (w_sub_lt_of_m_le P hφ (sub hx') (sub hy') hs hxy hm).le
  intro x hx y hy hxy
  have hy' : y ∈ Icc z 1 := ⟨hc.1.trans hy.1, hy.2⟩
  rcases hx.1.eq_or_lt with h | h
  · subst x
    exact hmin hy'
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hx' : x ∈ Icc z 1 := ⟨hc.1.trans hx.1, hx.2⟩
  have hm : 1 < m P (r φ x σ) (j x σ) := lt_of_not_ge fun hle =>
    (w_sub_lt_of_m_le P hφ (sub hc) (sub hx') hs h hle).not_ge (hmin hx')
  exact (w_sub_lt_of_one_lt_m P hφ (sub hx') (sub hy') hs hxy hm).le

def b₁ (φ z σ : ℝ) := max (w P φ z σ) (A₁ P φ z)

lemma w_eq_A₁_one (φ : ℝ) (hs : σ ∈ Ioc 0 bCap) : w P φ 1 σ = A₁ P φ 1 := by
  simpa only [sub_self, sub_zero] using w_one_sub P φ 1 hs

lemma b₁_one (φ : ℝ) (hs : σ ∈ Ioc 0 bCap) : b₁ P φ 1 σ = G P φ := by
  rw [b₁, ← w_eq_A₁_one P φ hs, max_self, w_one P φ hs]

lemma w_sub_le_b₁ (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap)
    (hζ : ζ ∈ Icc z 1) : w P φ ζ σ - (ζ - z) ≤ b₁ P φ z σ := by
  obtain ⟨c, hc, hl, hr⟩ := w_sub_split P hφ hz hs
  rcases le_total ζ c with h | h
  · have hle := hl ⟨le_rfl, hc.1⟩ ⟨hζ.1, h⟩ hζ.1
    dsimp only at hle
    exact le_trans (by linarith : w P φ ζ σ - (ζ - z) ≤ w P φ z σ) (le_max_left _ _)
  have hle := hr ⟨h, hζ.2⟩ ⟨hc.2, le_rfl⟩ hζ.2
  dsimp only at hle
  exact le_trans (by linarith [w_one_sub P φ z hs] : w P φ ζ σ - (ζ - z) ≤ A₁ P φ z)
    (le_max_right _ _)

theorem b₁_isGreatest (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    IsGreatest ((fun ζ => w P φ ζ σ - (ζ - z)) '' Icc z 1) (b₁ P φ z σ) := by
  constructor
  · rcases le_total (w P φ z σ) (A₁ P φ z) with h | h
    · exact ⟨1, ⟨hz.2, le_rfl⟩, (w_one_sub P φ z hs).trans (max_eq_right h).symm⟩
    refine ⟨z, ⟨le_rfl, hz.2⟩, ?_⟩
    simp only [sub_self, sub_zero, b₁, max_eq_left h]
  rintro _ ⟨ζ, hζ, rfl⟩
  exact w_sub_le_b₁ P hφ hz hs hζ

lemma m_le_one_of_raw_wins (hφ : φ ∈ Icc 0 π) (hz : z ∈ Ico (-1) 1) (hs : σ ∈ Ioc 0 bCap)
    (hwin : A₁ P φ z ≤ w P φ z σ) : m P (r φ z σ) (j z σ) ≤ 1 := by
  apply le_of_not_gt
  intro hm
  have h := w_sub_lt_of_one_lt_m P hφ (Ico_subset_Icc_self hz)
    ⟨by norm_num, le_rfl⟩ hs hz.2 hm
  linarith [w_one_sub P φ z hs]

lemma mRight_le_one_of_raw_wins (hφ : φ ∈ Icc 0 π) (hz : z ∈ Ico (-1) 1)
    (hs : σ ∈ Ioc 0 bCap) (hwin : A₁ P φ z ≤ w P φ z σ) :
    mRight P (r φ z σ) (j z σ) ≤ 1 := by
  have hm := m_le_one_of_raw_wins P hφ hz hs hwin
  exact le_of_not_gt fun h => hm.not_gt
    ((mRight_test P _ (j_mem (Ico_subset_Icc_self hz) hs)).2.mp h)

lemma one_le_m_of_added_wins (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (hs : σ ∈ Ioc 0 bCap) (hwin : w P φ z σ < A₁ P φ z) : 1 ≤ m P φ σ := by
  rcases hz.2.eq_or_lt with he | hlt
  · subst z
    exact (hwin.ne (w_eq_A₁_one P φ hs)).elim
  apply le_of_not_gt
  intro hm
  have hm' : m P (r φ 1 σ) (j 1 σ) ≤ 1 := by rw [r_one, j_one]; exact hm.le
  have h := w_sub_lt_of_m_le P hφ hz ⟨by norm_num, le_rfl⟩ hs hlt hm'
  linarith [w_one_sub P φ z hs]

theorem b₁_winner (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hs : σ ∈ Ioc 0 bCap) :
    (b₁ P φ z σ = w P φ z σ ∧ m P (r φ z σ) (j z σ) ≤ 1) ∨
    (b₁ P φ z σ = A₁ P φ z ∧ 1 ≤ m P φ σ) := by
  rcases le_or_gt (A₁ P φ z) (w P φ z σ) with hw | hw
  · rw [b₁, max_eq_left hw]
    rcases hz.2.eq_or_lt with he | hlt
    · subst z
      rw [r_one, j_one, w_eq_A₁_one P φ hs]
      exact (le_total (m P φ σ) 1).imp (fun h => ⟨rfl, h⟩) (fun h => ⟨rfl, h⟩)
    exact Or.inl ⟨rfl, m_le_one_of_raw_wins P hφ ⟨hz.1, hlt⟩ hs hw⟩
  exact Or.inr ⟨max_eq_right hw.le, one_le_m_of_added_wins P hφ hz hs hw⟩

end DelaunayDirect.EndRegions
