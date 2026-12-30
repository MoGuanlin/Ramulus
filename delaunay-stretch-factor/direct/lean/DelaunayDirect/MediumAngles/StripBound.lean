import DelaunayDirect.MediumAngles.StripSegment

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M)
  {A₀ s₀ A s d l u x : ℝ}

theorem OutsideCenterTest.center_pos (hc : OutsideCenterTest P A s A₀ s₀ l u)
    (hs₀ : s₀ ∈ Icc 0 stripCap) :
    0 < exteriorExpr P A₀ s₀ (stripAngle s₀) + l := by
  obtain ⟨hd₀, he₀⟩ := stripAngle_spec hs₀
  rw [exteriorExpr, sincRatio_eq hs₀ hd₀ he₀]
  exact hc.1 _ hd₀ he₀

theorem OutsideCenterTest.pos (hc : OutsideCenterTest P A s A₀ s₀ l u)
    (hA₀ : A₀ ∈ stripBand) (hs₀ : s₀ ∈ Ioc 0 stripCap)
    (hA : A ∈ stripBand) (hs : s ∈ Ioc 0 stripCap)
    (hd : d ∈ Icc 0 stripCap) (he : d + sin d = s - sin s) :
    0 < exteriorExpr P A s d := by
  have hm := Ioc_subset_Icc_self hs₀
  obtain ⟨hd₀, he₀⟩ := stripAngle_spec hm
  have hinc := exteriorExpr_sub_mem_Icc P hA₀ hs₀ hA hs hd₀ he₀ hd he hc.2
  exact (hc.center_pos P hm).trans_le (le_sub_iff_add_le'.mp hinc.1)

theorem OutsideSign.pos (O : OutsideSign P) (hout : stripExterior A s)
    (hd : d ∈ Icc 0 stripCap) (he : d + sin d = s - sin s) :
    0 < exteriorExpr P A s d := by
  rcases O A s hout with h | ⟨hs, A₀, hA₀, s₀, hs₀, l, u, hc⟩
  · exact h d hd he
  have hpos : 0 < s := lt_trans (by norm_num) hs
  exact hc.pos P (Ioo_subset_Icc_self hA₀) (Ioo_subset_Ioc_self hs₀)
    hout.1 ⟨hpos, hout.2.1.2⟩ hd he

theorem OutsideSign.stripJ_pos (O : OutsideSign P) (hs : s ∈ Icc 0 stripCap)
    (hA : x + sin s ∈ stripBand) (hx : (x, s) ∉ stripContactCover) :
    0 < stripJ P x s := by
  have hout : stripExterior (x + sin s) s :=
    ⟨hA, hs, by rwa [add_sub_cancel_right]⟩
  obtain ⟨hd, he⟩ := stripAngle_spec hs
  rw [stripJ_eq_exterior P x hs hd he]
  exact O.pos P hout hd he

theorem saturationTrial_le_strip (O : OutsideSign P) (hx : x ≤ P.R_zero)
    (hs : s ∈ Icc (T M) saturationCap) (hA : x + sin s ∈ stripBand) :
    saturationTrial P x s ≤ B P x :=
  saturationTrial_le_of_exterior P
    (fun _ _ hout _ hd he => (O.pos P hout hd he).le) hx hs hA

theorem TightSign.off_strip (Q : TightSign P) (hx : x ∈ Icc 0 P.R_zero)
    (hs : s ∈ Icc 0 saturationCap) (hA : x + sin s ∉ stripBand) :
    saturationTrial P x s < B P x := by
  obtain ⟨hd, he⟩ := stripAngle_spec (Icc_subset_Icc_right saturationCap_le_stripCap hs)
  rw [saturationTrial_sinc P x hs]
  exact Q x hx s hs hA _ hd he

theorem saturationTrial_le_profile (O : OutsideSign P) (Q : TightSign P)
    (hx : x ∈ Icc (T M) P.R_zero) (hs : s ∈ Icc (T M) saturationCap) :
    saturationTrial P x s ≤ B P x := by
  by_cases hA : x + sin s ∈ stripBand
  · exact saturationTrial_le_strip P O hx.2 hs hA
  have hT := (T_acute M).1.le
  exact (Q.off_strip P (Icc_subset_Icc_left hT hx) (Icc_subset_Icc_left hT hs) hA).le

theorem saturationTrial_eq_mem_contact (O : OutsideSign P) (Q : TightSign P)
    (hx : x ∈ Icc 0 P.R_zero) (hs : s ∈ Icc 0 saturationCap)
    (he : saturationTrial P x s = B P x) :
    x + sin s ∈ stripBand ∧ (x, s) ∈ stripContactCover := by
  have hA : x + sin s ∈ stripBand := by
    by_contra h
    exact (Q.off_strip P hx hs h).ne he
  refine ⟨hA, ?_⟩
  by_contra h
  have hj := O.stripJ_pos P (Icc_subset_Icc_right saturationCap_le_stripCap hs) hA h
  exact (sub_pos.mp (hj.trans_le (stripJ_le_saturationGap P hx.2 hs hA))).ne he

theorem saturationTrial_lt_profile (O : OutsideSign P) (Q : TightSign P)
    (hx : x ∈ Icc (T M) P.R_zero) (hs : s ∈ Icc (T M) saturationCap) :
    saturationTrial P x s < B P x := by
  refine lt_of_le_of_ne (saturationTrial_le_profile P O Q hx hs) fun he => ?_
  have hT := (T_acute M).1.le
  have hc := saturationTrial_eq_mem_contact P O Q
    (Icc_subset_Icc_left hT hx) (Icc_subset_Icc_left hT hs) he
  exact saturation_not_mem_contact x hs.1 hc.2

theorem saturationTrial_lt_R (Q : TightSign P) (hs : s ∈ Icc (T M) saturationCap) :
    saturationTrial P P.R_zero s < B P P.R_zero := by
  have hT := (T_acute M).1.le
  have hR := hT.trans (R_mem P).1.le
  apply Q.off_strip P (right_mem_Icc.mpr hR) (Icc_subset_Icc_left hT hs)
  intro hA
  have hsin := a_le_middle_sin (Icc_subset_Icc_right (saturationCap_mem M).2.le hs)
  linarith only [hA.2, hsin, M.ha0_root.1, P.hR_bounds.1]

end

end DelaunayDirect.MediumAngles
