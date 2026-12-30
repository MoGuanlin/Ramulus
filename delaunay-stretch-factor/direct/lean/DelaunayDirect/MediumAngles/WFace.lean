import DelaunayDirect.MediumAngles.MovingJoin

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {t u x : ℝ}

theorem middleX_nested (ht : t ∈ Icc (T M) (b M)) (hu : u ∈ Icc (T M) (b M)) (htu : t ≤ u) :
    Icc (T M + sin u) (F M + M.a0) ⊆ Icc (T M + sin t) (F M + M.a0) :=
  Icc_subset_Icc_left ((middleX_left_strictMono M).monotoneOn ht hu htu)

theorem transition_b (M : MatchingRootBounds) : transition M (b M) = T M + sin (b M) := by
  rw [transition, show crossing M (b M) = T M from crossing_beta M (T_mem_domR M)]

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem rawX_nested (ht : t ∈ Icc (T M) (b M)) (hu : u ∈ Icc (T M) (b M)) (htu : t ≤ u) :
    Icc (T M + sin u) (transition M u) ⊆ Icc (T M + sin t) (transition M t) :=
  Icc_subset_Icc ((middleX_left_strictMono M).monotoneOn ht hu htu)
    (H.transition_strictAnti.antitoneOn ht hu htu)

theorem transition_image_Icc (ht : t ∈ Icc (T M) (b M)) (hu : u ∈ Icc (T M) (b M))
    (htu : t ≤ u) :
    transition M '' Icc t u = Icc (transition M u) (transition M t) := by
  have sub := Icc_subset_Icc ht.1 hu.2
  have hm := H.transition_strictAnti.antitoneOn
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hm (sub hv) hu hv.2, hm ht (sub hv) hv.1⟩
  have hs := H.frozenX_image_Icc (H.crossing_strictAnti.antitoneOn ht hu htu)
    (H.crossing_mem hu).1 (H.crossing_mem ht).2
  have he {v : ℝ} (hv : v ∈ Icc (T M) (b M)) :
      frozenX M (crossing M v) = transition M v := by
    rw [frozenX, H.d_crossing hv, transition]
  rw [he hu, he ht] at hs
  rw [← hs]
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨ht', et⟩ := H.crossing_spec ht
  obtain ⟨hu', eu⟩ := H.crossing_spec hu
  have hr' := Icc_subset_Icc hu'.1 ht'.2 hr
  have hb := (beta_strictAnti M).antitoneOn.mono H.free_subset
  refine ⟨beta M r, ⟨et.symm.trans_le (hb hr' ht' hr.2), (hb hu' hr' hr.1).trans_eq eu⟩, ?_⟩
  rw [transition, crossing_beta M (H.free_subset hr'), frozenX, d, min_eq_left hr'.2]

theorem kt_mono_raw (ht : t ∈ Icc (T M) (b M)) (hu : u ∈ Icc (T M) (b M))
    (hx : x ∈ Icc (T M + sin u) (transition M u)) :
    MonotoneOn (fun v => kt P v x) (Icc t u) := by
  have sub := Icc_subset_Icc ht.1 hu.2
  have raw {v : ℝ} (hv : v ∈ Icc t u) := H.rawX_nested (sub hv) hu hv.2 hx
  have hr : MapsTo (fun v => x - sin v) (Icc t u) (Icc (T M) P.R_zero) := by
    intro v hv
    exact H.free_mem_profile P ⟨le_sub_iff_add_le.mpr (raw hv).1,
      (sub_le_iff_le_add.mpr (raw hv).2).trans (H.crossing_spec (sub hv)).1.2⟩
  let slope (v : ℝ) := D₀ M (x - sin v) v (B P (x - sin v)) (deriv P.V_ext (x - sin v))
  have hd (v : ℝ) (hv : v ∈ Icc t u) :
      HasDerivWithinAt (fun w => kt P w x) (slope v) (Icc t u) v := by
    have hk := k_fixedX_hasDerivWithinAt P (B_profile_hasDerivWithinAt P (hr hv))
    exact (hk.mono hr).congr_of_mem (fun _ hw => H.kt_eq_raw P (sub hw) (raw hw)) hv
  have hn (v : ℝ) (hv : v ∈ Icc t u) : 0 ≤ slope v :=
    D₀_nonneg_profile P (hr hv) (raw_acute (sub hv))
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (f' := slope)
    (fun v hv => (hd v hv).continuousWithinAt)
    (fun v hv => (hd v (interior_subset hv)).mono interior_subset)
    (fun v hv => hn v (interior_subset hv))

theorem kt_mono (ht : t ∈ Icc (T M) (b M)) (hu : u ∈ Icc (T M) (b M))
    (htu : t ≤ u) (hx : x ∈ Icc (T M + sin u) (F M + M.a0)) :
    MonotoneOn (fun v => kt P v x) (Icc t u) := by
  have frozen {v : ℝ} (hv : v ∈ Icc (T M) (b M)) (h : transition M v ≤ x) :
      MonotoneOn (fun w => kt P w x) (Icc v u) := by
    intro a ha c hc _
    exact (H.kt_frozen_of_le P hv ha.1 h).trans_le (H.kt_frozen_of_le P hv hc.1 h).ge
  rcases le_total x (transition M u) with h | h
  · exact H.kt_mono_raw P ht hu ⟨hx.1, h⟩
  rcases le_total (transition M t) x with h' | h'
  · exact frozen ht h'
  have him : x ∈ transition M '' Icc t u := by
    rw [H.transition_image_Icc ht hu htu]
    exact ⟨h, h'⟩
  obtain ⟨v, hv, he⟩ := him
  have hv' := Icc_subset_Icc ht.1 hu.2 hv
  have hraw := H.kt_mono_raw P ht hv' ⟨(middleX_nested hv' hu hv.2 hx).1, he.ge⟩
  rw [← Icc_union_Icc_eq_Icc hv.1 hv.2]
  exact hraw.union_right (frozen hv' he.le) (isGreatest_Icc hv.1) (isLeast_Icc hv.2)

theorem W_mono (α h : ℝ) : MonotoneOn (fun t => W P t α h) (Icc (T M) (b M)) := by
  intro t ht u hu htu
  have hl := H.W_isLeast_x P ht.1 α h
  have hr := H.W_isLeast_x P hu.1 α h
  rw [min_eq_left ht.2] at hl
  rw [min_eq_left hu.2] at hr
  obtain ⟨x, hx, he⟩ := hr.1
  have hk := H.kt_mono P ht hu htu hx (left_mem_Icc.mpr htu) (right_mem_Icc.mpr htu) htu
  exact (hl.2 (mem_image_of_mem _ (middleX_nested ht hu htu hx))).trans
    ((sub_le_sub_right hk _).trans_eq he)

theorem W_supplement_mono (α h : ℝ) :
    MonotoneOn (fun t => -W P (π - t) α (-h)) (Icc (π - b M) (F M)) := by
  have hs {v : ℝ} (hv : v ∈ Icc (π - b M) (F M)) : π - v ∈ Icc (T M) (b M) :=
    ⟨le_sub_comm.mp hv.2, sub_le_comm.mp hv.1⟩
  intro t ht u hu htu
  exact neg_le_neg (H.W_mono P α (-h) (hs hu) (hs ht) (sub_le_sub_left htu _))

theorem W_isLeast_frozen (ht : b M ≤ t) (α h : ℝ) :
    IsLeast ((fun x => kFrozen P x - M.C_circ * h * sin (α - x)) ''
      Icc (T M + sin (b M)) (F M + M.a0)) (W P t α h) := by
  rw [H.W_central P ht]
  simpa only [min_self, kt, lt_self_iff_false, false_and, ↓reduceIte] using
    H.W_isLeast_x P H.T_lt_b.le α h

theorem W_central_le_x₀ (ht : b M ≤ t) (α h : ℝ) :
    W P t α h ≤ kFrozen P (T M + sin (b M)) - M.C_circ * h * sin (α - (T M + sin (b M))) := by
  have hx := mem_image_of_mem (frozenX M) (left_mem_Icc.mpr (T_lt_F M).le)
  rw [H.frozenX_image, frozenX, H.d_T] at hx
  exact (H.W_isLeast_frozen P ht α h).2 (mem_image_of_mem _ hx)

theorem W_central_sum_le (ht : b M ≤ t) (α h : ℝ) :
    W P t α h + W P t α (-h) ≤ 2 * kFrozen P (T M + sin (b M)) := by
  refine (add_le_add (H.W_central_le_x₀ P ht α h) (H.W_central_le_x₀ P ht α (-h))).trans_eq ?_
  ring

theorem W_central_lt (E : EndpointSigns M) (ht : b M ≤ t) (α h : ℝ) :
    W P t α h < -W P t α (-h) := by
  rw [← zero_sub, lt_sub_iff_add_lt]
  exact (H.W_central_sum_le P ht α h).trans_lt (mul_neg_of_pos_of_neg zero_lt_two (H.k₀_neg P E))

theorem W_lt_supplement (E : EndpointSigns M) (ht : t ∈ Icc (b M) (π - b M)) (α h : ℝ) :
    W P t α h < -W P (π - t) α (-h) := by
  rw [H.W_central P (le_sub_comm.mp ht.2) α (-h), ← H.W_central P ht.1 α (-h)]
  exact H.W_central_lt P E ht.1 α h

end CrossingSigns

end

end DelaunayDirect.MediumAngles
