import DelaunayChains.Switches.SwitchProjection

namespace DelaunayChains.Switches

open ODEModel Real Set Filter Topology

noncomputable section

variable (S : ShootingBounds) {q : ℝ}

theorem switch_end_lt_pi : L_pi2 + S.H < π := by
  unfold L_pi2
  linarith [S.hH_hi, pi_gt_three]

theorem wfun_at_end : S.wfun (L_pi2 + S.H) = L_pi2 - S.H :=
  switch_partner_eq S (switch_end_lt_pi S) (switch_at_end S)

theorem wfun_strictMono : StrictMonoOn S.wfun (Ioo 0 π) := by
  intro x hx y hy hxy
  rw [← angle_maps_strictMono.1.lt_iff_lt, (S.hwfun_spec x hx.1 hx.2).2.2,
    (S.hwfun_spec y hy.1 hy.2).2.2]
  exact angle_maps_strictMono.2 hxy

theorem partner_denom_pos (hq : q ∈ Ioo 0 π) : 0 < 1 + cos (S.wfun q) := by
  have hw := S.hwfun_spec q hq.1 hq.2
  have hc := cos_lt_cos_of_nonneg_of_le_pi hw.1.le le_rfl (hw.2.1.trans hq.2)
  rw [cos_pi] at hc
  linarith

theorem wfun_deriv (hq : q ∈ Ioo 0 π) :
    HasDerivAt S.wfun ((1 - cos q) / (1 + cos (S.wfun q))) q := by
  have he : (fun x => x + sin x) ∘ S.wfun =ᶠ[𝓝 q] fun x => x - sin x := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with x hx
    exact (S.hwfun_spec x hx.1 hx.2).2.2
  have hd := (hasDerivAt_id' q).fun_sub (hasDerivAt_sin q)
  have hc : ContinuousAt S.wfun q := by
    obtain ⟨hl, hu⟩ := tendsto_order.mp (hd.continuousAt.congr he.symm)
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact (hl _ (angle_maps_strictMono.1 ha)).mono fun _ hx =>
        angle_maps_strictMono.1.lt_iff_lt.mp hx
    · exact (hu _ (angle_maps_strictMono.1 hb)).mono fun _ hx =>
        angle_maps_strictMono.1.lt_iff_lt.mp hx
  exact HasDerivAt.of_comp_left hc
    ((hasDerivAt_id' _).fun_add (hasDerivAt_sin _)) hd (partner_denom_pos S hq).ne' he

theorem d_turn_deriv (hq : q ∈ Ioo 0 π) :
    HasDerivAt (d_turn S.wfun) (1 - (1 - cos q) / (1 + cos (S.wfun q))) q :=
  (hasDerivAt_id' q).fun_sub (wfun_deriv S hq)

theorem partner_slope_le_one (hq : q ∈ Ioc 0 (L_pi2 + S.H)) :
    (1 - cos q) / (1 + cos (S.wfun q)) ≤ 1 := by
  have hπ := hq.2.trans_lt (switch_end_lt_pi S)
  have hw := S.hwfun_spec q hq.1 hπ
  have ha := (switch_partner_le_iff S hw).mpr hq.2
  have hle : q ≤ π - S.wfun q := by unfold L_pi2 at *; linarith [hq.2]
  have hc := cos_le_cos_of_nonneg_of_le_pi hq.1.le (sub_le_self π hw.1.le) hle
  rw [cos_pi_sub] at hc
  exact (div_le_one (partner_denom_pos S ⟨hq.1, hπ⟩)).mpr (by linarith)

theorem d_turn_nonneg (hq : q ∈ Icc 0 (L_pi2 + S.H)) : 0 ≤ d_turn S.wfun q := by
  rcases hq.1.eq_or_lt with h | h
  · simp [d_turn, ← h, S.hwfun_zero]
  exact sub_nonneg.mpr (S.hwfun_spec q h (hq.2.trans_lt (switch_end_lt_pi S))).2.1.le

theorem d_turn_monotone : MonotoneOn (d_turn S.wfun) (Icc 0 (L_pi2 + S.H)) := by
  have hd (x) (hx : x ∈ Ioc 0 (L_pi2 + S.H)) :=
    d_turn_deriv S ⟨hx.1, hx.2.trans_lt (switch_end_lt_pi S)⟩
  have hm : MonotoneOn (d_turn S.wfun) (Ioc 0 (L_pi2 + S.H)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun _ hx => sub_nonneg.mpr (partner_slope_le_one S (interior_subset hx)))
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with h | h
  · simpa [d_turn, ← h, S.hwfun_zero] using d_turn_nonneg S hy
  exact hm ⟨h, hx.2⟩ ⟨h.trans_le hxy, hy.2⟩ hxy

theorem d_turn_at_end : d_turn S.wfun (L_pi2 + S.H) = 2 * S.H := by
  rw [d_turn, wfun_at_end]
  ring

theorem d_turn_deriv_at_end : HasDerivAt (d_turn S.wfun) 0 (L_pi2 + S.H) := by
  have hq : L_pi2 + S.H ∈ Ioo 0 π :=
    ⟨add_pos pi_div_two_pos S.hH_root.1, switch_end_lt_pi S⟩
  refine (d_turn_deriv S hq).congr_deriv ?_
  have he : cos (L_pi2 + S.H) = -cos (S.wfun (L_pi2 + S.H)) := by
    rw [← cos_pi_sub, wfun_at_end, show π - (L_pi2 - S.H) = L_pi2 + S.H by
      unfold L_pi2; ring]
  rw [he, sub_neg_eq_add, div_self (partner_denom_pos S hq).ne', sub_self]

end

end DelaunayChains.Switches
