import DelaunayDirect.EndRegions.TableAngle
import DelaunayDirect.EndRegions.TableMinimum

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} {h r t t' : ℝ}

namespace SignedTable

lemma half_pi_mem_gap (M : MatchingRootBounds) : P_pi2 ∈ Ioo (T M) (F M) := by
  have ht := (T_bounds M).2.trans bCap_lt_half_pi
  exact ⟨ht, by unfold P_pi2 F; linarith⟩

lemma T_pos (M : MatchingRootBounds) : 0 < T M := by linarith [M.hr0_bounds]

lemma T_add_sin (M : MatchingRootBounds) : T M + sin (T M) = P_pi2 := by
  rw [sin_T, T, r0_of, sub_add_cancel]

abbrev beta (M : MatchingRootBounds) := M.beta_fam M.C_circ

lemma T_mem_domR (M : MatchingRootBounds) : T M ∈ domR :=
  ⟨by linarith [M.hr0_bounds], by linarith [M.hr0_bounds]⟩

lemma beta_mem (hr : r ∈ domR) : beta M r ∈ Ioo 0 P_pi2 :=
  M.hbeta_mem _ (C_mem_boxI M) r hr

theorem beta_eq_odeAngle (hr : r ∈ Icc (T M) (135 / 100)) :
    beta M r = odeAngle M.C_circ r (M.V_fam M.C_circ r) := by
  have hc := C_mem_boxI M
  have hj : r ∈ domR := ⟨(T_mem_domR M).1.trans hr.1, hr.2⟩
  have hv := ((M.hV_reg _ hc).2 r hj).1
  have hb : 1 < M.C_circ * sin r := lt_trans (by norm_num : (1 : ℝ) < 1.1)
    (profile_b_lower M.ha0_root hc ⟨hr.1, hr.2.trans (by norm_num)⟩)
  exact (odeObj_existsUnique_min hv hb).unique
    ⟨beta_mem hj, fun j h => M.hbeta_min _ hc r hj j h⟩ (odeAngle_spec hv hb)

theorem beta_ext_eq_beta (P : ProfileBounds M) (hr : r ∈ Icc (T M) (135 / 100)) :
    P.beta_ext r = beta M r := by
  have hc := C_mem_boxI M
  have he : r ∈ domExt M.a0 := ⟨hr.1, hr.2.trans (by norm_num)⟩
  rw [beta_eq_odeAngle hr, ← commonProfile_eq hc P.hV_ext_reg hr]
  exact ((regularODE_domExt_smooth M.ha0_root hc P.hV_ext_reg).2.2 r he _).mp
    ⟨P.hbeta_ext_mem r he, fun j h => P.hbeta_ext_min r he j h⟩

theorem beta_T_bounds (M : MatchingRootBounds) : beta M (T M) ∈ Ioo 1.0692 1.0693 := by
  rw [beta_eq_odeAngle ⟨le_rfl, (T_mem_domR M).2⟩, (M.hV_reg _ (C_mem_boxI M)).1]
  exact odeAngle_initial_bounds M.ha0_root (C_mem_boxI M)

lemma T_lt_beta_T (M : MatchingRootBounds) : T M < beta M (T M) := by
  linarith [M.hr0_bounds, (beta_T_bounds M).1]

def central (h : ℝ) : PhysState := ⟨P_pi2, P_pi2, 0, h⟩

def fan (h t : ℝ) : PhysState := ⟨t, t, P_pi2 - t, h⟩

theorem central_interior_iff : (central h).IsInterior ↔ h ∈ Ioo (-1) 1 := by
  have hp : π / 2 < π := by linarith [pi_pos]
  simp [PhysState.IsInterior, central, P_pi2, pi_pos, hp,
    show π / 2 + π / 2 = π by ring]

theorem central_not_mem_endDomain (M : MatchingRootBounds) (h : ℝ) :
    coordsOfState (central h) ∉ endDomain M := by
  obtain ⟨hl, hu⟩ := half_pi_mem_gap M
  exact fun he => (mem_endDomain_iff.mp he).2.elim hl.not_ge hu.not_ge

lemma fan_half_pi (h : ℝ) : fan h P_pi2 = central h := by
  rw [fan, sub_self, central]

lemma fan_alpha (h t : ℝ) : (fan h t).alpha = P_pi2 := add_sub_cancel _ _

lemma fan_displacement (ht : t ∈ Icc (T M) P_pi2) :
    (fan h t).e ∈ Icc 0 (sin t) := by
  refine ⟨sub_nonneg.mpr ht.2, sub_le_iff_le_add'.mpr ?_⟩
  rw [← T_add_sin M, ← e_strictMono.le_iff_le, e_of_add_sin, e_of_add_sin]
  exact ht.1

theorem fan_interior (hh : h ∈ Ioo (cos (T M + T M)) 1) (ht : t ∈ Icc (T M) P_pi2) :
    (fan h t).IsInterior := by
  have ht₀ := (T_pos M).trans_le ht.1
  have hπ : t + t ≤ π := by unfold P_pi2 at ht; linarith [ht.2]
  have htπ : t < π := by linarith
  have hw := cos_le_cos_of_nonneg_of_le_pi (add_nonneg (T_pos M).le (T_pos M).le)
    hπ (add_le_add ht.1 ht.1)
  have hd := fan_displacement (h := h) ht
  refine ⟨ht₀, htπ, ht₀, htπ, (abs_of_nonneg hd.1).le.trans hd.2, hw.trans_lt hh.1, ?_⟩
  change h < cos (t - t)
  simpa only [sub_self, cos_zero] using hh.2

theorem fan_face (hh : h ∈ Ioo (cos (T M + T M)) 1) (ht : t ∈ Icc (T M) P_pi2)
    (ht' : t' ∈ Icc (T M) t) : IsFaceStep (fan h t) (fan h t') := by
  refine ⟨.inr (.inr (fan_interior hh ht)),
    .inr (.inr (fan_interior hh ⟨ht'.1, ht'.2.trans ht.2⟩)), rfl, ?_⟩
  change |t' - t| ≤ t - t'
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht'.2)]

variable (P : ProfileBounds M)

lemma fan_T : fan (H P (T M) (T M)) (T M) = positive P (T M) (T M) := by
  rw [fan, positive, show P_pi2 - T M = sin (T M) from sub_eq_of_eq_add' (T_add_sin M).symm]

theorem k_T : k P (T M) (T M) = 0 := by
  have hv : P.V_ext (T M) = M.C_circ * cos (T M) - 1 := P.hV_ext_reg.1
  rw [k, hv, sin_add]
  linear_combination -(T_add_sin M)

lemma endDomain_iff_at_T {s : PhysState} (hs : s.IsInterior) (ht : s.t ∈ Icc (T M) P_pi2) :
    coordsOfState s ∈ endDomain M ↔ s.t = T M := by
  rw [mem_endDomain_iff, and_iff_right (IsClosedState.of_physical (.inr (.inr hs))),
    or_iff_left (ht.2.trans_lt (half_pi_mem_gap M).2).not_ge]
  exact ⟨fun h => h.antisymm ht.1, Eq.le⟩

end SignedTable

open SignedTable

namespace EndRegionBounds

variable {P : ProfileBounds M} (cert : EndRegionBounds M P)
include cert

lemma T_mem_arm : T M ∈ Icc (T M) M.x_star := ⟨le_rfl, cert.x_star_regular.1.le⟩

lemma fan_height : H P (T M) (T M) ∈ Ioo (cos (T M + T M)) 1 := by
  have ht : T M ∈ Ioo 0 π := ⟨T_pos M, (cuts M).2.1.trans (cuts M).2.2⟩
  simpa only [sub_self, cos_zero] using (height_iff P ht).mpr (cert.aStar_mem cert.T_mem_arm)

theorem fan_physical (ht : t ∈ Icc (T M) P_pi2) :
    (fan (H P (T M) (T M)) t).IsInterior :=
  fan_interior cert.fan_height ht

theorem fan_mem_endDomain_iff (ht : t ∈ Icc (T M) P_pi2) :
    coordsOfState (fan (H P (T M) (T M)) t) ∈ endDomain M ↔ t = T M :=
  endDomain_iff_at_T (cert.fan_physical ht) ht

theorem Kend_T : Kend P (positive P (T M) (T M)) = 0 :=
  (cert.Kend_positive_eq_k cert.T_mem_arm ⟨T_pos M, le_rfl⟩).trans (k_T P)

theorem Kend_fan (ht : t ∈ Icc (T M) P_pi2)
    (he : coordsOfState (fan (H P (T M) (T M)) t) ∈ endDomain M) :
    Kend P (fan (H P (T M) (T M)) t) = 0 := by
  rw [(cert.fan_mem_endDomain_iff ht).mp he, fan_T, cert.Kend_T]

theorem initial_saturated (ht : t ∈ Icc (T M) (beta M (T M))) :
    (positive P (T M) t).IsSaturated :=
  cert.positive_saturated cert.T_mem_arm ⟨(T_pos M).trans_le ht.1,
    (ht.2.trans_lt (beta_mem (T_mem_domR M)).2).trans
      ((half_pi_mem_gap M).2.trans (cuts M).2.2)⟩

theorem initial_mem_endDomain_iff (ht : t ∈ Icc (T M) (beta M (T M))) :
    coordsOfState (positive P (T M) t) ∈ endDomain M ↔ t = T M :=
  endDomain_iff_at_T (cert.initial_saturated ht).1
    ⟨ht.1, ht.2.trans (beta_mem (T_mem_domR M)).2.le⟩

theorem Kend_initial (ht : t ∈ Icc (T M) (beta M (T M)))
    (he : coordsOfState (positive P (T M) t) ∈ endDomain M) :
    Kend P (positive P (T M) t) = k P (T M) t := by
  rw [(cert.initial_mem_endDomain_iff ht).mp he, cert.Kend_T, k_T]

theorem initial_end_states :
    (central '' Ioo (-1) 1 ∪ fan (H P (T M) (T M)) '' Icc (T M) P_pi2 ∪
      positive P (T M) '' Icc (T M) (beta M (T M))) ∩ coordsOfState ⁻¹' endDomain M =
        {positive P (T M) (T M)} := by
  ext s
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hs, he⟩
    rcases hs with ((⟨h, _, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact (central_not_mem_endDomain M h he).elim
    · rw [(cert.fan_mem_endDomain_iff ht).mp he, fan_T]
    · rw [(cert.initial_mem_endDomain_iff ht).mp he]
  · rintro rfl
    have ht : T M ∈ Icc (T M) (beta M (T M)) := ⟨le_rfl, (T_lt_beta_T M).le⟩
    exact ⟨Or.inr ⟨_, ht, rfl⟩, (cert.initial_mem_endDomain_iff ht).mpr rfl⟩

end EndRegionBounds
end DelaunayDirect.EndRegions
