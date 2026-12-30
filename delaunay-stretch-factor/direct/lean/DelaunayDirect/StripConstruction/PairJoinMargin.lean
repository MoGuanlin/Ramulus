import DelaunayDirect.StripConstruction.PairJoin

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set Filter DirectModel

namespace GroupProfile

variable (p : GroupProfile)

def JoinMargin : Prop :=
  ∀ r ∈ interior domR, 20 / 100 < 1 + cos (p.β r) * deriv p.β r

theorem ofMatch_joinMargin (M : MatchingRootBounds) : (ofMatch M).JoinMargin :=
  fun r hr => (M.hbeta_deriv r (interior_subset hr)).2

theorem join_coeff_gt (hm : p.JoinMargin) {r : ℝ} (hr : r ∈ interior domR) :
    20 / 100 / cos (p.β r) < deriv p.β r + 1 / cos (p.β r) := by
  have hv := p.beta_mem _ (interior_subset hr)
  have hc := cos_pos_of_mem_Ioo (show p.β r ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨(neg_lt_zero.mpr (half_pos pi_pos)).trans hv.1, hv.2⟩)
  rw [div_lt_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne', mul_comm, add_comm]
  exact hm r hr

theorem join_slope_bounds (hm : p.JoinMargin) {r : ℝ} (hr : r ∈ interior domR)
    (hv : p.β r ∈ Icc (p.β p.x_star) (p.β (82 / 100))) :
    -deriv p.β r ≤ p.secBound ∧ 20 / 100 < deriv p.β r + 1 / cos (p.β r) := by
  have hc := p.control_lower_pos.2.trans_le (p.control_lower_bounds hv).2
  have h : 20 / 100 ≤ 20 / 100 / cos (p.β r) :=
    (le_div_iff₀ hc).mpr (mul_le_of_le_one_right (by norm_num) (cos_le_one _))
  have h' := h.trans_lt (p.join_coeff_gt hm hr)
  exact ⟨by linarith only [h', p.sec_le hv], h'⟩

end GroupProfile

namespace PairSchedule

variable {p : GroupProfile} {n : ℕ} (s : PairSchedule p n)

theorem join_interval (i j : Fin n) :
    Icc (s.μ i) (s.μ j) ⊆ interior domR :=
  (Icc_subset_Icc (s.midpoint_mem i).1.le (s.midpoint_mem j).2.le).trans
    (p.segment_interior s.hr)

theorem join_beta_mem {i j : Fin n} {ξ : ℝ} (hξ : ξ ∈ Ioo (s.μ i) (s.μ j)) :
    p.β ξ ∈ Icc (p.β (s.μ j)) (p.β (s.μ i)) := by
  have h := interior_subset (s.join_interval i j (Ioo_subset_Icc_self hξ))
  exact ⟨(p.beta_strictAntiOn h (interior_subset (s.midpoint_interior j)) hξ.2).le,
    (p.beta_strictAntiOn (interior_subset (s.midpoint_interior i)) h hξ.1).le⟩

theorem join_mean_value (i j : Fin n) (hij : i.succ = j.castSucc) :
    ∃ ξ ∈ Ioo (s.μ i) (s.μ j),
      p.β (s.μ j) - p.β (s.μ i) = 2 * s.t * deriv p.β ξ := by
  have ht := mul_pos (by norm_num : (0 : ℝ) < 2) s.t_pos
  have he : s.μ j - s.μ i = 2 * s.t := by rw [s.midpoint_step i j hij, add_sub_cancel_left]
  have hI := s.join_interval i j
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope p.β (sub_pos.mp (he.symm ▸ ht))
    (p.beta_continuousOn.mono (hI.trans interior_subset))
    (fun r hr => (differentiableAt_of_deriv_ne_zero
      (p.beta_deriv_neg r (hI (Ioo_subset_Icc_self hr))).ne).differentiableWithinAt)
  rw [he, eq_div_iff ht.ne', mul_comm] at hd
  exact ⟨ξ, hξ, hd.symm⟩

theorem join_gap_error_mean (hm : p.JoinMargin) (i j : Fin n) (hij : i.succ = j.castSucc) :
    ∃ ξ ∈ Ioo (s.μ i) (s.μ j),
      20 / 100 < deriv p.β ξ + 1 / cos (p.β ξ) ∧
      ∀ v ∈ Icc (p.β (s.μ j)) (p.β (s.μ i)),
        |π - s.joinSum i j - 2 * s.t * (deriv p.β ξ + 1 / cos v)| ≤
          10 / 3 * p.secBound ^ 3 * s.t ^ 2 := by
  obtain ⟨ξ, hξ, he⟩ := s.join_mean_value i j hij
  have hv := s.join_beta_mem hξ
  obtain ⟨hd, hc⟩ := p.join_slope_bounds hm (s.join_interval i j (Ioo_subset_Icc_self hξ))
    ⟨(s.beta_bounds j).1.le.trans hv.1, hv.2.trans (s.beta_bounds i).2.le⟩
  have hb : p.β (s.μ i) - p.β (s.μ j) ≤ 2 * s.t * p.secBound := by
    rw [← neg_sub, he, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg zero_le_two s.t_pos.le)
  refine ⟨ξ, hξ, hc, fun v h => ?_⟩
  have ha := s.join_gap_error_at i j hij h hb
  rw [he, ← mul_one_div, ← mul_add] at ha
  exact ha.trans_eq (by ring)

theorem join_gap_lower (hm : p.JoinMargin) (i j : Fin n) (hij : i.succ = j.castSucc) :
    (2 / 5 - 10 / 3 * p.secBound ^ 3 * s.t) * s.t < π - s.joinSum i j := by
  obtain ⟨ξ, hξ, hc, he⟩ := s.join_gap_error_mean hm i j hij
  have hl := (abs_le.mp (he _ (s.join_beta_mem hξ))).1
  linarith only [hl, mul_lt_mul_of_pos_left hc s.t_pos]

theorem joinSum_lt_pi (hm : p.JoinMargin) (hn : 25 / 3 * p.secBound ^ 3 ≤ n)
    (i j : Fin n) (hij : i.succ = j.castSucc) : s.joinSum i j < π := by
  have hK := pow_pos p.secBound_pos 3
  have ht : 10 / 3 * p.secBound ^ 3 * s.t < 2 / 5 := by
    refine (mul_lt_mul_of_pos_left s.t_lt_one_div
      (mul_pos (by norm_num : (0 : ℝ) < 10 / 3) hK)).trans_le ?_
    rw [mul_one_div, div_le_iff₀ s.n_pos]
    linarith only [hn]
  exact sub_pos.mp ((mul_pos (sub_pos.mpr ht) s.t_pos).trans (s.join_gap_lower hm i j hij))

theorem pair_join_lt (hm : p.JoinMargin) (hn : 25 / 3 * p.secBound ^ 3 ≤ n)
    (i j : Fin n) (hij : i.succ = j.castSucc) :
    (s.q i).v - (s.q i).j < (s.q j).v + (s.q j).j := by
  have h := sub_pos.mpr (s.joinSum_lt_pi hm hn i j hij)
  rw [s.join_gap i j hij] at h
  change p.β (s.μ i) - (s.q i).j < p.β (s.μ j) + (s.q j).j
  linarith only [h]

theorem eventually_joinSum_lt_pi (hm : p.JoinMargin) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : PairSchedule p n) (i j : Fin n),
      i.succ = j.castSucc → a.joinSum i j < π := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (25 / 3 * p.secBound ^ 3))] with n hn a
  exact a.joinSum_lt_pi hm hn

theorem eventually_joinSum_lt_pi_ofMatch (M : MatchingRootBounds) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : PairSchedule (GroupProfile.ofMatch M) n) (i j : Fin n),
      i.succ = j.castSucc → a.joinSum i j < π :=
  eventually_joinSum_lt_pi (GroupProfile.ofMatch_joinMargin M)

theorem join_gap_error_midpoint (hm : p.JoinMargin) (hs : ContDiffOn ℝ 2 p.β domR) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m : ℕ} (a : PairSchedule p m) (i j : Fin m), i.succ = j.castSucc →
      |π - a.joinSum i j - 2 * a.t * (deriv p.β (a.μ i) + 1 / cos (p.β (a.μ i)))| ≤
        K * a.t ^ 2 := by
  have hu : UniqueDiffOn ℝ domR := uniqueDiffOn_Icc (by norm_num)
  have hd : ContDiffOn ℝ 1 (derivWithin p.β domR) domR := hs.derivWithin hu le_rfl
  obtain ⟨B, hB⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  have hH := p.secBound_pos
  refine ⟨10 / 3 * p.secBound ^ 3 + 4 * (B : ℝ), by positivity, ?_⟩
  intro m a i j hij
  obtain ⟨ξ, hξ, _, he⟩ := a.join_gap_error_mean hm i j hij
  have hv := a.join_beta_mem hξ
  have hi := a.midpoint_interior i
  have hx := a.join_interval i j (Ioo_subset_Icc_self hξ)
  have h := hB.dist_le_mul ξ (interior_subset hx) _ (interior_subset hi)
  rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx),
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi),
    Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)] at h
  have hstep : ξ - a.μ i ≤ 2 * a.t := by
    rw [sub_le_iff_le_add', ← a.midpoint_step i j hij]
    exact hξ.2.le
  have h' := h.trans (mul_le_mul_of_nonneg_left hstep B.coe_nonneg)
  have ht := mul_pos (by norm_num : (0 : ℝ) < 2) a.t_pos
  rw [add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (he _ (right_mem_Icc.mpr (hv.1.trans hv.2))) ?_)
  rw [← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left h' ht.le).trans_eq (by ring)

end PairSchedule
end DelaunayDirect.StripConstruction
