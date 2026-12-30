import DelaunayChains.Switches.SwitchTurn

namespace DelaunayChains.Switches

open ODEModel Real Set

noncomputable section

variable (S : ShootingBounds) {q k u z v : ℝ}

theorem central_angle (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) : q ∈ Ioo 0 π :=
  ⟨pi_div_two_pos.trans_le hq.1, hq.2.trans_lt (switch_end_lt_pi S)⟩

theorem central_cos_nonpos (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) : cos q ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le hq.1
    ((central_angle S hq).2.le.trans (le_add_of_nonneg_right pi_div_two_pos.le))

theorem partner_slope_ge_half (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) :
    1 / 2 ≤ (1 - cos q) / (1 + cos (S.wfun q)) := by
  rw [le_div_iff₀ (partner_denom_pos S (central_angle S hq))]
  linarith only [central_cos_nonpos S hq, cos_le_one (S.wfun q)]

def centralK₀ (q : ℝ) : ℝ := (q - (L_pi2 - S.H)) / 2 - d_turn S.wfun q

def centralS₀ (q : ℝ) : ℝ := (L_pi2 - S.H - q) / 2

theorem central_reflect₀ (q : ℝ) : -d_turn S.wfun q - centralK₀ S q = centralS₀ S q := by
  unfold centralK₀ centralS₀
  ring

theorem centralK₀_deriv (hq : q ∈ Ioo 0 π) :
    HasDerivAt (centralK₀ S) (1 / 2 - deriv (d_turn S.wfun) q) q :=
  (((hasDerivAt_id' q).sub_const (L_pi2 - S.H)).div_const 2).fun_sub
    (d_turn_deriv S hq).differentiableAt.hasDerivAt

theorem centralK₀_monotone : MonotoneOn (centralK₀ S) (Icc L_pi2 (L_pi2 + S.H)) := by
  have hd (x) (hx : x ∈ Icc L_pi2 (L_pi2 + S.H)) := centralK₀_deriv S (central_angle S hx)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  rw [(d_turn_deriv S (central_angle S hx')).deriv]
  linarith only [partner_slope_ge_half S hx']

theorem centralK₀_at_end : centralK₀ S (L_pi2 + S.H) = -S.H := by
  rw [centralK₀, d_turn_at_end]
  ring

theorem centralS₀_at_end : centralS₀ S (L_pi2 + S.H) = -S.H := by
  unfold centralS₀
  ring

theorem centralK₀_le (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) : centralK₀ S q ≤ -S.H :=
  (centralK₀_monotone S hq (right_mem_Icc.mpr (hq.1.trans hq.2)) hq.2).trans_eq
    (centralK₀_at_end S)

theorem centralS₀_mem (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) :
    centralS₀ S q ∈ Ico (-S.H) (31 / 100) := by
  unfold centralS₀
  constructor <;> linarith only [hq.1, hq.2, S.hH_root.1]

variable {S} (B : BoxBounds S)

def centralTest (q u k : ℝ) : ℝ :=
  1 + Bo B (-cos q) u + S.C * (1 - u) * sin k +
    rho_ratio S.wfun q * S.W_ext (-d_turn S.wfun q - k)

theorem neg_centralTest_le_switchGap (hq : q ∈ Icc L_pi2 (L_pi2 + S.H))
    (hv : v ∈ Icc (-1 : ℝ) 1) (hs : -d_turn S.wfun q - k ∈ Icc (-S.H) (31 / 100)) :
    -centralTest B q (-z) k ≤ switchGap B q (S.wfun q) z v := by
  have hq' : q ∈ Ioc 0 (L_pi2 + S.H) := ⟨(central_angle S hq).1, hq.2⟩
  have hs' : -k - d_turn S.wfun q ∈ Icc (-160 / 100 : ℝ) (88 / 100) := by
    constructor <;> linarith only [hs.1, hs.2, S.hH_hi]
  refine le_trans ?_ (switchGap_lower B hq' hv hs')
  rw [centralTest, f_of_nonneg B (neg_nonneg.mpr (central_cos_nonpos S hq)),
    show -k - d_turn S.wfun q = -d_turn S.wfun q - k by ring]
  exact le_of_eq (by ring)

def centralK (q : ℝ) : ℝ := max B.b_zero (centralK₀ S q)

def centralGap (q : ℝ) : ℝ :=
  -W_of S.C S.T k_corr (centralK B q) -
    rho_ratio S.wfun q * W_of S.C S.T k_corr (-d_turn S.wfun q - centralK B q)

theorem central_reflect (q : ℝ) :
    -d_turn S.wfun q - centralK B q = min (centralS₀ S q) (-d_turn S.wfun q - B.b_zero) := by
  rw [centralK, ← min_sub_sub_left, central_reflect₀, min_comm]

theorem centralK_mem (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) :
    centralK B q ∈ Icc B.b_zero (-S.H) :=
  ⟨le_max_left _ _, max_le (by linarith only [B.hb_mem.2, S.hH_hi]) (centralK₀_le S hq)⟩

theorem central_arg_mem (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) :
    -d_turn S.wfun q - centralK B q ∈ Icc (-S.H) (31 / 100) := by
  have hq' : q ∈ Icc 0 (L_pi2 + S.H) := ⟨(central_angle S hq).1.le, hq.2⟩
  have hd := d_turn_monotone S hq' (right_mem_Icc.mpr (hq'.1.trans hq'.2)) hq.2
  rw [d_turn_at_end] at hd
  rw [central_reflect]
  have hs := centralS₀_mem S hq
  exact ⟨le_min hs.1 (by linarith only [hd, B.hb_mem.2, S.hH_hi]), min_le_of_left_le hs.2.le⟩

theorem centralGap_le_neg_test (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) (hu : u ≤ 0) :
    centralGap B q ≤ -centralTest B q u (centralK B q) := by
  have hk := centralK_mem B hq
  have hw := Bo_le_W B (-cos q) hu ⟨hk.1, by linarith only [hk.2, S.hH_root.1]⟩
  rw [centralGap, centralTest, W_ext_eq_W (central_arg_mem B hq)]
  linarith only [hw]

section Wedge

variable (S)

def wedgeK₁ (q u : ℝ) : ℝ := -41 / 40 + 3 * (q - L_pi2) / 4 + 63 * u / 100

def wedgeK (q u : ℝ) : ℝ := min (S.H - d_turn S.wfun q) (wedgeK₁ q u)

theorem wedge_reflect (q u : ℝ) :
    -d_turn S.wfun q - wedgeK S q u = max (-S.H) (-d_turn S.wfun q - wedgeK₁ q u) := by
  rw [wedgeK, ← max_sub_sub_left, show -d_turn S.wfun q - (S.H - d_turn S.wfun q) =
    -S.H by ring]

theorem wedge_arg_mem (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) (hu : 0 ≤ u) :
    -d_turn S.wfun q - wedgeK S q u ∈ Icc (-S.H) (31 / 100) := by
  have hL : L_pi2 ∈ Icc 0 (L_pi2 + S.H) := ⟨pi_div_two_pos.le, hq.1.trans hq.2⟩
  have hd := S.hd_halfpi_lo.trans_le (d_turn_monotone S hL ⟨hL.1.trans hq.1, hq.2⟩ hq.1)
  have hk : -41 / 40 ≤ wedgeK₁ q u := by
    unfold wedgeK₁
    linarith only [hq.1, hu]
  rw [wedge_reflect]
  exact ⟨le_max_left _ _, max_le (by linarith only [S.hH_root.1]) (by linarith only [hd, hk])⟩

end Wedge

theorem centralTest_neg_of_nonneg (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) (hu : u ∈ Icc (0 : ℝ) 1) :
    centralTest B q u (wedgeK S q u) < 0 := by
  have h := B.cert_central2 q hq u hu
  rw [centralTest, Bo_of_nonneg B _ hu.1, W_ext_eq_W (wedge_arg_mem S hq hu.1), wedge_reflect]
  dsimp only [wedgeK, wedgeK₁] at h ⊢
  linarith only [h]

theorem switchGap_of_central (hq : q ∈ Icc L_pi2 (L_pi2 + S.H)) (h : 0 ≤ centralGap B q)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    0 ≤ switchGap B q (S.wfun q) z v := by
  rcases le_total (-z) 0 with hu | hu
  · exact (h.trans (centralGap_le_neg_test B hq hu)).trans
      (neg_centralTest_le_switchGap B hq hv (central_arg_mem B hq))
  · have ht := centralTest_neg_of_nonneg B hq ⟨hu, by linarith only [hz.1]⟩
    exact (neg_pos.mpr ht).le.trans (neg_centralTest_le_switchGap B hq hv (wedge_arg_mem S hq hu))

end

end DelaunayChains.Switches
