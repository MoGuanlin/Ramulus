import DelaunayChains.Switches.SwitchProfile
import DelaunayChains.Interfaces
import Mathlib.Analysis.Real.Pi.Bounds

namespace DelaunayChains.Switches

open ODEModel Interfaces Real Set

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S)

def Bo (x z : ℝ) : ℝ :=
  if z ≤ 0 then S.R_dual B.b_zero (-z) else -z - (1 - x ^ 3) * S.D_dual B.b_zero z

def f (c z : ℝ) : ℝ := if c ≤ 0 then Bo B (-c) z else -Bo B c (-z)

theorem Bo_of_nonneg (x : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    Bo B x z = -z - (1 - x ^ 3) * S.D_dual B.b_zero z := by
  rcases hz.eq_or_lt with rfl | h
  · simp [Bo, ShootingBounds.D_dual, dual_zero B]
  · exact ite_eq_right h.not_ge

theorem Bo_zero_neg (z : ℝ) : Bo B 0 (-z) = -Bo B 0 z := by
  rcases le_total 0 z with h | h
  · rw [Bo_of_nonneg B 0 h, Bo, ite_eq_left (neg_nonpos.mpr h), neg_neg]
    unfold ShootingBounds.D_dual
    ring
  · rw [Bo_of_nonneg B 0 (neg_nonneg.mpr h), Bo, ite_eq_left h]
    unfold ShootingBounds.D_dual
    ring

theorem f_of_nonneg {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : f B c z = -Bo B c (-z) := by
  rcases hc.eq_or_lt with rfl | h
  · simp [f, Bo_zero_neg B]
  · exact ite_eq_right h.not_ge

theorem f_neg_neg (c z : ℝ) : f B (-c) (-z) = -f B c z := by
  rcases le_total 0 c with h | h
  · rw [f_of_nonneg B h, f, ite_eq_left (neg_nonpos.mpr h), neg_neg, neg_neg]
  · rw [f_of_nonneg B (neg_nonneg.mpr h), neg_neg, f, ite_eq_left h]

def sgn (σ : Bool) : ℝ := if σ then 1 else -1

def normal (σ : Bool) (ψ θ : ℝ) : ℝ := ψ - sgn σ * sin θ

def height (σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  sgn σ * (sin γ - cos θ * sin (normal σ ψ θ)) / (sin θ * cos (normal σ ψ θ))

def potential (σ : Bool) (γ ψ θ : ℝ) : ℝ :=
  let p := sgn σ * normal σ ψ θ
  let z := height σ γ ψ θ
  L_pi2 - θ - S.C * cos θ * cos p + S.C * sin θ * z * sin p - sin θ * f B (cos θ) z

theorem sgn_not (σ : Bool) : sgn (!σ) = -sgn σ := by cases σ <;> simp [sgn]

theorem normal_reflect (σ : Bool) (ψ θ : ℝ) : normal (!σ) (-ψ) θ = -normal σ ψ θ := by
  unfold normal
  rw [sgn_not]
  ring

theorem domain_reflect (σ : Bool) (γ ψ θ : ℝ) :
    SignedDomain (!σ) (-γ) (-ψ) θ ↔ SignedDomain σ γ ψ θ := by
  change (|-γ - normal (!σ) (-ψ) θ| < θ ∧ θ < π - |-γ + normal (!σ) (-ψ) θ|) ↔
    (|γ - normal σ ψ θ| < θ ∧ θ < π - |γ + normal σ ψ θ|)
  rw [normal_reflect, show -γ - -normal σ ψ θ = -(γ - normal σ ψ θ) by ring,
    show -γ + -normal σ ψ θ = -(γ + normal σ ψ θ) by ring, abs_neg, abs_neg]

theorem height_reflect (σ : Bool) (γ ψ θ : ℝ) :
    height (!σ) (-γ) (-ψ) θ = height σ γ ψ θ := by
  unfold height
  rw [sgn_not, normal_reflect, sin_neg, sin_neg, cos_neg]
  ring

theorem potential_reflect (σ : Bool) (γ ψ θ : ℝ) :
    potential B (!σ) (-γ) (-ψ) θ = potential B σ γ ψ θ := by
  simp only [potential, normal_reflect, height_reflect, sgn_not, neg_mul_neg]

theorem switch_of_positive_sign {θ J : ℝ}
    (h : ∀ γ ψ, SignedDomain true γ ψ θ → SignedDomain false γ ψ J →
      potential B true γ ψ θ ≤ potential B false γ ψ J)
    (σ : Bool) {γ ψ : ℝ} (hi : SignedDomain σ γ ψ θ) (ho : SignedDomain (!σ) γ ψ J) :
    potential B σ γ ψ θ ≤ potential B (!σ) γ ψ J := by
  cases σ with
  | true => exact h γ ψ hi ho
  | false =>
    rw [← potential_reflect B false γ ψ θ, ← potential_reflect B (!false) γ ψ J]
    exact h (-γ) (-ψ) ((domain_reflect false γ ψ θ).mpr hi)
      ((domain_reflect (!false) γ ψ J).mpr ho)

def advance (a b d : ℝ) : ℝ := √(a ^ 2 + b ^ 2 - 2 * a * b * cos d)

def switchGap (q w z v : ℝ) : ℝ :=
  let r := sin w / sin q
  f B (-cos q) z - r * f B (-cos w) v +
    S.C * advance (1 + z) (r * (1 - v)) (q - w) - 1 - r

theorem angle_maps_strictMono :
    StrictMono (fun x : ℝ => x + sin x) ∧ StrictMono (fun x : ℝ => x - sin x) := by
  have h {x y : ℝ} (hxy : x < y) : |sin y - sin x| < y - x := by
    have ht : 0 < (y - x) / 2 := by linarith
    have hs := abs_sin_lt_abs ht.ne'
    rw [abs_of_pos ht] at hs
    rw [sin_sub_sin, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans_lt (by linarith)
  constructor <;> intro x y hxy <;> dsimp <;> linarith [abs_lt.mp (h hxy)]

theorem switch_partner_eq (S : ShootingBounds) {q w : ℝ} (hq : q < π)
    (hw : IsSwitchAngle q w) : S.wfun q = w :=
  angle_maps_strictMono.1.injective
    ((S.hwfun_spec q (hw.1.trans hw.2.1) hq).2.2.trans hw.2.2.symm)

theorem switch_at_end (S : ShootingBounds) :
    IsSwitchAngle (L_pi2 + S.H) (L_pi2 - S.H) := by
  unfold IsSwitchAngle L_pi2
  refine ⟨by linarith [S.hH_hi, pi_gt_three], by linarith [S.hH_lo], ?_⟩
  rw [sin_pi_div_two_sub, add_comm (π / 2) S.H, sin_add_pi_div_two, S.hH_root.2.2]
  ring

theorem switch_partner_le_iff (S : ShootingBounds) {q w : ℝ} (hw : IsSwitchAngle q w) :
    w ≤ L_pi2 - S.H ↔ q ≤ L_pi2 + S.H := by
  rw [← angle_maps_strictMono.1.le_iff_le, ← angle_maps_strictMono.2.le_iff_le
    (a := q) (b := L_pi2 + S.H)]
  rw [hw.2.2, (switch_at_end S).2.2]

theorem switch_of_forward {θ J : ℝ} (h : IsSwitchForward θ J) :
    IsSwitchAngle (π - θ) (π - J) := by
  refine ⟨sub_pos.mpr h.2.1, sub_lt_sub_left h.1 _, ?_⟩
  rw [sin_pi_sub, sin_pi_sub]
  linarith [h.2.2]

theorem switch_reverse {q w : ℝ} (hq : q < π) (hw : IsSwitchAngle q w) :
    IsSwitchAngle (π - w) (π - q) := by
  refine ⟨sub_pos.mpr hq, sub_lt_sub_left hw.2.1 _, ?_⟩
  rw [sin_pi_sub, sin_pi_sub]
  linarith [hw.2.2]

theorem ratio_pos {q w : ℝ} (hq : q < π) (hw : IsSwitchAngle q w) :
    0 < sin w / sin q :=
  div_pos (sin_pos_of_pos_of_lt_pi hw.1 (hw.2.1.trans hq))
    (sin_pos_of_pos_of_lt_pi (hw.1.trans hw.2.1) hq)

private theorem advance_reverse (a b d : ℝ) {r : ℝ} (hr : 0 < r) :
    advance b (r⁻¹ * a) d = advance a (r * b) d / r := by
  unfold advance
  rw [show b ^ 2 + (r⁻¹ * a) ^ 2 - 2 * b * (r⁻¹ * a) * cos d =
      (a ^ 2 + (r * b) ^ 2 - 2 * a * (r * b) * cos d) / r ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]

theorem switchGap_reverse {q w : ℝ} (hq : q < π) (hw : IsSwitchAngle q w) (z v : ℝ) :
    switchGap B (π - w) (π - q) (-v) (-z) = switchGap B q w z v / (sin w / sin q) := by
  have hr := ratio_pos hq hw
  dsimp only [switchGap]
  rw [sin_pi_sub, sin_pi_sub, cos_pi_sub, cos_pi_sub, f_neg_neg, f_neg_neg,
    ← inv_div, ← sub_eq_add_neg, sub_neg_eq_add, show π - w - (π - q) = q - w by ring,
    advance_reverse _ _ _ hr]
  generalize sin w / sin q = r at hr ⊢
  field_simp
  ring

theorem switchGap_of_reduced
    (hred : ∀ q ∈ Ioc 0 (L_pi2 + S.H), ∀ z ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      0 ≤ switchGap B q (S.wfun q) z v)
    {q w z v : ℝ} (hq : q < π) (hw : IsSwitchAngle q w)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    0 ≤ switchGap B q w z v := by
  rcases le_or_gt q (L_pi2 + S.H) with h | h
  · rw [← switch_partner_eq S hq hw]
    exact hred q ⟨hw.1.trans hw.2.1, h⟩ z hz v hv
  have hw' := lt_of_not_ge (mt (switch_partner_le_iff S hw).mp h.not_ge)
  have hrev := switch_reverse hq hw
  have hle : π - w ≤ L_pi2 + S.H := by unfold L_pi2 at *; linarith
  have hn {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : -x ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have hr := hred (π - w) ⟨hrev.1.trans hrev.2.1, hle⟩ (-v) (hn hv) (-z) (hn hz)
  rw [switch_partner_eq S (by linarith [hw.1]) hrev, switchGap_reverse B hq hw] at hr
  simpa only [zero_mul] using (le_div_iff₀ (ratio_pos hq hw)).mp hr

theorem projection (a b d k : ℝ) :
    -a * sin k - b * sin (-k - d) ≤ advance a b d := by
  rw [show -k - d = -(k + d) by ring, sin_neg]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (-a * sin k - b * -sin (k + d)) ^ 2 + (a * cos k - b * cos (k + d)) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by
      have hc : cos (k + d) * cos k + sin (k + d) * sin k = cos d := by
        rw [← cos_sub, add_sub_cancel_left]
      linear_combination a ^ 2 * sin_sq_add_cos_sq k + b ^ 2 * sin_sq_add_cos_sq (k + d)
        - 2 * a * b * hc

theorem Bo_le_W (y : ℝ) {v s : ℝ} (hv : v ≤ 0) (hs : s ∈ Icc B.b_zero (31 / 100)) :
    1 + Bo B y v + S.C * (1 - v) * sin s ≤ W_of S.C S.T k_corr s := by
  rw [Bo, ite_eq_left hv]
  unfold W_of B_coef
  linarith only [dual_le B (-v) hs]

theorem W_ext_eq_W {s : ℝ} (hs : s ∈ Icc (-S.H) (31 / 100)) :
    S.W_ext s = W_of S.C S.T k_corr s := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, ShootingBounds.W_ext, ite_eq_left le_rfl, S.hroot.2.2.2.1]
  · rw [ShootingBounds.W_ext, ite_eq_right h.not_ge, ite_eq_left hs.2]

theorem W_ext_eq_max {s : ℝ} (hs : s ∈ J_shoot) :
    S.W_ext s = max 0 (W_of S.C S.T k_corr s) := by
  have hH : -S.H ∈ J_shoot := by constructor <;> linarith [S.hH_lo, S.hH_hi]
  have hz := S.hroot.2.2.2.1
  rcases le_total s (-S.H) with h | h
  · rw [ShootingBounds.W_ext, ite_eq_left h, max_eq_left
      (((W_strictMono S).monotoneOn hs hH h).trans_eq hz)]
  · rw [W_ext_eq_W ⟨h, hs.2⟩, max_eq_right
      (hz.symm.trans_le ((W_strictMono S).monotoneOn hH hs h))]

private theorem lower_on_profile {y v s : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hv : v ≤ 1)
    (hs : s ∈ Icc B.b_zero (31 / 100)) :
    1 + Bo B y v + S.C * (1 - v) * sin s ≤ S.W_ext s := by
  rw [W_ext_eq_max (dual_domain B hs)]
  rcases le_total v 0 with h | h
  · exact (Bo_le_W B y h hs).trans (le_max_right _ _)
  rw [Bo_of_nonneg B y h]
  have he : 0 ≤ 1 - y ^ 3 := sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2)
  calc
    _ ≤ (1 - v) * (1 + S.C * sin s) := by
      linarith only [mul_nonneg he (D_nonneg B ⟨h, hv⟩)]
    _ ≤ _ := by
      rcases le_total (1 + S.C * sin s) 0 with ht | ht
      · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) ht).trans (le_max_left _ _)
      apply le_max_of_le_right
      unfold W_of B_coef
      linarith only [V_nonneg B hs, mul_nonneg h ht]

private theorem sin_le_at_b {s : ℝ} (hs : -160 / 100 ≤ s) (hb : s ≤ B.b_zero) :
    sin s ≤ sin B.b_zero := by
  have hu : B.b_zero ≤ π / 2 := by linarith [B.hb_mem.2, pi_gt_three]
  rcases le_total (-(π / 2)) s with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two h hu hb
  rw [show sin s = sin (-s - π) by rw [sin_sub_pi, sin_neg, neg_neg]]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu
    (by linarith [pi_gt_three, B.hb_mem.1])

theorem extended_lower {y v s : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1)
    (hs : s ∈ Icc (-160 / 100 : ℝ) (88 / 100)) :
    1 + Bo B y v + S.C * (1 - v) * sin s ≤ S.W_ext s := by
  have hC := level_pos S
  rcases le_total s B.b_zero with hb | hb
  · have hbH : B.b_zero ≤ -S.H := by linarith [B.hb_mem.2, S.hH_hi]
    have h := lower_on_profile B hy hv.2 (left_mem_Icc.mpr (b_mem B).2)
    rw [ShootingBounds.W_ext, ite_eq_left hbH] at h
    rw [ShootingBounds.W_ext, ite_eq_left (hb.trans hbH)]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (sin_le_at_b B hs.1 hb)
      (mul_nonneg hC.le (sub_nonneg.mpr hv.2))) _) h
  rcases le_or_gt s (31 / 100) with h | h
  · exact lower_on_profile B hy hv.2 ⟨hb, h⟩
  have hH : -S.H ≤ 31 / 100 := by linarith [S.hH_lo]
  have htop := lower_on_profile B hy hv.2 (right_mem_Icc.mpr (b_mem B).2)
  rw [W_ext_eq_W ⟨hH, le_rfl⟩] at htop
  rw [ShootingBounds.W_ext, ite_eq_right (hH.trans_lt h).not_ge, ite_eq_right h.not_ge]
  have hsin := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three])
    (by linarith [hs.2, pi_gt_three]) h.le
  linarith only [htop, mul_nonneg (mul_nonneg hC.le (neg_le_iff_add_nonneg'.mp hv.1))
    (sub_nonneg.mpr hsin)]

theorem switchGap_lower {q z v k : ℝ} (hq : q ∈ Ioc 0 (L_pi2 + S.H))
    (hv : v ∈ Icc (-1 : ℝ) 1)
    (hs : -k - d_turn S.wfun q ∈ Icc (-160 / 100 : ℝ) (88 / 100)) :
    f B (-cos q) z - 1 - S.C * (1 + z) * sin k -
      rho_ratio S.wfun q * S.W_ext (-k - d_turn S.wfun q) ≤ switchGap B q (S.wfun q) z v := by
  have hπ : q < π := by unfold L_pi2 at hq; linarith [hq.2, S.hH_hi, pi_gt_three]
  have hw := S.hwfun_spec q hq.1 hπ
  have hwa := (switch_partner_le_iff S hw).mpr hq.2
  have hy : cos (S.wfun q) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨cos_nonneg_of_mem_Icc ⟨by linarith [hw.1, pi_pos], ?_⟩, cos_le_one _⟩
    unfold L_pi2 at hwa
    linarith [S.hH_lo]
  have hf : f B (-cos (S.wfun q)) v = Bo B (cos (S.wfun q)) v := by
    rw [f, ite_eq_left (neg_nonpos.mpr hy.1), neg_neg]
  unfold d_turn at hs
  have hW := mul_le_mul_of_nonneg_left (extended_lower B hy hv hs) (ratio_pos hπ hw).le
  have hp := mul_le_mul_of_nonneg_left
    (projection (1 + z) (sin (S.wfun q) / sin q * (1 - v)) (q - S.wfun q) k) (level_pos S).le
  dsimp only [switchGap, rho_ratio, d_turn]
  rw [hf]
  linarith only [hW, hp]

end

end DelaunayChains.Switches
