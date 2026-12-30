import DelaunayDirect.MediumAngles.FrozenDerivative

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u t r : ℝ}

def trialHeight (φ u t : ℝ) : ℝ := cos t * cos φ + sin t * u

def trialPoint (φ u t : ℝ) : PhysState := ⟨φ, t, sin t, trialHeight φ u t⟩

theorem trialHeight_bounds (hu : |u| ≤ sin φ) (hs : 0 ≤ sin t) :
    cos (φ + t) ≤ trialHeight φ u t ∧ trialHeight φ u t ≤ cos (φ - t) := by
  obtain ⟨hl, hh⟩ := abs_le.mp hu
  rw [trialHeight, cos_add, cos_sub]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hs, mul_le_mul_of_nonneg_left hh hs]

theorem abs_trialHeight_le (hu : |u| ≤ sin φ) (hs : 0 ≤ sin t) : |trialHeight φ u t| ≤ 1 := by
  obtain ⟨hl, hh⟩ := trialHeight_bounds hu hs
  exact abs_le.mpr ⟨(neg_one_le_cos _).trans hl, hh.trans (cos_le_one _)⟩

theorem trialPoint_closed (hφ : φ ∈ Icc 0 π) (hu : |u| ≤ sin φ) (ht : t ∈ Icc 0 π) :
    (trialPoint φ u t).IsClosedPriced := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  exact (closedPriced_iff _).mpr ⟨⟨hφ, ht, trialHeight_bounds hu hs⟩, abs_of_nonneg hs⟩

theorem trialU_trialPoint (φ u : ℝ) (hs : sin t ≠ 0) :
    trialU (trialPoint φ u t) = u := by
  simp only [trialU, trialPoint, trialHeight, mul_comm (cos t), add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ hs

theorem trialHeight_hasDerivAt (φ u t : ℝ) :
    HasDerivAt (trialHeight φ u) (-sin t * cos φ + cos t * u) t :=
  ((hasDerivAt_cos t).mul_const (cos φ)).fun_add ((hasDerivAt_sin t).mul_const u)

theorem trialHeight_identity (φ u t : ℝ) :
    sin t * deriv (trialHeight φ u) t - cos t * trialHeight φ u t = -cos φ := by
  rw [(trialHeight_hasDerivAt φ u t).deriv, trialHeight]
  linarith only [congrArg (fun v => v * cos φ) (sin_sq_add_cos_sq t)]

theorem right_deriv_nonneg_at_min {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hm : IsMinOn f (Icc a b) a) (hd : HasDerivWithinAt f m (Ici a) a) : 0 ≤ m := by
  have hr := hd.mono Ioi_subset_Ici_self
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).mp hr)
  filter_upwards [Ioo_mem_nhdsGT hab] with y hy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hm (Ioo_subset_Icc_self hy))) (sub_nonneg.mpr hy.1.le)

theorem left_deriv_nonpos_at_min {f : ℝ → ℝ} {l u x m : ℝ}
    (hx : x ∈ Ioc l u) (hm : IsMinOn f (Icc l u) x)
    (hd : HasDerivWithinAt f m (Icc l x) x) : m ≤ 0 := by
  have hl : HasDerivWithinAt f m (Iio x) x :=
    hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hx.1)
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hl)
  filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hm ⟨hy.1.le, hy.2.le.trans hx.2⟩)) (sub_nonpos.mpr hy.2.le)

def trialX (M : MatchingRootBounds) (t : ℝ) : Set ℝ :=
  Icc (T M + sin (min t (b M))) (F M + M.a0)

def WTrial (φ u t : ℝ) : ℝ := priceI M.C_circ (WState P) (trialPoint φ u t)

def tiltI (C φ u θ t v : ℝ) : ℝ :=
  (t - P_pi2 + (v - C * trialHeight φ u t * sin θ) + C * cos t * sin φ) / sin t

def trialCandidate (φ u t x : ℝ) : ℝ :=
  tiltI M.C_circ φ u (φ + sin t - x) t (kt P t x)

theorem trialCandidate_tilt (φ u r t : ℝ) :
    trialCandidate P φ u t (r + sin t) =
      tiltI M.C_circ φ u (φ - r) t (kt P t (r + sin t)) := by
  rw [trialCandidate, add_sub_add_right_eq_sub]

theorem trialCandidate_eq_WTrial_iff (φ u x : ℝ) (hs : sin t ≠ 0) :
    trialCandidate P φ u t x = WTrial P φ u t ↔
      kt P t x - M.C_circ * trialHeight φ u t * sin (φ + sin t - x) =
        W P t (φ + sin t) (trialHeight φ u t) := by
  simp only [trialCandidate, tiltI, WTrial, priceI, WState, trialPoint, PhysState.alpha,
    div_left_inj₀ hs, add_left_inj, add_right_inj]

theorem trial_sin_pos (ht : t ∈ Icc (T M) (π - b M)) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le (by linarith [(T_bounds M).1]) ht.1)
    (ht.2.trans_lt (sub_lt_self _ (b_pos M)))

namespace CrossingSigns

variable (H : CrossingSigns M)
include H

theorem WTrial_isLeast (φ u : ℝ) (ht : T M ≤ t) (hs : 0 < sin t) :
    IsLeast (trialCandidate P φ u t '' trialX M t) (WTrial P φ u t) := by
  have hw := H.W_isLeast_x P ht (φ + sin t) (trialHeight φ u t)
  obtain ⟨x, hx, he⟩ := hw.1
  refine ⟨⟨x, hx, (trialCandidate_eq_WTrial_iff P φ u x hs.ne').mpr he⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add_right (hw.2 (mem_image_of_mem _ hy)) _) _) hs.le

theorem WTrial_support (φ u : ℝ) (ht : T M ≤ t) (hs : 0 < sin t) {X : ℝ → ℝ}
    (he : trialCandidate P φ u t (X t) = WTrial P φ u t)
    (ha : ∀ᶠ w in 𝓝[>] t, X w ∈ trialX M w) :
    ∀ᶠ w in 𝓝[>] t, slope (WTrial P φ u) t w ≤
      slope (fun v => trialCandidate P φ u v (X v)) t w := by
  filter_upwards [ha, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuous_sin.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs))]
      with w hw htw hsw
  have hm := (H.WTrial_isLeast P φ u (ht.trans (le_of_lt htw)) hsw).2 (mem_image_of_mem _ hw)
  rw [slope_def_field, slope_def_field, he]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hm _) (sub_nonneg.mpr (le_of_lt htw))

theorem WTrial_limsup_le (φ u : ℝ) (ht : T M ≤ t) (hs : 0 < sin t) {X : ℝ → ℝ} {m : ℝ}
    (he : trialCandidate P φ u t (X t) = WTrial P φ u t)
    (ha : ∀ᶠ w in 𝓝[>] t, X w ∈ trialX M w)
    (hd : HasDerivWithinAt (fun w => trialCandidate P φ u w (X w)) m (Ioi t) t) :
    limsup (fun w => (slope (WTrial P φ u) t w : EReal)) (𝓝[>] t) ≤ m := by
  have hlim := EReal.tendsto_coe.mpr
    ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (lt_irrefl t)).mp hd)
  refine (limsup_le_limsup ?_).trans hlim.limsup_eq.le
  exact (H.WTrial_support P φ u ht hs he ha).mono fun _ hw => EReal.coe_le_coe_iff.mpr hw

end CrossingSigns

def rawLoss (C φ r : ℝ) : ℝ := C * (1 - cos (φ - r)) * sin φ

theorem rawLoss_nonneg {C φ : ℝ} (hC : 0 ≤ C) (hφ : φ ∈ Icc 0 π) (r : ℝ) :
    0 ≤ rawLoss C φ r :=
  mul_nonneg (mul_nonneg hC (sub_nonneg.mpr (cos_le_one _)))
    (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)

private theorem sin_tilt (φ r : ℝ) :
    sin r = sin φ * cos (φ - r) - cos φ * sin (φ - r) := by
  rw [← sin_sub, sub_sub_cancel]

theorem tiltI_raw (φ u r : ℝ) (hs : sin t ≠ 0) :
    tiltI M.C_circ φ u (φ - r) t (k P r t) =
      1 - M.C_circ * cos r + 2 * B P r + rawLoss M.C_circ φ r * cot t -
        M.C_circ * u * sin (φ - r) := by
  rw [tiltI, trialHeight, k, sin_add, sin_tilt φ r, rawLoss, cot_eq_cos_div_sin]
  field_simp
  ring

theorem tiltI_hasDerivWithinAt (C φ u r : ℝ) {g : ℝ → ℝ} {m : ℝ} {J : Set ℝ}
    (hg : HasDerivWithinAt g m J t) (hs : sin t ≠ 0) :
    HasDerivWithinAt (fun w => tiltI C φ u (φ - r) w (g w))
      (-(rawLoss C φ r + (C * sin r - sin t + (t - P_pi2 + g t) * cos t -
        sin t * m)) / sin t ^ 2) J t := by
  have hh := (trialHeight_hasDerivAt φ u t).differentiableAt.hasDerivAt.hasDerivWithinAt (s := J)
  have hk := hg.fun_sub ((hh.const_mul C).mul_const (sin (φ - r)))
  have hn := (((hasDerivWithinAt_id t J).sub_const P_pi2).fun_add hk).fun_add
    (((hasDerivAt_cos t).hasDerivWithinAt.const_mul C).mul_const (sin φ))
  refine (hn.fun_div (hasDerivAt_sin t).hasDerivWithinAt hs).congr_deriv ?_
  apply congrArg (· / sin t ^ 2)
  rw [id_eq, rawLoss, sin_tilt φ r]
  linarith only [congrArg (fun z => C * z * sin (φ - r)) (trialHeight_identity φ u t),
    congrArg (fun z => C * z * sin φ) (sin_sq_add_cos_sq t)]

theorem raw_cancel (r t : ℝ) :
    M.C_circ * sin r - sin t + (t - P_pi2 + k P r t) * cos t - sin t * kT P r t = 0 := by
  rw [k, kT, show sin r = sin (r + t) * cos t - cos (r + t) * sin t by
    rw [← sin_sub, add_sub_cancel_right]]
  ring

theorem tiltI_raw_hasDerivAt (φ u r : ℝ) (hs : sin t ≠ 0) :
    HasDerivAt (fun w => tiltI M.C_circ φ u (φ - r) w (k P r w))
      (-rawLoss M.C_circ φ r / sin t ^ 2) t := by
  have hd := tiltI_hasDerivWithinAt M.C_circ φ u r
    (k_hasDerivAt_t P r t).hasDerivWithinAt (J := univ) hs
  rwa [hasDerivWithinAt_univ, raw_cancel, add_zero] at hd

def frozenS (x t : ℝ) : ℝ :=
  frozenSExpr M.C_circ x t (kFrozen P x) (frozenSlope P x)

theorem CrossingSigns.tiltI_frozen_hasDerivWithinAt (H : CrossingSigns M) (φ u : ℝ)
    {J : Set ℝ} (ht : t ∈ J) (hs : sin t ≠ 0)
    (hx : MapsTo (fun w => r + sin w) J (Icc (frozenX M (T M)) (frozenX M (F M)))) :
    HasDerivWithinAt (fun w => tiltI M.C_circ φ u (φ - r) w (kFrozen P (r + sin w)))
      (-(rawLoss M.C_circ φ r + frozenS P (r + sin t) t) / sin t ^ 2) J t := by
  have hd : HasDerivWithinAt (fun w => r + sin w) (cos t) J t :=
    ((hasDerivAt_sin t).const_add r).hasDerivWithinAt
  have hk := (H.kFrozen_hasDerivWithinAt_x P (hx ht)).comp t (h := fun w => r + sin w) hd hx
  refine (tiltI_hasDerivWithinAt M.C_circ φ u r hk hs).congr_deriv ?_
  simp only [Function.comp_apply, frozenS, frozenSExpr, add_sub_cancel_right]
  ring

end

end DelaunayDirect.MediumAngles
