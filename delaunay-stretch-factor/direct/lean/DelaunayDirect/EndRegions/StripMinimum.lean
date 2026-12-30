import DelaunayDirect.EndRegions.StripQuadratic
import DelaunayDirect.EndRegions.StationaryContact

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Function Real Set

variable {a c η x s Bg ρ : ℝ} {U : ℝ → ℝ}

lemma stripCenterDist_bounds (x s : ℝ) :
    |x - 1.28688870224| ≤ stripCenterDist x s ∧ |s - 0.71225316590| ≤ stripCenterDist x s := by
  unfold stripCenterDist stripCenter
  constructor
  · apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma stripCenterDist_search (hd : stripCenterDist x s < 1 / 10 ^ 6) :
    x ∈ Ioo 1.28688 1.28690 ∧ s ∈ Ioo 0.71224 0.71227 := by
  obtain ⟨hx, hs⟩ := stripCenterDist_bounds x s
  obtain ⟨hx', hs', _⟩ := contact_coordinates (hx.trans hd.le) (hs.trans hd.le)
  norm_num at hx' hs' ⊢
  exact ⟨hx', hs'⟩

variable (ha : IsCosineRoot a)
  (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))

include ha hU

lemma stripGap_continuousOn (c : ℝ) :
    ContinuousOn (uncurry (stripGap a c U)) stripBox := by
  apply ContinuousOn.congr (f := fun p : ℝ × ℝ => U p.1 - p₀ p.2 * G_of c U (returnY p.1 p.2))
  · rintro ⟨x, s⟩ hp
    have h := stripBox_core ha hp
    have hs := Ioo_subset_Ioc_self h.hs
    have hx := (hU.differentiableAt (Ioo_mem_nhds h.hx.1 h.hx.2)).continuousAt
    have hg := (coreG_hasDerivAt c (hU.differentiableAt (Ioo_mem_nhds h.hy.1 h.hy.2))).continuousAt
    have hd : ContinuousAt (fun p : ℝ × ℝ => d₀ p.2) (x, s) :=
      (d₀_hasDerivAt hs).continuousAt.comp_of_eq continuousAt_snd rfl
    have hy : ContinuousAt (fun p : ℝ × ℝ => returnY p.1 p.2) (x, s) :=
      (continuousAt_const.sub continuousAt_fst).sub (continuousAt_snd.sub hd)
    have hr : ContinuousAt (fun p : ℝ × ℝ => p₀ p.2) (x, s) :=
      (p₀_hasDerivAt hs).continuousAt.comp_of_eq continuousAt_snd rfl
    exact ((hx.comp_of_eq continuousAt_fst rfl).sub
      (hr.mul (hg.comp_of_eq hy rfl))).continuousWithinAt
  · exact fun _ hp => (stripBox_core ha hp).gap_eq c U

theorem stripGap_exists_min (c : ℝ) :
    ∃ p ∈ stripBox, IsMinOn (uncurry (stripGap a c U)) stripBox p :=
  (isCompact_closedBall _ _).exists_isMinOn ⟨_, stripCenter_mem⟩ (stripGap_continuousOn ha hU c)

lemma stripGap_min_stationary (hp : (x, s) ∈ interior stripBox)
    (hmin : IsMinOn (uncurry (stripGap a c U)) stripBox (x, s)) :
    HasDerivAt (fun z => stripGap a c U z s) 0 x ∧ HasDerivAt (stripGap a c U x) 0 s := by
  have h := stripBox_core ha (interior_subset hp)
  have hloc := hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hp)
  have hx : IsLocalMin (fun z => stripGap a c U z s) x :=
    hloc.comp_continuous (g := fun z => (z, s)) (b := x)
      (continuousAt_id.prodMk continuousAt_const)
  have hs : IsLocalMin (stripGap a c U x) s :=
    hloc.comp_continuous (g := fun z => (x, z)) (b := s)
      (continuousAt_const.prodMk continuousAt_id)
  have dx := stripGap_hasDerivAt_x c hU h
  have ds := stripGap_hasDerivAt_s c hU h
  exact ⟨dx.congr_deriv (hx.hasDerivAt_eq_zero dx), ds.congr_deriv (hs.hasDerivAt_eq_zero ds)⟩

variable (hU' : DifferentiableOn ℝ (deriv U) (Ioo (r0_of a) (135 / 100)))
  (hm : ∀ x s, (x, s) ∈ stripBox → stripMinorTest η c U x s)
  (hη : 0 < η) (hg : stripCenterGradSq c U ≤ Bg)

include hU' hm hη hg

theorem stripGap_min_dist_lt (hρ : 0 < ρ) (hsmall : Bg < (η * ρ / 2) ^ 2)
    (hp : (x, s) ∈ stripBox) (hmin : IsMinOn (uncurry (stripGap a c U)) stripBox (x, s)) :
    stripCenterDist x s < ρ := by
  have hcenter : stripGap a c U x s ≤ stripGap a c U stripCenter.1 stripCenter.2 :=
    isMinOn_iff.mp hmin _ stripCenter_mem
  have h := (stripGap_center_lower ha hU hU' hm hg hp).trans hcenter
  by_contra! hd
  have hg' := (sqrt_lt' (by positivity : 0 < η * ρ / 2)).mpr hsmall
  have hl : √Bg < η * stripCenterDist x s / 2 :=
    hg'.trans_le (by gcongr)
  linarith only [h, mul_lt_mul_of_pos_right hl (hρ.trans_le hd)]

variable (hsmall : Bg < (η * (1 / 10 ^ 6) / 2) ^ 2)

include hsmall

theorem stripGap_localized_min (hp : (x, s) ∈ stripBox)
    (hmin : IsMinOn (uncurry (stripGap a c U)) stripBox (x, s)) :
    stripCenterDist x s < 1 / 10 ^ 6 ∧
    HasDerivAt (fun z => stripGap a c U z s) 0 x ∧ HasDerivAt (stripGap a c U x) 0 s := by
  have hd := stripGap_min_dist_lt ha hU hU' hm hη hg (by norm_num) hsmall hp hmin
  obtain ⟨hx, hs⟩ := stripCenterDist_search hd
  have hint := search_rectangle_mem_interior (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hs)
  exact ⟨hd, stripGap_min_stationary ha hU hint hmin⟩

theorem stripGap_exists_unique_min :
    ∃! p : ℝ × ℝ, p ∈ stripBox ∧ IsMinOn (uncurry (stripGap a c U)) stripBox p := by
  obtain ⟨⟨x, s⟩, hp, hmin⟩ := stripGap_exists_min ha hU c
  obtain ⟨_, hx, hs⟩ := stripGap_localized_min ha hU hU' hm hη hg hsmall hp hmin
  exact ⟨(x, s), ⟨hp, hmin⟩, fun q hq =>
    (stripGap_unique_min_of_stationary ha hU hU' hm hη hp hx hs).2 q hq.1 hq.2⟩

theorem stripGap_min_zero (hp : (x, s) ∈ stripBox)
    (hmin : IsMinOn (uncurry (stripGap a c U)) stripBox (x, s))
    (hz : stripGap a c U x s = 0) :
    |x - 1.28688870224| ≤ 1 / 10 ^ 6 ∧ |s - 0.71225316590| ≤ 1 / 10 ^ 6 ∧
    IsStripZero a c x s U ∧
    ∀ y t, (y, t) ∈ stripBox → η / 2 * ((y - x) ^ 2 + (t - s) ^ 2) ≤ stripGap a c U y t := by
  obtain ⟨hd, hx, hs⟩ := stripGap_localized_min ha hU hU' hm hη hg hsmall hp hmin
  obtain ⟨h₁, h₂⟩ := stripCenterDist_bounds x s
  refine ⟨h₁.trans hd.le, h₂.trans hd.le, ⟨hz, hx, hs⟩, fun y t hq => ?_⟩
  simpa only [hz, zero_add] using stripGap_stationary_lower ha hU hU' hm hp hx hs hq

end DelaunayDirect.EndRegions
