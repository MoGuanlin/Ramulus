import DelaunayDirect.EndRegions.StationaryCoordinates

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

def stripCenter : ℝ × ℝ := (1.28688870224, 0.71225316590)

def stripBox : Set (ℝ × ℝ) := Metric.closedBall stripCenter 0.008

variable {a x s : ℝ}

lemma mem_stripBox_iff : (x, s) ∈ stripBox ↔
    |x - 1.28688870224| ≤ 0.008 ∧ |s - 0.71225316590| ≤ 0.008 := by
  simp only [stripBox, Metric.mem_closedBall, stripCenter, Prod.dist_eq, Real.dist_eq, max_le_iff]

lemma search_rectangle_mem_interior (hx : x ∈ Icc 1.28688 1.28690)
    (hs : s ∈ Icc 0.71224 0.71227) : (x, s) ∈ interior stripBox := by
  apply Metric.ball_subset_interior_closedBall
  simp only [Metric.mem_ball, stripCenter, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
  exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

structure InStripCore (a x s : ℝ) : Prop where
  hx : x ∈ Ioo (r0_of a) (135 / 100)
  hs : s ∈ Ioo 0 bCap
  hy : returnY x s ∈ Ioo (r0_of a) (135 / 100)

lemma stripBox_bounds (h : (x, s) ∈ stripBox) :
    s ∈ Ioo 0 bCap ∧ x + sin s ∈ Ioo (π - 204 / 100) (204 / 100) ∧
    x ∈ Ioo 1 (135 / 100) ∧ returnY x s ∈ Ioo 1 (135 / 100) := by
  obtain ⟨hx, hs⟩ := mem_stripBox_iff.mp h
  rw [abs_le] at hx hs
  have hc : s ∈ Ioo 0 bCap := by unfold bCap; constructor <;> linarith
  have hsin : 0.64 < sin s := by
    refine lt_of_lt_of_le ?_ (sin_le_sin_of_le_of_le_pi_div_two
      (x := 0.7) (by linarith [pi_pos]) (hc.2.trans bCap_lt_half_pi).le (by linarith))
    linarith [sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.7)]
  have hd := d₀_bounds (Ioo_subset_Ioc_self hc)
  refine ⟨hc, ⟨by linarith [pi_lt_d4], by linarith [sin_lt hc.1]⟩,
    ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · unfold returnY returnWidth
    linarith [hd.1, pi_gt_d4]
  · rw [returnY_eq]
    linarith [pi_lt_d4, sin_pos_on_cap ⟨hd.1, (hd.2.trans hc.2).le⟩]

lemma stripBox_core (ha : IsCosineRoot a) (h : (x, s) ∈ stripBox) : InStripCore a x s := by
  have ht : r0_of a < 1 := by unfold r0_of P_pi2; linarith [ha.1, pi_lt_d4]
  obtain ⟨hs, _, hx, hy⟩ := stripBox_bounds h
  exact ⟨⟨ht.trans hx.1, hx.2⟩, hs, ⟨ht.trans hy.1, hy.2⟩⟩

def d₀'' (s : ℝ) := (sin s + sin (d₀ s) * d₀' s ^ 2) / (1 + cos (d₀ s))

def p₀' (s : ℝ) := (d₀' s * cos (d₀ s) - p₀ s * cos s) / sin s

def p₀'' (s : ℝ) :=
  (d₀'' s * cos (d₀ s) - d₀' s ^ 2 * sin (d₀ s) + p₀ s * sin s - 2 * p₀' s * cos s) / sin s

lemma d₀'_hasDerivAt (hs : s ∈ Ioc 0 bCap) : HasDerivAt d₀' (d₀'' s) s := by
  have hd := d₀_bounds hs
  have hc := cos_pos_on_cap ⟨hd.1.le, hd.2.le.trans hs.2⟩
  have hn : 1 + cos (d₀ s) ≠ 0 := by positivity
  refine (((hasDerivAt_cos s).const_sub 1).fun_div
    ((d₀_hasDerivAt hs).cos.const_add 1) hn).congr_deriv ?_
  unfold d₀'' d₀'
  field_simp
  ring

lemma p₀'_hasDerivAt (hs : s ∈ Ioc 0 bCap) : HasDerivAt p₀' (p₀'' s) s := by
  have hn := (sin_pos_on_cap hs).ne'
  have hp : HasDerivAt p₀ (p₀' s) s := p₀_hasDerivAt hs
  have h := ((d₀'_hasDerivAt hs).fun_mul (d₀_hasDerivAt hs).cos).fun_sub
    (hp.fun_mul (hasDerivAt_cos s))
  refine (h.fun_div (hasDerivAt_sin s) hn).congr_deriv ?_
  unfold p₀'' p₀'
  field_simp
  ring

lemma stripMotion_second (hs : s ∈ Ioo 0 bCap) :
    HasDerivAt (deriv d₀) (d₀'' s) s ∧ HasDerivAt (deriv p₀) (p₀'' s) s := by
  have hn := Ioc_mem_nhds hs.1 hs.2
  have hc := Ioo_subset_Ioc_self hs
  refine ⟨(d₀'_hasDerivAt hc).congr_of_eventuallyEq ?_,
    (p₀'_hasDerivAt hc).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hn] with r hr using (d₀_hasDerivAt hr).deriv
  · filter_upwards [hn] with r hr using (p₀_hasDerivAt hr).deriv

end DelaunayDirect.EndRegions
