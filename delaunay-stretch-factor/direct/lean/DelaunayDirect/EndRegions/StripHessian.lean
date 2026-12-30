import DelaunayDirect.EndRegions.StripJet

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set Topology

def coreG'' (c : ℝ) (U : ℝ → ℝ) (y : ℝ) := c * cos y + deriv (deriv U) y

def stripJxx (c : ℝ) (U : ℝ → ℝ) (x s : ℝ) :=
  deriv (deriv U) x - p₀ s * coreG'' c U (returnY x s)

def stripJxs (c : ℝ) (U : ℝ → ℝ) (x s : ℝ) :=
  p₀' s * coreG' c U (returnY x s) + p₀ s * (d₀' s - 1) * coreG'' c U (returnY x s)

def stripJss (c : ℝ) (U : ℝ → ℝ) (x s : ℝ) :=
  let y := returnY x s
  let l := d₀' s - 1
  (-p₀'' s) * G_of c U y - 2 * p₀' s * l * coreG' c U y -
    p₀ s * (l ^ 2 * coreG'' c U y + d₀'' s * coreG' c U y)

variable {a x s t u v : ℝ} {U X S : ℝ → ℝ}

lemma coreG'_hasDerivAt {y : ℝ} (c : ℝ) (hU' : DifferentiableAt ℝ (deriv U) y) :
    HasDerivAt (coreG' c U) (coreG'' c U y) y :=
  ((hasDerivAt_sin y).const_mul c).fun_add hU'.hasDerivAt

lemma stripJx_hasDerivAt_along (c : ℝ)
    (hU' : DifferentiableOn ℝ (deriv U) (Ioo (r0_of a) (135 / 100)))
    (hX : HasDerivAt X u t) (hS : HasDerivAt S v t) (h : InStripCore a (X t) (S t)) :
    HasDerivAt (fun r => stripJx c U (X r) (S r))
      (stripJxx c U (X t) (S t) * u + stripJxs c U (X t) (S t) * v) t := by
  have hs := Ioo_subset_Ioc_self h.hs
  have hp : HasDerivAt p₀ (p₀' (S t)) (S t) := p₀_hasDerivAt hs
  have hY := returnY_hasDerivAt_along hX hS hs
  have hx := (hU'.differentiableAt (Ioo_mem_nhds h.hx.1 h.hx.2)).hasDerivAt
  have hg := coreG'_hasDerivAt c (hU'.differentiableAt (Ioo_mem_nhds h.hy.1 h.hy.2))
  refine ((hx.comp t hX).fun_add ((hp.comp t hS).fun_mul (hg.comp t hY))).congr_deriv ?_
  simp only [Function.comp_apply, stripJxx, stripJxs]
  ring

lemma stripJs_hasDerivAt_along (c : ℝ)
    (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
    (hU' : DifferentiableOn ℝ (deriv U) (Ioo (r0_of a) (135 / 100)))
    (hX : HasDerivAt X u t) (hS : HasDerivAt S v t) (h : InStripCore a (X t) (S t)) :
    HasDerivAt (fun r => stripJs c U (X r) (S r))
      (stripJxs c U (X t) (S t) * u + stripJss c U (X t) (S t) * v) t := by
  have hs := Ioo_subset_Ioc_self h.hs
  have hp : HasDerivAt p₀ (p₀' (S t)) (S t) := p₀_hasDerivAt hs
  have hY := returnY_hasDerivAt_along hX hS hs
  have hn := Ioo_mem_nhds h.hy.1 h.hy.2
  have hg := coreG_hasDerivAt c (hU.differentiableAt hn)
  have hg' := coreG'_hasDerivAt c (hU'.differentiableAt hn)
  have hl := ((d₀'_hasDerivAt hs).comp t hS).sub_const 1
  have h₁ := ((p₀'_hasDerivAt hs).comp t hS).neg.fun_mul (hg.comp t hY)
  have h₂ := ((hp.comp t hS).fun_mul hl).fun_mul (hg'.comp t hY)
  refine (h₁.fun_sub h₂).congr_deriv ?_
  simp only [Function.comp_apply, Pi.neg_apply, stripJxs, stripJss]
  ring

theorem stripGap_hessian (c : ℝ)
    (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
    (hU' : DifferentiableOn ℝ (deriv U) (Ioo (r0_of a) (135 / 100)))
    (h : InStripCore a x s) :
    HasDerivAt (deriv (fun r => stripGap a c U r s)) (stripJxx c U x s) x ∧
    HasDerivAt (fun r => deriv (fun z => stripGap a c U z r) x) (stripJxs c U x s) s ∧
    HasDerivAt (fun r => deriv (stripGap a c U r) s) (stripJxs c U x s) x ∧
    HasDerivAt (deriv (stripGap a c U x)) (stripJss c U x s) s := by
  have dx := hasDerivAt_id' x
  have ds := hasDerivAt_id' s
  have cx := hasDerivAt_const s x
  have cs := hasDerivAt_const x s
  have hxx := stripJx_hasDerivAt_along c hU' dx cs h
  have hxs := stripJx_hasDerivAt_along c hU' cx ds h
  have hsx := stripJs_hasDerivAt_along c hU hU' dx cs h
  have hss := stripJs_hasDerivAt_along c hU hU' cx ds h
  simp only [mul_one, mul_zero, zero_add, add_zero] at hxx hxs hsx hss
  refine ⟨hxx.congr_of_eventuallyEq ?_, hxs.congr_of_eventuallyEq ?_,
    hsx.congr_of_eventuallyEq ?_, hss.congr_of_eventuallyEq ?_⟩
  · filter_upwards [h.eventually dx cs] with r hr using (stripGap_hasDerivAt_x c hU hr).deriv
  · filter_upwards [h.eventually cx ds] with r hr using (stripGap_hasDerivAt_x c hU hr).deriv
  · filter_upwards [h.eventually dx cs] with r hr using (stripGap_hasDerivAt_s c hU hr).deriv
  · filter_upwards [h.eventually cx ds] with r hr using (stripGap_hasDerivAt_s c hU hr).deriv

def stripLine (a c : ℝ) (U : ℝ → ℝ) (x s u v t : ℝ) :=
  stripGap a c U (x + t * u) (s + t * v)

private lemma coordLine_hasDerivAt (x u t : ℝ) : HasDerivAt (fun r => x + r * u) u t := by
  simpa only [one_mul] using ((hasDerivAt_id' t).mul_const u).const_add x

lemma stripLine_hasDerivAt (c : ℝ) (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
    (h : InStripCore a (x + t * u) (s + t * v)) :
    HasDerivAt (stripLine a c U x s u v)
      (stripJx c U (x + t * u) (s + t * v) * u + stripJs c U (x + t * u) (s + t * v) * v) t :=
  stripGap_hasDerivAt_along c hU (coordLine_hasDerivAt x u t) (coordLine_hasDerivAt s v t) h

lemma stripLine_deriv_hasDerivAt (c : ℝ)
    (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
    (hU' : DifferentiableOn ℝ (deriv U) (Ioo (r0_of a) (135 / 100)))
    (h : InStripCore a (x + t * u) (s + t * v)) :
    let X := x + t * u
    let S := s + t * v
    HasDerivAt (deriv (stripLine a c U x s u v))
      (stripJxx c U X S * u ^ 2 + 2 * stripJxs c U X S * u * v + stripJss c U X S * v ^ 2) t := by
  have dx := coordLine_hasDerivAt x u t
  have ds := coordLine_hasDerivAt s v t
  have hx := stripJx_hasDerivAt_along c hU' dx ds h
  have hs := stripJs_hasDerivAt_along c hU hU' dx ds h
  refine (((hx.mul_const u).fun_add (hs.mul_const v)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [h.eventually dx ds] with r hr using (stripLine_hasDerivAt c hU hr).deriv

def stripMinorTest (η c : ℝ) (U : ℝ → ℝ) (x s : ℝ) : Prop :=
  let A := stripJxx c U x s
  let B := stripJxs c U x s
  let D := stripJss c U x s
  η < A ∧ B * B < (A - η) * (D - η)

private lemma shifted_form_pos {A B D η : ℝ} (hA : η < A)
    (hdet : B * B < (A - η) * (D - η)) (hne : u ≠ 0 ∨ v ≠ 0) :
    η * (u ^ 2 + v ^ 2) < A * u ^ 2 + 2 * B * u * v + D * v ^ 2 := by
  have hp := sub_pos.mpr hA
  have hq : 0 < ((A - η) * u + B * v) ^ 2 + ((A - η) * (D - η) - B * B) * v ^ 2 := by
    rcases eq_or_ne v 0 with rfl | hv
    · have hu := hne.resolve_right (by simp)
      simpa using sq_pos_of_ne_zero (mul_ne_zero hp.ne' hu)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hv))
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hq]

theorem stripLine_second_gt {η c : ℝ}
    (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
    (hU' : DifferentiableOn ℝ (deriv U) (Ioo (r0_of a) (135 / 100)))
    (h : InStripCore a (x + t * u) (s + t * v))
    (hm : stripMinorTest η c U (x + t * u) (s + t * v)) (hne : u ≠ 0 ∨ v ≠ 0) :
    η * (u ^ 2 + v ^ 2) < deriv (deriv (stripLine a c U x s u v)) t := by
  rw [(stripLine_deriv_hasDerivAt c hU hU' h).deriv]
  exact shifted_form_pos hm.1 hm.2 hne

theorem stripLine_second_ge {η c : ℝ}
    (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
    (hU' : DifferentiableOn ℝ (deriv U) (Ioo (r0_of a) (135 / 100)))
    (h : InStripCore a (x + t * u) (s + t * v))
    (hm : stripMinorTest η c U (x + t * u) (s + t * v)) :
    η * (u ^ 2 + v ^ 2) ≤ deriv (deriv (stripLine a c U x s u v)) t := by
  by_cases hne : u ≠ 0 ∨ v ≠ 0
  · exact (stripLine_second_gt hU hU' h hm hne).le
  push Not at hne
  rw [(stripLine_deriv_hasDerivAt c hU hU' h).deriv]
  simp [hne.1, hne.2]

end DelaunayDirect.EndRegions
