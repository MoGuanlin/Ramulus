import DelaunayDirect.EndRegions.StripMotion

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set Topology

variable {a x s t u v : ℝ} {U X S : ℝ → ℝ}

lemma stripProfile_differentiable {c : ℝ} (hU : IsRegularODE a c (domExt a) U)
    (hconv : ∀ y ∈ domExt a, 0 < deriv (deriv U) y) :
    DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)) ∧
    DifferentiableOn ℝ (deriv U) (Ioo (r0_of a) (135 / 100)) := by
  have hn (y : ℝ) (hy : y ∈ Ioo (r0_of a) (135 / 100)) : domExt a ∈ 𝓝 y :=
    Icc_mem_nhds hy.1 (hy.2.trans (by norm_num : (135 : ℝ) / 100 < 204 / 100))
  constructor
  · intro y hy
    exact ((hU.2 y (mem_of_mem_nhds (hn y hy))).2.hasDerivAt (hn y hy)).differentiableAt
      |>.differentiableWithinAt
  · intro y hy
    exact (differentiableAt_of_deriv_ne_zero
      (hconv y (mem_of_mem_nhds (hn y hy))).ne').differentiableWithinAt

lemma InStripCore.gap_eq (h : InStripCore a x s) (c : ℝ) (U : ℝ → ℝ) :
    stripGap a c U x s = U x - p₀ s * G_of c U (returnY x s) := by
  rw [stripGap, stripG, ite_eq_right h.hx.1.not_gt, stripG, ite_eq_right h.hy.1.not_gt, G_of]
  ring

lemma returnY_hasDerivAt_along (hX : HasDerivAt X u t) (hS : HasDerivAt S v t)
    (hs : S t ∈ Ioc 0 bCap) :
    HasDerivAt (fun r => returnY (X r) (S r)) (-u + (d₀' (S t) - 1) * v) t := by
  exact ((hX.const_sub π).fun_sub (hS.fun_sub ((d₀_hasDerivAt hs).comp t hS))).congr_deriv
    (by ring)

lemma InStripCore.eventually (h : InStripCore a (X t) (S t))
    (hX : HasDerivAt X u t) (hS : HasDerivAt S v t) :
    ∀ᶠ r in 𝓝 t, InStripCore a (X r) (S r) := by
  have hY := returnY_hasDerivAt_along hX hS (Ioo_subset_Ioc_self h.hs)
  filter_upwards [hX.continuousAt (Ioo_mem_nhds h.hx.1 h.hx.2),
    hS.continuousAt (Ioo_mem_nhds h.hs.1 h.hs.2),
    hY.continuousAt (Ioo_mem_nhds h.hy.1 h.hy.2)] with r hx hs hy using ⟨hx, hs, hy⟩

def coreG' (c : ℝ) (U : ℝ → ℝ) (y : ℝ) := c * sin y + deriv U y

def stripJx (c : ℝ) (U : ℝ → ℝ) (x s : ℝ) :=
  deriv U x + p₀ s * coreG' c U (returnY x s)

def stripJs (c : ℝ) (U : ℝ → ℝ) (x s : ℝ) :=
  -p₀' s * G_of c U (returnY x s) - p₀ s * (d₀' s - 1) * coreG' c U (returnY x s)

lemma coreG_hasDerivAt {y : ℝ} (c : ℝ) (hU : DifferentiableAt ℝ U y) :
    HasDerivAt (G_of c U) (coreG' c U y) y := by
  refine ((((hasDerivAt_cos y).const_mul c).const_sub 1).fun_add hU.hasDerivAt).congr_deriv ?_
  unfold coreG'
  ring

lemma stripGap_hasDerivAt_along (c : ℝ) (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
    (hX : HasDerivAt X u t) (hS : HasDerivAt S v t) (h : InStripCore a (X t) (S t)) :
    HasDerivAt (fun r => stripGap a c U (X r) (S r))
      (stripJx c U (X t) (S t) * u + stripJs c U (X t) (S t) * v) t := by
  have hs := Ioo_subset_Ioc_self h.hs
  have hp : HasDerivAt p₀ (p₀' (S t)) (S t) := p₀_hasDerivAt hs
  have hY := returnY_hasDerivAt_along hX hS hs
  have hx := (hU.differentiableAt (Ioo_mem_nhds h.hx.1 h.hx.2)).hasDerivAt
  have hg := coreG_hasDerivAt c (hU.differentiableAt (Ioo_mem_nhds h.hy.1 h.hy.2))
  have hd := (hx.comp t hX).fun_sub ((hp.comp t hS).fun_mul (hg.comp t hY))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply, stripJx, stripJs]
    ring
  · filter_upwards [h.eventually hX hS] with r hr using hr.gap_eq c U

lemma stripGap_hasDerivAt_x (c : ℝ) (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
    (h : InStripCore a x s) :
    HasDerivAt (fun r => stripGap a c U r s) (stripJx c U x s) x := by
  simpa only [mul_one, mul_zero, add_zero] using
    stripGap_hasDerivAt_along c hU (hasDerivAt_id' x) (hasDerivAt_const x s) h

lemma stripGap_hasDerivAt_s (c : ℝ) (hU : DifferentiableOn ℝ U (Ioo (r0_of a) (135 / 100)))
    (h : InStripCore a x s) :
    HasDerivAt (stripGap a c U x) (stripJs c U x s) s := by
  simpa only [mul_one, mul_zero, zero_add] using
    stripGap_hasDerivAt_along c hU (hasDerivAt_const s x) (hasDerivAt_id' s) h

variable {V : ℝ → ℝ → ℝ} {Z : ℝ → ℝ} {c : ℝ}

lemma stripGap_hasDerivWithinAt_level {I : Set ℝ} (h : InStripCore a x s)
    (hx : HasDerivWithinAt (fun b => V b x) (Z x) I c)
    (hy : HasDerivWithinAt (fun b => V b (returnY x s)) (Z (returnY x s)) I c) :
    HasDerivWithinAt (fun b => stripGap a b (V b) x s)
      (Z x - p₀ s * (Z (returnY x s) - cos (returnY x s))) I c := by
  have hc := (hasDerivAt_id' c).hasDerivWithinAt (s := I)
  have hg := ((hc.mul_const (cos (returnY x s))).const_sub 1).fun_add hy
  simp_rw [h.gap_eq]
  exact (hx.fun_sub (hg.const_mul (p₀ s))).congr_deriv (by ring)

lemma stripGap_hasDerivAt_level (h : InStripCore a x s)
    (hx : HasDerivAt (fun b => V b x) (Z x) c)
    (hy : HasDerivAt (fun b => V b (returnY x s)) (Z (returnY x s)) c) :
    HasDerivAt (fun b => stripGap a b (V b) x s)
      (Z x - p₀ s * (Z (returnY x s) - cos (returnY x s))) c :=
  hasDerivWithinAt_univ.mp
    (stripGap_hasDerivWithinAt_level h hx.hasDerivWithinAt hy.hasDerivWithinAt)

end DelaunayDirect.EndRegions
