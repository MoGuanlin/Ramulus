import DelaunayDirect.EndRegions.StationaryCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set Topology

variable {x s a c : ℝ} {U V : ℝ → ℝ}

lemma d_ratio_differentiableAt_returnWidth (hs : s ∈ Ioc 0 bCap) :
    DifferentiableAt ℝ d_ratio (returnWidth s) := by
  have ha := return_angle_mem hs
  have hsin : sin (d₀ s + returnWidth s / 2) < 1 := by
    rw [← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans ha.1.le) le_rfl ha.2
  have hpos := sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans (by linarith [pi_pos]))
  have harc : DifferentiableAt ℝ arcsin (returnWidth s / (2 * cos (returnWidth s / 2))) := by
    rw [return_arcsin_arg hs, differentiableAt_arcsin]
    exact ⟨by linarith, hsin.ne⟩
  have hi := (hasDerivAt_id' (returnWidth s)).differentiableAt
  have hc := (mul_pos (by norm_num : (0 : ℝ) < 2) (return_cos_pos hs)).ne'
  have hR : DifferentiableAt ℝ R_b (returnWidth s) :=
    (harc.comp (f := fun b => b / (2 * cos (b / 2))) _
      (hi.div ((hi.div_const 2).cos.const_mul 2) hc)).sub (hi.div_const 2)
  have hT : DifferentiableAt ℝ T_b (returnWidth s) := hi.add hR
  exact hR.sin.div hT.sin (by rw [T_b_returnWidth hs]; exact (sin_pos_on_cap hs).ne')

lemma M_of_differentiableAt_returnY (c : ℝ) (hs : s ∈ Ioc 0 bCap)
    (hx : DifferentiableAt ℝ V x) (hy : DifferentiableAt ℝ V (returnY x s)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => M_of c V p.1 p.2) (x, returnY x s) := by
  have hd : DifferentiableAt ℝ d_ratio (π - x - returnY x s) := by
    rw [returnWidth_eq]
    exact d_ratio_differentiableAt_returnWidth hs
  have h₁ : DifferentiableAt ℝ Prod.fst (x, returnY x s) := differentiableAt_fst
  have h₂ : DifferentiableAt ℝ Prod.snd (x, returnY x s) := differentiableAt_snd
  have hg : DifferentiableAt ℝ (G_of c V) (returnY x s) :=
    (((hasDerivAt_cos _).differentiableAt.const_mul c).const_sub 1).add hy
  have hb := hd.comp (f := fun p : ℝ × ℝ => π - p.1 - p.2)
    (x, returnY x s) ((h₁.const_sub π).sub h₂)
  exact (hx.comp (x, returnY x s) h₁).sub
    (hb.mul (hg.comp (f := Prod.snd) (x, returnY x s) h₂))

private lemma stationary_columns {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (x, returnY x s)) (hs : s ∈ Ioc 0 bCap)
    (h₁ : HasDerivAt (fun u => f (u, returnY u s)) 0 x)
    (h₂ : HasDerivAt (fun t => f (x, returnY x t)) 0 s) :
    HasDerivAt (fun u => f (u, returnY x s)) 0 x ∧
    HasDerivAt (fun v => f (x, v)) 0 (returnY x s) := by
  let L := fderiv ℝ f (x, returnY x s)
  have hL : HasFDerivAt f L (x, returnY x s) := hf.hasFDerivAt
  have hcol₁ : L (1, -1) = 0 :=
    (hL.comp_hasDerivAt_of_eq x
      ((hasDerivAt_id' x).prodMk (returnY_hasDerivAt_x x s)) rfl).unique h₁
  have hcol₂ : L (0, d₀' s - 1) = 0 :=
    (hL.comp_hasDerivAt_of_eq s
      ((hasDerivAt_const s x).prodMk (returnY_hasDerivAt_s x hs)) rfl).unique h₂
  have hv : L (0, 1) = 0 := by
    have h : (d₀' s - 1) • L (0, 1) = 0 := by
      rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, hcol₂]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (d₀'_lt_one hs).ne)
  have hu : L (1, 0) = 0 := by
    rw [show ((1, 0) : ℝ × ℝ) = (1, -1) + (0, 1) by simp [Prod.mk_add_mk],
      map_add, hcol₁, hv, add_zero]
  constructor
  · rw [← hu]
    exact hL.comp_hasDerivAt_of_eq x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (returnY x s))) rfl
  · rw [← hv]
    exact hL.comp_hasDerivAt_of_eq _ ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' _)) rfl

lemma stripGap_stationary_transfer
    (hUV : EqOn U V (Icc (r0_of a) (135 / 100)))
    (hx : x ∈ Ioo (r0_of a) (135 / 100)) (hs : s ∈ Ioo 0 bCap)
    (hy : returnY x s ∈ Ioo (r0_of a) (135 / 100))
    (hVx : DifferentiableAt ℝ V x) (hVy : DifferentiableAt ℝ V (returnY x s))
    (hJ : stripGap a c U x s = 0)
    (hJx : HasDerivAt (fun u => stripGap a c U u s) 0 x)
    (hJs : HasDerivAt (stripGap a c U x) 0 s) :
    M_of c V x (returnY x s) = 0 ∧
    HasDerivAt (fun u => M_of c V u (returnY x s)) 0 x ∧
    HasDerivAt (M_of c V x) 0 (returnY x s) := by
  have hs' := Ioo_subset_Ioc_self hs
  have hx' := Ioo_subset_Icc_self hx
  have hn := Icc_mem_nhds hy.1 hy.2
  rw [stripGap_eq_M_of hUV hx' hs' (Ioo_subset_Icc_self hy)] at hJ
  refine ⟨hJ, stationary_columns (M_of_differentiableAt_returnY c hs' hVx hVy) hs' ?_ ?_⟩
  · apply hJx.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2, (returnY_hasDerivAt_x x s).continuousAt hn]
      with u hu hyu using (stripGap_eq_M_of hUV hu hs' hyu).symm
  · apply hJs.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2, (returnY_hasDerivAt_s x hs').continuousAt hn]
      with t ht hyt using (stripGap_eq_M_of hUV hx' (Ioo_subset_Ioc_self ht) hyt).symm

end DelaunayDirect.EndRegions
