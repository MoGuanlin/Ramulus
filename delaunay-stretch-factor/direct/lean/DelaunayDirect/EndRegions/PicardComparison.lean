module

public import DelaunayDirect.EndRegions.PicardTube

@[expose] public section

noncomputable section
namespace DelaunayDirect.EndRegions.IsPicardTube

open Metric ODE Set

variable {f g : ℝ → ℝ → ℝ} {a b m R B K B' K' x y r δ : ℝ} {U V : ℝ → ℝ}
    (hf : IsPicardTube f a b m R B K) (hg : IsPicardTube g a b m R B' K')

include hf hg

lemma picard_sub_picard (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hu : MapsTo U (Icc a b) (closedBall m R)) (hv : MapsTo V (Icc a b) (closedBall m R))
    (hr : r ∈ Icc a b) :
    picard f a x U r - picard g a y V r =
      x - y + ∫ s in a..r, f s (U s) - g s (V s) := by
  have hs := uIcc_subset_Icc (left_mem_Icc.mpr hf.ordered) hr
  have h₁ := (continuousOn_comp hf.continuous hU hu).mono hs
  have h₂ := (continuousOn_comp hg.continuous hV hv).mono hs
  rw [picard_apply, picard_apply, add_sub_add_comm,
    intervalIntegral.integral_sub h₁.intervalIntegrable h₂.intervalIntegrable]

lemma picard_dist_le_of_field (hV : ContinuousOn V (Icc a b))
    (hv : MapsTo V (Icc a b) (closedBall m R))
    (hδ : ∀ t ∈ Icc a b, ∀ v ∈ closedBall m R, dist (f t v) (g t v) ≤ δ)
    (hr : r ∈ Icc a b) :
    dist (picard f a x V r) (picard g a y V r) ≤ dist x y + δ * (r - a) := by
  rw [dist_eq_norm, hf.picard_sub_picard hg hV hV hv hv hr, dist_eq_norm]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [← abs_of_nonneg (sub_nonneg.mpr hr.1)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht' := uIcc_subset_Icc (left_mem_Icc.mpr hf.ordered) hr (uIoc_subset_uIcc ht)
  rw [← dist_eq_norm]
  exact hδ t ht' _ (hv ht')

theorem solution_dist_le_of_field (hU : IsIntegralCurveOn U f (Icc a b))
    (hV : IsIntegralCurveOn V g (Icc a b))
    (hx : dist (U a) m + B * (b - a) < R) (hy : dist (V a) m + B' * (b - a) < R)
    (hδ : ∀ t ∈ Icc a b, ∀ v ∈ closedBall m R, dist (f t v) (g t v) ≤ δ)
    (hr : r ∈ Icc a b) :
    dist (U r) (V r) ≤ (dist (U a) (V a) + δ * (b - a)) / (1 - K * (b - a)) := by
  have hv := (hg.solution_mem hV hy).mono_right ball_subset_closedBall
  refine hf.solution_dist_le hU hx hV.continuousOn hv (fun t ht => ?_) hr
  have h := hf.picard_dist_le_of_field hg (x := U a) (y := V a) hV.continuousOn hv hδ ht
  rw [← hg.eq_picard hV ht (hv.mono_left (Icc_subset_Icc le_rfl ht.2))] at h
  have hδ₀ := dist_nonneg.trans (hδ t ht _ (hv ht))
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hδ₀))

theorem solution_sub_eq (hU : IsIntegralCurveOn U f (Icc a b))
    (hV : IsIntegralCurveOn V g (Icc a b))
    (hx : dist (U a) m + B * (b - a) < R) (hy : dist (V a) m + B' * (b - a) < R)
    (hr : r ∈ Icc a b) :
    U r - V r = U a - V a + ∫ s in a..r, f s (U s) - g s (V s) := by
  have hu := (hf.solution_mem hU hx).mono_right ball_subset_closedBall
  have hv := (hg.solution_mem hV hy).mono_right ball_subset_closedBall
  have hs : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr.2
  rw [hf.eq_picard hU hr (hu.mono_left hs), hg.eq_picard hV hr (hv.mono_left hs)]
  exact hf.picard_sub_picard hg hU.continuousOn hV.continuousOn hu hv hr

end DelaunayDirect.EndRegions.IsPicardTube
