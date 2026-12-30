module
public import DelaunayDirect.MinimalFailure.SecondDerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace DelaunayDirect.MinimalFailure.DirectionVariation
open Filter Set
open scoped Topology

public theorem right_deriv_neg {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (hp : 0 < deriv (deriv f) 0) (hm : IsMaxFilter f (𝓝[>] 0) 0) : d < 0 := by
  apply lt_of_not_ge
  intro hn
  rw [← hd.deriv] at hn
  have lim := hasDerivAt_iff_tendsto_slope.mp
    (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv f t := by
    filter_upwards [nhdsGT_le_nhdsNE _ (lim.eventually_const_lt hp),
      self_mem_nhdsWithin] with t ht (ht₀ : 0 < t)
    exact hn.trans_lt ((slope_pos_iff_of_le ht₀.le).mp ht)
  obtain ⟨b, hb, h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (pos.and hm)
  have hc : ContinuousOn f (Ico 0 b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht₀
    · exact hd.continuousAt.continuousWithinAt
    · have hd' := differentiableAt_of_deriv_ne_zero (h ⟨ht₀, ht.2⟩).1.ne'
      exact hd'.continuousAt.continuousWithinAt
  have mono := strictMonoOn_of_deriv_pos (convex_Ico 0 b) hc
    (by rw [interior_Ico]; exact fun t ht => (h ht).1)
  obtain ⟨t, ht, ht'⟩ := exists_between hb
  exact (h ⟨ht, ht'⟩).2.not_gt (mono ⟨le_rfl, hb⟩ ⟨ht.le, ht'⟩ ht)

public theorem right_branch {f g : ℝ → ℝ} {d : ℝ} (he : EqOn f g (Ici 0))
    (hd : HasDerivAt g d 0) (hp : 0 < deriv (deriv g) 0) (hm : IsMaxFilter f (𝓝[>] 0) 0) :
    HasDerivWithinAt f d (Ici 0) 0 ∧ d < 0 := by
  have h₀ : f 0 = g 0 := he le_rfl
  have hfg : f =ᶠ[𝓝[>] 0] g := eventually_mem_nhdsWithin.mono fun _ ht => he (le_of_lt ht)
  exact ⟨hd.hasDerivWithinAt.congr (fun _ ht => he ht) h₀,
    right_deriv_neg hd hp (hm.congr hfg h₀)⟩

public theorem second_mul_zero (x : ℝ → ℝ) (σ : ℝ) :
    deriv (deriv fun t => x (σ * t)) 0 = σ ^ 2 * deriv (deriv x) 0 := by
  have he : (deriv fun t => x (σ * t)) = fun t => σ * deriv x (σ * t) :=
    funext (deriv_comp_mul_left σ x)
  rw [he, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, mul_zero, ← mul_assoc, sq]

public theorem affine_ray_derivatives {x : ℝ → ℝ} {d V σ : ℝ} (hV : 0 < V) (hσ : σ ≠ 0)
    (hd : HasDerivAt x d 0) (hne : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ x t)
    (hxx : deriv (deriv x) 0 < 0) (A B : ℝ) :
    let g := fun t => A + t * B - V * x (σ * t)
    HasDerivAt g (B - V * (d * σ)) 0 ∧ 0 < deriv (deriv g) 0 := by
  have hx := hd.comp_of_eq 0 (hasDerivAt_const_mul σ) (mul_zero σ).symm
  refine ⟨((hasDerivAt_mul_const B).const_add A).fun_sub (hx.const_mul V),
    affine_second_pos hV ?_ ?_ A B⟩
  · have lim : Tendsto (fun t => σ * t) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (hasDerivAt_const_mul (x := 0) σ).continuousAt.tendsto
    filter_upwards [lim.eventually hne] with t ht
    exact ht.comp t (hasDerivAt_const_mul σ).differentiableAt
  · rw [second_mul_zero]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ) hxx

end DelaunayDirect.MinimalFailure.DirectionVariation
