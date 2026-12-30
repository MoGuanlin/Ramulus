module

public import DelaunayDirect.EdgeReading.Boundary
public import DelaunayDirect.EdgeReading.PolarDeriv
import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

namespace DelaunayDirect.EdgeReading

open Real Set Filter
open scoped Topology

theorem PolarBound.rate_le {U u v r r' θ' : ℝ} (h : PolarBound U u v)
    (hU : 0 ≤ U) (hθ : 0 ≤ r * θ') :
    u * r' + v * r * θ' ≤ U * √(r' ^ 2 + (r * θ') ^ 2) := by
  rw [mul_assoc v]
  refine (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right 0 v) hθ) _).trans ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hU (sqrt_nonneg _))
  rw [mul_pow, sq_sqrt (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [add_comm (r' ^ 2), sq_add_sq_mul_sq_add_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable {P : ℝ → ℝ → ℝ} {U : ℝ}

variable {r θ b : ℝ → ℝ} {x r' θ' w : ℝ} (hU : 0 ≤ U)

theorem NormalizedFace.hasDerivWithinAt_b_comp (T : NormalizedFace)
    (hb : HasDerivWithinAt T.b w (Ici (θ x)) (θ x))
    (hdθ : HasDerivWithinAt θ θ' (Ici x) x) (hθ' : 0 ≤ θ') :
    HasDerivWithinAt (fun y => T.b (θ y)) (w * θ') (Ici x) x := by
  rcases hθ'.eq_or_lt with h0 | hp
  · subst θ'
    have hB := (hdθ.sub_const T.α).sin.const_add T.hB
    have hC := (hdθ.const_sub T.γ).sin.const_add T.hC
    simpa only [NormalizedFace.b, mul_zero, neg_zero, min_self, ite_self] using
      hasDerivWithinAt_min_right hdθ.sin (hasDerivWithinAt_min_right hB hC)
  · have hv := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hdθ.Ioi_of_Ici
    have hmem : Ioi x ∩ θ ⁻¹' Ici (θ x) ∈ 𝓝[>] x := by
      filter_upwards [self_mem_nhdsWithin, hv.eventually_const_lt hp] with y hy h
      exact ⟨hy, ((slope_pos_iff_of_le (mem_Ioi.mp hy).le).mp h).le⟩
    apply HasDerivWithinAt.Ici_of_Ioi
    exact (hb.comp x (hdθ.Ioi_of_Ici.mono inter_subset_left)
      (fun _ hy => hy.2)).mono_of_mem_nhdsWithin hmem

end DelaunayDirect.EdgeReading
