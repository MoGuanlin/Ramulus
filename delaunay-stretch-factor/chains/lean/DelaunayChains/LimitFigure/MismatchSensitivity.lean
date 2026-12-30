import DelaunayChains.LimitFigure.PotentialSecondDerivative

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped ContDiff

noncomputable section

variable (fig : LimitFigureBounds) {C x : ℝ}

def ddotW := levelDeriv (dotW fig)

theorem hasDerivWithinAt_dotW_level (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (fun c => dotW fig c x) (ddotZ fig C x) boxI C :=
  (((hasContinuousLevelDeriv_dotZ fig).deriv C hC x hx).add_const (2 * sin x)).congr_of_mem
    (fun _ hc => dotW_eq fig hc hx) hC

theorem ddotW_eq (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    ddotW fig C x = ddotZ fig C x :=
  (hasDerivWithinAt_dotW_level fig hC hx).derivWithin (uniqueDiffOn_boxI C hC)

variable {y : ℝ × ℝ}

theorem hasDerivWithinAt_D_C_level (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun c => D_C fig c y)
      (ddotZ fig C y.1 - rho_ratio fig.wfun y.2 * ddotZ fig C (j_arg fig.wfun y.1 y.2))
      boxI C := by
  have hz := (hasContinuousLevelDeriv_dotZ fig).deriv C hC _ (g_mem_anchor fig hy)
  have hw := hasDerivWithinAt_dotW_level fig hC (j_mem_anchor fig hy)
  exact (hz.sub (hw.const_mul (rho_ratio fig.wfun y.2))).congr_of_mem
    (fun _ hc => D_C_eq fig hc hy) hC

theorem iteratedDerivWithin_two_D (hC : C ∈ boxI) (hy : y ∈ boxB) :
    iteratedDerivWithin 2 (fun c => D fig c y) boxI C =
      ddotZ fig C y.1 - rho_ratio fig.wfun y.2 * ddotZ fig C (j_arg fig.wfun y.1 y.2) := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact ((hasDerivWithinAt_D_C_level fig hC hy).congr_of_mem
    (fun _ hc => derivWithin_D_eq_D_C fig hc hy) hC).derivWithin (uniqueDiffOn_boxI C hC)

theorem RunTemplates.ddotZ_sub_rho_mul_neg {fig : LimitFigureBounds} (p : RunTemplates fig) :
    ddotZ fig p.C p.g - rho_ratio fig.wfun p.q * ddotZ fig p.C p.j < 0 := by
  have hr : rho_ratio fig.wfun p.q < 1 := (fig.hstrip_rho _ p.hB).2.trans (by norm_num)
  obtain ⟨h₁, h₂⟩ := p.ddotZ_g_bounds
  exact sub_neg.mpr ((h₁.trans_lt h₂).trans (lt_mul_of_lt_one_left p.ddotZ_j_neg hr))

theorem D_CC_neg (hC : C ∈ boxI) (hy : y ∈ boxB) :
    iteratedDerivWithin 2 (fun c => D fig c y) boxI C < 0 := by
  rw [iteratedDerivWithin_two_D fig hC hy]
  exact (⟨C, y.1, y.2, hC, hy⟩ : RunTemplates fig).ddotZ_sub_rho_mul_neg

theorem deriv2_D (hC : C ∈ interior boxI) (hy : y ∈ boxB) :
    deriv (deriv (fun c => D fig c y)) C =
      ddotZ fig C y.1 - rho_ratio fig.wfun y.2 * ddotZ fig C (j_arg fig.wfun y.1 y.2) :=
  ((hasDerivWithinAt_D_C_level fig (interior_subset hC) hy).hasDerivAt
    (mem_interior_iff_mem_nhds.mp hC)).deriv

theorem deriv2_D_neg (hC : C ∈ interior boxI) (hy : y ∈ boxB) :
    deriv (deriv (fun c => D fig c y)) C < 0 := by
  rw [deriv2_D fig hC hy, ← iteratedDerivWithin_two_D fig (interior_subset hC) hy]
  exact D_CC_neg fig (interior_subset hC) hy

theorem contDiffOn_D_level_infty (hy : y ∈ boxB) :
    ContDiffOn ℝ ∞ (fun c => D fig c y) boxI := by
  refine contDiffOn_infty.mpr fun n => ?_
  have hz := (levelRegular_anchorZ fig n).contDiffOn_level (g_mem_anchor fig hy)
  have hw := (levelRegular_anchorW fig n).contDiffOn_level (j_mem_anchor fig hy)
  exact hz.sub (contDiffOn_const.mul hw)

theorem contDiffOn_D_C_level_infty (hy : y ∈ boxB) :
    ContDiffOn ℝ ∞ (fun c => D_C fig c y) boxI :=
  ((contDiffOn_infty_iff_derivWithin uniqueDiffOn_boxI).mp
    (contDiffOn_D_level_infty fig hy)).2.congr fun _ hc => (derivWithin_D_eq_D_C fig hc hy).symm

theorem contDiffOn_N_level_infty (hy : y ∈ boxB) :
    ContDiffOn ℝ ∞ (fun c => N fig c y) boxI :=
  contDiffOn_id.sub ((contDiffOn_D_level_infty fig hy).div (contDiffOn_D_C_level_infty fig hy)
    fun _ hc => (D_C_pos fig hc hy).ne')

theorem strictConcaveOn_D (hy : y ∈ boxB) :
    StrictConcaveOn ℝ boxI (fun c => D fig c y) :=
  strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (contDiffOn_D_level_infty fig hy).continuousOn
    (fun _ hc => deriv2_D_neg fig hc hy)

theorem D_lt_tangent {C C' : ℝ} (hC : C ∈ boxI) (hC' : C' ∈ boxI) (hne : C ≠ C')
    {y : ℝ × ℝ} (hy : y ∈ boxB) :
    D fig C' y < D fig C y + D_C fig C y * (C' - C) := by
  have hc := strictConcaveOn_D fig hy
  have hd := differentiableAt_D_level fig hC hy
  unfold D_C
  rcases hne.lt_or_gt with h | h
  · have hs := hc.slope_lt_deriv hC hC' h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · have hs := hc.deriv_lt_slope hC' hC h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hs
    linarith

theorem N_maximum {C : ℝ} (hC : C ∈ boxI) {y : ℝ × ℝ} (hy : y ∈ boxB) :
    N fig C y ≤ fig.C_star ∧
      (N fig C y = fig.C_star ↔ C = fig.C_star ∧ y = starAngles fig) := by
  by_cases he : C = fig.C_star ∧ y = starAngles fig
  · simp [he.1, he.2, N_star]
  have hpos : 0 < D fig C y + D_C fig C y * (fig.C_star - C) := by
    by_cases h : C = fig.C_star
    · have hne : starAngles fig ≠ y := fun e => he ⟨h, e.symm⟩
      simpa [h] using D_pos_of_ne_starAngles fig hy hne
    · have hl : 0 ≤ D fig fig.C_star y :=
        (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
          (angular_loss fig hy)
      exact hl.trans_lt (D_lt_tangent fig hC fig.hrootA.1 h hy)
  have hlt : N fig C y < fig.C_star := by
    rw [N, sub_lt_comm, lt_div_iff₀ (D_C_pos fig hC hy)]
    linarith
  exact ⟨hlt.le, iff_of_false hlt.ne he⟩

end

end DelaunayChains.LimitFigure
