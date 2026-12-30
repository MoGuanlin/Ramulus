import DelaunayChains.LimitFigure.ProfileSegments
import DelaunayChains.LimitFigure.LinearVariation

namespace DelaunayChains.LimitFigure

open ODEModel Set

noncomputable section

variable (fig : LimitFigureBounds) {C x t : ℝ}

theorem continuousOn_profilePartial_time (v : ℝ × ℝ × ℝ) (hC : C ∈ boxI) :
    ContinuousOn (fun u => profilePartial v (C, u, fig.tFam C u)) (J_anchor fig.H) :=
  ContinuousOn.uncurry_left (f := fun c u => profilePartial v (c, u, fig.tFam c u))
    C hC (continuousOn_profilePartial_eval fig v)

def profileVariationRHS (C t z : ℝ) : ℝ :=
  profilePartial (1, 0, 0) (C, t, fig.tFam C t) +
    z * profilePartial (0, 0, 1) (C, t, fig.tFam C t)

theorem profileVariationRHS_eq (hC : C ∈ boxI) (ht : t ∈ J_anchor fig.H) (z : ℝ) :
    profileVariationRHS fig C t z =
      deriv (fun c => odeRHS c t (fig.tFam C t)) C + z * deriv (odeRHS C t) (fig.tFam C t) := by
  have hQ := ((fig.htFam_anchor C hC).1 t ht).2.2.1.ne
  rw [(hasDerivAt_odeRHS_level hQ).deriv, (hasDerivAt_odeRHS_control hQ).deriv]
  rfl

theorem continuousOn_profileVariationRHS (hC : C ∈ boxI) {y : ℝ → ℝ}
    (hy : ContinuousOn y (J_anchor fig.H)) :
    ContinuousOn (fun u => profileVariationRHS fig C u (y u)) (J_anchor fig.H) :=
  (continuousOn_profilePartial_time fig (1, 0, 0) hC).add
    (hy.mul (continuousOn_profilePartial_time fig (0, 0, 1) hC))

def profileVariation (C : ℝ) : ℝ → ℝ :=
  Classical.epsilon (IsLinearVariation
    (fun u => profilePartial (1, 0, 0) (C, u, fig.tFam C u))
    (fun u => profilePartial (0, 0, 1) (C, u, fig.tFam C u))
    (-fig.H) (g0_center + 1 / 10 ^ 6) (dotT fig C (-fig.H)))

theorem isLinearVariation_profileVariation (hC : C ∈ boxI) :
    IsLinearVariation
      (fun u => profilePartial (1, 0, 0) (C, u, fig.tFam C u))
      (fun u => profilePartial (0, 0, 1) (C, u, fig.tFam C u))
      (-fig.H) (g0_center + 1 / 10 ^ 6) (dotT fig C (-fig.H)) (profileVariation fig C) := by
  have hab : -fig.H ≤ g0_center + 1 / 10 ^ 6 := by
    unfold g0_center
    linarith [fig.hH_bounds]
  exact Classical.epsilon_spec (IsLinearVariation.exists_solution _ hab
    (continuousOn_profilePartial_time fig (1, 0, 0) hC)
    (continuousOn_profilePartial_time fig (0, 0, 1) hC))

theorem profileVariation_initial (hC : C ∈ boxI) :
    profileVariation fig C (-fig.H) = dotT fig C (-fig.H) :=
  (isLinearVariation_profileVariation fig hC).initial

theorem continuousOn_profileVariation (hC : C ∈ boxI) :
    ContinuousOn (profileVariation fig C) (J_anchor fig.H) :=
  (isLinearVariation_profileVariation fig hC).continuousOn

theorem hasDerivWithinAt_profileVariation (hC : C ∈ boxI) (ht : t ∈ J_anchor fig.H) :
    HasDerivWithinAt (profileVariation fig C)
      (profileVariationRHS fig C t (profileVariation fig C t)) (J_anchor fig.H) t :=
  (isLinearVariation_profileVariation fig hC).deriv t ht

theorem profileVariation_integral (hC : C ∈ boxI)
    (hx : x ∈ J_anchor fig.H) (ht : t ∈ J_anchor fig.H) (hxt : x ≤ t) :
    profileVariation fig C t - profileVariation fig C x =
      ∫ u in x..t, profileVariationRHS fig C u (profileVariation fig C u) :=
  (isLinearVariation_profileVariation fig hC).integral
    (continuousOn_profilePartial_time fig _ hC) (continuousOn_profilePartial_time fig _ hC)
    hx ht hxt

theorem profileVariation_stability (hC : C ∈ boxI) :
    ∃ L : ℝ, 0 < L ∧ ∀ {y v : ℝ → ℝ} {ε : ℝ},
      ContinuousOn y (J_anchor fig.H) → ContinuousOn v (J_anchor fig.H) →
      (∀ l ∈ J_anchor fig.H, ∀ r ∈ J_anchor fig.H, l ≤ r → y r - y l = ∫ u in l..r, v u) →
      (∀ u ∈ J_anchor fig.H, |v u - profileVariationRHS fig C u (y u)| ≤ ε) →
      ∀ t ∈ J_anchor fig.H, |y t - profileVariation fig C t| ≤
        L * max ε |y (-fig.H) - dotT fig C (-fig.H)| :=
  (isLinearVariation_profileVariation fig hC).stability
    (continuousOn_profilePartial_time fig _ hC) (continuousOn_profilePartial_time fig _ hC)

theorem profileVariation_unique_of_integral (hC : C ∈ boxI) {y : ℝ → ℝ}
    (h₀ : y (-fig.H) = dotT fig C (-fig.H)) (hy : ContinuousOn y (J_anchor fig.H))
    (hi : ∀ l ∈ J_anchor fig.H, ∀ r ∈ J_anchor fig.H, l ≤ r →
      y r - y l = ∫ u in l..r, profileVariationRHS fig C u (y u)) :
    EqOn y (profileVariation fig C) (J_anchor fig.H) :=
  (isLinearVariation_profileVariation fig hC).unique_of_integral
    (continuousOn_profilePartial_time fig _ hC) (continuousOn_profilePartial_time fig _ hC)
    h₀ hy hi

theorem profileVariation_unique (hC : C ∈ boxI) {y : ℝ → ℝ}
    (h₀ : y (-fig.H) = dotT fig C (-fig.H))
    (hd : ∀ u ∈ J_anchor fig.H,
      HasDerivWithinAt y (profileVariationRHS fig C u (y u)) (J_anchor fig.H) u) :
    EqOn y (profileVariation fig C) (J_anchor fig.H) :=
  (isLinearVariation_profileVariation fig hC).unique
    (continuousOn_profilePartial_time fig _ hC) (continuousOn_profilePartial_time fig _ hC)
    ⟨h₀, hd⟩

end

end DelaunayChains.LimitFigure
