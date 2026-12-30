import DelaunayDirect.MediumAngles.ExitArgmin
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace DelaunayDirect.MediumAngles

open Asymptotics DirectModel Filter Metric Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {A φ u y : ℝ}

theorem exitAngle_contDiffOn (M : MatchingRootBounds) :
    ContDiffOn ℝ 1 (exitAngle M) (Icc (T M) (F M)) := by
  have hd := uniqueDiffOn_Icc (T_lt_F M)
  exact (contDiffOn_one_iff_derivWithin hd).mpr
    ⟨fun _ h => (exitAngle_hasDerivWithinAt h).differentiableWithinAt,
      (exitSlope_continuous M).congr fun x h =>
        (exitAngle_hasDerivWithinAt h).derivWithin (hd x h)⟩

local notation "Params" => (ℝ × ℝ × ℝ)

private def exitDomain (M : MatchingRootBounds) : Set Params :=
  {p | p.1 ∈ Ioo (T M) (F M)}

private def exitCostLift (M : MatchingRootBounds) (p : Params) (z : ℝ × ℝ) : ℝ :=
  let f := exitAngle M p.1
  P_pi2 - f + sin f - M.C_circ * sin (z.1 + f) + 2 * sin f * z.2 +
    M.C_circ * trialHeight p.2.1 p.2.2 p.1 * sin (exitOrientation M p.2.1 p.1 - z.1)

private theorem exitCostLift_contDiffOn (M : MatchingRootBounds) :
    ContDiffOn ℝ 1 (Function.uncurry (exitCostLift M)) (exitDomain M ×ˢ univ) := by
  have hf : ContDiffOn ℝ 1 (fun q : Params × ℝ × ℝ => exitAngle M q.1.1)
      (exitDomain M ×ˢ univ) :=
    (exitAngle_contDiffOn M).comp (f := fun q : Params × ℝ × ℝ => q.1.1)
      (s := exitDomain M ×ˢ univ) (by fun_prop)
      (fun _ h => Ioo_subset_Icc_self h.1)
  unfold Function.uncurry exitCostLift trialHeight exitOrientation
  dsimp only
  fun_prop

private theorem exitDomain_prod_nhds {X : Type*} [TopologicalSpace X] (φ u : ℝ) (z : X)
    (hA : A ∈ Ioo (T M) (F M)) :
    exitDomain M ×ˢ univ ∈ 𝓝 ((A, φ, u), z) :=
  prod_mem_nhds (continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds hA.1 hA.2)) univ_mem

theorem exitCost_param_differentiableAt (φ u y : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    DifferentiableAt ℝ (fun p : Params => exitCost P p.2.1 p.2.2 p.1 y) (A, φ, u) := by
  have hd := (exitCostLift_contDiffOn M).contDiffAt (exitDomain_prod_nhds φ u (y, B P y) hA)
  exact (hd.differentiableAt one_ne_zero).comp (A, φ, u) (f := fun p : Params => (p, y, B P y))
    (differentiableAt_id.prodMk (differentiableAt_const (y, B P y)))

private theorem lift_fderiv_continuousAt {g : Params → ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (exitDomain M ×ˢ univ))
    (φ u y : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    ContinuousAt (fun q : Params × ℝ =>
      fderiv ℝ (fun p => g p (q.2, B P q.2)) q.1) ((A, φ, u), y) := by
  have ho : IsOpen (exitDomain M) := isOpen_Ioo.preimage continuous_fst
  have hc := (ContDiffOn.fderiv_left (n := 0) ho hg).continuousOn
  have hb : Continuous (fun q : Params × ℝ => (q.1, q.2, B P q.2)) :=
    continuous_fst.prodMk (continuous_snd.prodMk ((B_continuous P).comp continuous_snd))
  exact (hc.continuousAt (exitDomain_prod_nhds φ u (y, B P y) hA)).comp
    (x := ((A, φ, u), y)) (f := fun q : Params × ℝ => (q.1, q.2, B P q.2)) hb.continuousAt

theorem exitCost_fderiv_continuousAt (φ u y : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    ContinuousAt (fun q : Params × ℝ =>
      fderiv ℝ (fun p : Params => exitCost P p.2.1 p.2.2 p.1 q.2) q.1) ((A, φ, u), y) :=
  lift_fderiv_continuousAt P (exitCostLift_contDiffOn M) φ u y hA

private theorem sub_isLittleO_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → ℝ} {x : E} {z : E → ℝ}
    (hd : ∀ᶠ w in 𝓝 (x, y), DifferentiableAt ℝ (g w.2) w.1)
    (hc : ContinuousAt (fun w : E × ℝ => fderiv ℝ (g w.2) w.1) (x, y))
    (hz : Tendsto z (𝓝 x) (𝓝 y)) :
    (fun q => g (z q) q - g (z q) x - fderiv ℝ (g y) x (q - x)) =o[𝓝 x] (fun q => q - x) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp
    (hd.and (Metric.tendsto_nhds.mp hc ε hε))
  rw [← ball_prod_same] at hb
  filter_upwards [ball_mem_nhds x hr, hz.eventually_mem (ball_mem_nhds _ hr)] with q hq hq'
  refine (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
    (f := g (z q)) (φ := fderiv ℝ (g y) x) ?_ ?_ (mem_ball_self hr) hq
  · exact fun p hp => (hb (p, z q) ⟨hp, hq'⟩).1
  · intro p hp
    rw [← dist_eq_norm]
    exact (hb (p, z q) ⟨hp, hq'⟩).2.le

theorem exitCost_sub_isLittleO (hA : A ∈ Ioo (T M) (F M)) {z : Params → ℝ}
    (hz : Tendsto z (𝓝 (A, φ, u)) (𝓝 y)) :
    (fun q : Params => exitCost P q.2.1 q.2.2 q.1 (z q) - exitCost P φ u A (z q) -
      fderiv ℝ (fun p : Params => exitCost P p.2.1 p.2.2 p.1 y) (A, φ, u) (q - (A, φ, u)))
      =o[𝓝 (A, φ, u)] (fun q => q - (A, φ, u)) := by
  refine sub_isLittleO_of_fderiv (g := fun v (p : Params) => exitCost P p.2.1 p.2.2 p.1 v)
    ?_ (exitCost_fderiv_continuousAt P φ u y hA) hz
  have ha : ContinuousAt (fun w : Params × ℝ => w.1.1) ((A, φ, u), y) := by fun_prop
  filter_upwards [ha.preimage_mem_nhds (Ioo_mem_nhds hA.1 hA.2)] with w hw
  exact exitCost_param_differentiableAt P w.1.2.1 w.1.2.2 w.2 hw

theorem exitMinimum_hasFDerivAt (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : IsExitMin P φ u A y) :
    HasFDerivAt (fun p : Params => exitMinimum P p.2.1 p.2.2 p.1)
      (fderiv ℝ (fun p : Params => exitCost P p.2.1 p.2.2 p.1 y) (A, φ, u)) (A, φ, u) := by
  have hz : Tendsto (fun q : Params => exitArgmin P q.2.1 q.2.2 q.1) (𝓝 (A, φ, u)) (𝓝 y) := by
    rw [← exitArgmin_eq P U hu hA hy]
    exact exitArgmin_continuousAt P U hu hA
  have hl := exitCost_sub_isLittleO P hA hz
  have hr := (exitCost_param_differentiableAt P φ u y hA).hasFDerivAt.isLittleO
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  filter_upwards [exitMinimum_sub_bounds P U hu hA hy, hl.def hε, hr.def hε] with q hb h₁ h₂
  rw [Real.norm_eq_abs, abs_le] at h₁ h₂ ⊢
  exact ⟨h₁.1.trans (sub_le_sub_right hb.1 _), (sub_le_sub_right hb.2 _).trans h₂.2⟩

private def exitQuotient (M : MatchingRootBounds) (q : Params × ℝ) : ℝ :=
  (q.1.1 - P_pi2 + M.C_circ * cos q.1.1 * sin q.1.2.1 + q.2) / sin q.1.1

private theorem exitQuotient_contDiffOn (M : MatchingRootBounds) :
    ContDiffOn ℝ 1 (exitQuotient M) (exitDomain M ×ˢ univ) := by
  unfold exitQuotient
  refine ContDiffOn.fun_div (by fun_prop) (by fun_prop) fun _ h => ?_
  exact (middle_sin_pos (Ioo_subset_Icc_self h.1)).ne'

private theorem exitQuotient_differentiableAt (φ u v : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    DifferentiableAt ℝ (exitQuotient M) ((A, φ, u), v) :=
  ((exitQuotient_contDiffOn M).contDiffAt (exitDomain_prod_nhds φ u v hA)).differentiableAt
    one_ne_zero

theorem exitCandidate_param_differentiableAt (φ u y : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    DifferentiableAt ℝ (fun p : Params => exitCandidate P p.2.1 p.2.2 p.1 y) (A, φ, u) := by
  have hd := differentiableAt_id.prodMk (exitCost_param_differentiableAt P φ u y hA)
  exact (exitQuotient_differentiableAt φ u (exitCost P φ u A y) hA).comp (A, φ, u)
    (f := fun p : Params => (p, exitCost P p.2.1 p.2.2 p.1 y)) hd

theorem exitCandidate_fderiv_continuousAt (φ u y : ℝ) (hA : A ∈ Ioo (T M) (F M)) :
    ContinuousAt (fun q : Params × ℝ =>
      fderiv ℝ (fun p : Params => exitCandidate P p.2.1 p.2.2 p.1 q.2) q.1) ((A, φ, u), y) := by
  refine lift_fderiv_continuousAt P (g := fun p z => exitQuotient M (p, exitCostLift M p z))
    ?_ φ u y hA
  exact (exitQuotient_contDiffOn M).comp (f := fun q : Params × ℝ × ℝ =>
    (q.1, exitCostLift M q.1 q.2)) (contDiffOn_fst.prodMk (exitCostLift_contDiffOn M))
      (fun _ h => ⟨h.1, mem_univ _⟩)

theorem exitL_hasFDerivAt (U : UniqueSign P) (hu : |u| < sin φ)
    (hA : A ∈ Ioo (T M) (F M)) (hy : IsExitMin P φ u A y) :
    HasFDerivAt (fun p : Params => exitL P p.2.1 p.2.2 p.1)
      (fderiv ℝ (fun p : Params => exitCandidate P p.2.1 p.2.2 p.1 y) (A, φ, u)) (A, φ, u) := by
  obtain ⟨D, hd⟩ := exitQuotient_differentiableAt φ u (exitMinimum P φ u A) hA
  have hd' : HasFDerivAt (exitQuotient M) D ((A, φ, u), exitCost P φ u A y) := by
    rw [hy.2]
    exact hd
  have hm := (hasFDerivAt_id (A, φ, u)).prodMk (exitMinimum_hasFDerivAt P U hu hA hy)
  have hc := (hasFDerivAt_id (A, φ, u)).prodMk
    (exitCost_param_differentiableAt P φ u y hA).hasFDerivAt
  have hl := hd.comp (A, φ, u) (f := fun p : Params => (p, exitMinimum P p.2.1 p.2.2 p.1)) hm
  have hg := hd'.comp (A, φ, u) (f := fun p : Params => (p, exitCost P p.2.1 p.2.2 p.1 y)) hc
  exact hl.congr_fderiv hg.fderiv.symm

theorem exitL_hasDerivAt_iff_candidate (U : UniqueSign P) {a v w : ℝ → ℝ} {t m : ℝ}
    (hu : |w t| < sin (v t)) (hA : a t ∈ Ioo (T M) (F M)) (hy : IsExitMin P (v t) (w t) (a t) y)
    (ha : DifferentiableAt ℝ a t) (hv : DifferentiableAt ℝ v t) (hw : DifferentiableAt ℝ w t) :
    HasDerivAt (fun x => exitL P (v x) (w x) (a x)) m t ↔
      HasDerivAt (fun x => exitCandidate P (v x) (w x) (a x) y) m t := by
  have hp := ha.hasDerivAt.prodMk (hv.hasDerivAt.prodMk hw.hasDerivAt)
  have hl := (exitL_hasFDerivAt P U hu hA hy).comp_hasDerivAt_of_eq t hp rfl
  have hc := (exitCandidate_param_differentiableAt P (v t) (w t) y hA).hasFDerivAt
    |>.comp_hasDerivAt_of_eq t hp rfl
  exact ⟨fun h => hc.congr_deriv (hl.unique h), fun h => hl.congr_deriv (hc.unique h)⟩

end

end DelaunayDirect.MediumAngles
