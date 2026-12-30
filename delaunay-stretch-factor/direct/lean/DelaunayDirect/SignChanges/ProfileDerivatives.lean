import DelaunayDirect.SignChanges.ProfileImplicit
import DelaunayDirect.SignChanges.Stationary

namespace DelaunayDirect.SignChanges.ProfileRoot

open DirectModel Real Set Filter
open scoped Topology

noncomputable section

def curvature (A B p f : ℝ) :=
  (1 + p ^ 2) / (2 * p) * f + B * p / 2 + (A - 1) * p ^ 2 / (1 - p ^ 2)

def angleRate (A B w p f : ℝ) :=
  2 * fixedRate A B p f / Np B w p / (1 + p ^ 2)

private theorem negF_split (a b v A B w p : ℝ) :
    -F A B w p = -F a b v p + (a - A) * (p / 2) +
      (B - b) * (p ^ 2 / (1 - p ^ 2)) + (w - v) * ((1 + p ^ 2) / (2 * p)) := by
  unfold F
  ring

theorem IsRoot.dNegF {V p : ℝ → ℝ} {C r f d : ℝ} {S : Set ℝ}
    (hs : IsRoot (1 + C * cos r) (C * sin r) (V r) (p r))
    (hV : HasDerivWithinAt V f S r) (hp : HasDerivWithinAt p d S r) :
    HasDerivWithinAt (fun x => -F (1 + C * cos x) (C * sin x) (V x) (p x))
      (curvature (1 + C * cos r) (C * sin r) (p r) f) S r := by
  have h₀ := ((dF (1 + C * cos r) (C * sin r) (V r) hs.mem).comp_hasDerivWithinAt r hp).neg
  rw [hs.eq_zero, zero_mul, neg_zero] at h₀
  have hA := (((Real.hasDerivAt_cos r).const_mul C).const_add 1).hasDerivWithinAt (s := S)
  have hB := ((Real.hasDerivAt_sin r).const_mul C).hasDerivWithinAt (s := S)
  have h₁ := (hA.const_sub (1 + C * cos r)).mul (hp.div_const 2)
  have h₂ := (hB.sub_const (C * sin r)).mul
    ((hp.pow 2).div ((hp.pow 2).const_sub 1) (z_pos hs.mem).ne')
  have h₃ := (hV.sub_const (V r)).mul
    (((hp.pow 2).const_add 1).div (hp.const_mul 2) (mul_pos two_pos hs.mem.1).ne')
  have h := (((h₀.add h₁).add h₂).add h₃).congr_deriv
    (g' := curvature (1 + C * cos r) (C * sin r) (p r) f) (by
      simp only [sub_self, zero_mul, add_zero, Pi.div_apply, Pi.pow_apply, curvature]
      ring)
  have he (x : ℝ) := negF_split (1 + C * cos r) (C * sin r) (V r)
    (1 + C * cos x) (C * sin x) (V x) (p x)
  exact h.congr (fun x _ => he x) (he r)

variable {M : MatchingRootBounds} {r : ℝ}

local notation "T" => r0_of M.a0
local notation "S" => domExt M.a0

theorem start_lt_end (M : MatchingRootBounds) : r0_of M.a0 < 204 / 100 := by
  linarith [M.hr0_bounds.2]

theorem uniqueDiffOn_ext (M : MatchingRootBounds) : UniqueDiffOn ℝ (domExt M.a0) :=
  uniqueDiffOn_Icc (start_lt_end M)

theorem coeffB_gt_one (hr : r ∈ S) : 1 < M.C_circ * sin r := by
  have hu : (204 : ℝ) / 100 ≤ π - T := by linarith [pi_gt_three, M.hr0_bounds.2]
  have hs := (physical_sine (M := M) (A := r) ⟨hr.1, hr.2.trans hu⟩).1
  have hc : 3 / 2 < M.C_circ := lt_trans (by norm_num [C_lo15]) M.hC_lo
  have hc₀ : 0 < M.C_circ := lt_trans (by norm_num) hc
  exact lt_of_lt_of_le (by norm_num)
    (mul_le_mul hc.le (M.ha0_root.1.le.trans hs) (by norm_num) hc₀.le)

variable (P : ProfileBounds M)

theorem slope_eqOn :
    EqOn (derivWithin P.V_ext S)
      (fun x => -F (1 + M.C_circ * cos x) (M.C_circ * sin x) (P.V_ext x) (halfParam P x)) S :=
  fun x hx => (profile_slope P hx).derivWithin (uniqueDiffOn_ext M x hx)

theorem beta_eqOn : EqOn P.beta_ext (fun x => 2 * arctan (halfParam P x)) S :=
  fun x hx => (half_spec (P.hbeta_ext_mem x hx)).2.symm

theorem dSlope (hr : r ∈ S) :
    HasDerivWithinAt (derivWithin P.V_ext S)
      (curvature (1 + M.C_circ * cos r) (M.C_circ * sin r) (halfParam P r)
        (derivWithin P.V_ext S r)) S r := by
  have hV := (profile_slope P hr).differentiableWithinAt.hasDerivWithinAt
  have hp := dHalfParam P hr (coeffB_gt_one hr)
  have h := IsRoot.dNegF (profile_root P hr) hV hp
  exact h.congr_of_mem (fun _ hx => slope_eqOn P hx) hr

theorem dBeta (hr : r ∈ S) :
    HasDerivWithinAt P.beta_ext
      (angleRate (1 + M.C_circ * cos r) (M.C_circ * sin r) (P.V_ext r) (halfParam P r)
        (derivWithin P.V_ext S r)) S r := by
  have hp := dHalfParam P hr (coeffB_gt_one hr)
  have h := (hp.arctan.const_mul 2).congr_of_mem (f₁ := P.beta_ext)
    (fun _ hx => beta_eqOn P hx) hr
  refine h.congr_deriv ?_
  unfold angleRate
  ring

theorem derivWithin_slope (hr : r ∈ S) :
    derivWithin (derivWithin P.V_ext S) S r =
      curvature (1 + M.C_circ * cos r) (M.C_circ * sin r) (halfParam P r)
        (derivWithin P.V_ext S r) :=
  (dSlope P hr).derivWithin (uniqueDiffOn_ext M r hr)

theorem derivWithin_beta (hr : r ∈ S) :
    derivWithin P.beta_ext S r =
      angleRate (1 + M.C_circ * cos r) (M.C_circ * sin r) (P.V_ext r) (halfParam P r)
        (derivWithin P.V_ext S r) :=
  (dBeta P hr).derivWithin (uniqueDiffOn_ext M r hr)

theorem continuousOn_curvature : ContinuousOn (derivWithin (derivWithin P.V_ext S) S) S := by
  have hp : ContinuousOn (halfParam P) S :=
    fun _ hx => continuousWithinAt_halfParam P hx (coeffB_gt_one hx)
  have hV : ContinuousOn (derivWithin P.V_ext S) S :=
    fun _ hx => (dSlope P hx).continuousWithinAt
  have h₁ : ContinuousOn (fun _ => (1 : ℝ)) S := continuousOn_const
  have hv := (h₁.add (hp.pow 2)).div (continuousOn_const.mul hp)
    (fun _ hx => (mul_pos two_pos (profile_root P hx).mem.1).ne')
  have ha : ContinuousOn (fun x => 1 + M.C_circ * cos x - 1) S := by fun_prop
  have hb : ContinuousOn (fun x => M.C_circ * sin x * halfParam P x / 2) S := by fun_prop
  have hz := (ha.mul (hp.pow 2)).div (h₁.sub (hp.pow 2))
    (fun _ hx => (z_pos (profile_root P hx).mem).ne')
  exact (((hv.mul hV).add hb).add hz).congr (fun _ hx => derivWithin_slope P hx)

theorem slope_eq_near {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hs : S ∈ 𝓝[J] r) :
    derivWithin P.V_ext J =ᶠ[𝓝[J] r] derivWithin P.V_ext S := by
  filter_upwards [eventually_mem_nhdsWithin, hs, eventually_mem_nhdsWithin_iff.mpr hs]
    with x hx hxS hn
  exact derivWithin_of_mem_nhdsWithin hn (hJ x hx) (profile_slope P hxS).differentiableWithinAt

theorem dSlope_right :
    HasDerivWithinAt (derivWithin P.V_ext (Ici T))
      (curvature (1 + M.C_circ * cos T) (M.C_circ * M.a0) (halfParam P T)
        (derivWithin P.V_ext (Ici T) T)) (Ici T) T := by
  have hn : S ∈ 𝓝[≥] T := Icc_mem_nhdsGE (start_lt_end M)
  have he := slope_eq_near P (uniqueDiffOn_Ici T) hn
  have hd := (dSlope P (r := T) ⟨le_rfl, (start_lt_end M).le⟩).mono_of_mem_nhdsWithin hn
  rw [sin_cut M, ← he.eq_of_nhdsWithin self_mem_Ici] at hd
  exact hd.congr_of_eventuallyEq_of_mem he self_mem_Ici

theorem dBeta_right :
    HasDerivWithinAt P.beta_ext
      (angleRate (1 + M.C_circ * cos T) (M.C_circ * M.a0) (P.V_ext T) (halfParam P T)
        (derivWithin P.V_ext (Ici T) T)) (Ici T) T := by
  have hn : S ∈ 𝓝[≥] T := Icc_mem_nhdsGE (start_lt_end M)
  have he := slope_eq_near P (uniqueDiffOn_Ici T) hn
  have hd := (dBeta P (r := T) ⟨le_rfl, (start_lt_end M).le⟩).mono_of_mem_nhdsWithin hn
  rwa [sin_cut M, ← he.eq_of_nhdsWithin self_mem_Ici] at hd

theorem slope_eq_deriv : EqOn (derivWithin P.V_ext S) (deriv P.V_ext) S := by
  have hi : EqOn (derivWithin P.V_ext S) (deriv P.V_ext) (Ioo T (204 / 100)) :=
    fun _ hx => derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  refine hi.of_subset_closure (fun _ hx => (dSlope P hx).continuousWithinAt)
    (fun x hx => ?_) Ioo_subset_Icc_self ?_
  · have hd := differentiableAt_of_deriv_ne_zero (P.hV_ext_convex x hx).ne'
    exact hd.continuousAt.continuousWithinAt
  · rw [closure_Ioo (start_lt_end M).ne]
    exact Subset.rfl

theorem curvature_eq_deriv (hr : r ∈ S) :
    derivWithin (derivWithin P.V_ext S) S r = deriv (deriv P.V_ext) r := by
  rw [derivWithin_congr (slope_eq_deriv P) (slope_eq_deriv P hr)]
  exact (differentiableAt_of_deriv_ne_zero (P.hV_ext_convex r hr).ne').derivWithin
    (uniqueDiffOn_ext M r hr)

theorem modeSlope_profile (hr : r ∈ Icc T P.R_zero) :
    ModeSlope M.C_circ T P.R_zero (π - T) P.V_ext .middle r (G_of M.C_circ P.V_ext r)
      (M.C_circ * sin r + derivWithin P.V_ext S r)
      (some (M.C_circ * cos r + derivWithin (derivWithin P.V_ext S) S r)) := by
  have h : r ∈ S := ⟨hr.1, by linarith [hr.2, P.hR_bounds.2]⟩
  rw [curvature_eq_deriv P h, slope_eq_deriv P h]
  exact ModeSlope.profile hr

end

end DelaunayDirect.SignChanges.ProfileRoot
