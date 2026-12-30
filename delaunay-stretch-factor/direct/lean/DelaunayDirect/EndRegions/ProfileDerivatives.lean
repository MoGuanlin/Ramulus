import DelaunayDirect.EndRegions.ProfileRegularity
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set Topology
open scoped ContDiff

variable {c r v t dc dr dv : ℝ} {C R V : ℝ → ℝ} {s : Set ℝ}

lemma profileH_stationary_along {A B P : ℝ → ℝ} {da db dp : ℝ}
    (hV : HasDerivWithinAt V dv s t) (hA : HasDerivWithinAt A da s t)
    (hB : HasDerivWithinAt B db s t) (hP : HasDerivWithinAt P dp s t)
    (hp : P t ∈ Ioo (0 : ℝ) 1) (hz : profileHp (V t) (A t) (B t) (P t) = 0) :
    HasDerivWithinAt (fun x => profileH (V x) (A x) (B x) (P x))
      (dv * (P t + 1 / P t) / 2 - da * P t / 2 + db * (P t ^ 2 / (1 - P t ^ 2))) s t := by
  have h₀ := ((profileH_hasDerivAt (V t) (A t) (B t) hp).congr_deriv hz).comp_hasDerivWithinAt t hP
  have hi := (hasDerivWithinAt_const t s (1 : ℝ)).fun_div hP hp.1.ne'
  have hq := (hP.fun_pow 2).fun_div ((hP.fun_pow 2).const_sub 1) (profile_denom_pos hp).ne'
  have h₁ := ((hV.sub_const (V t)).fun_mul (hP.fun_add hi)).div_const 2
  have h₂ := ((hA.sub_const (A t)).fun_mul hP).div_const 2
  have h₃ := (hB.sub_const (B t)).fun_mul hq
  have he (x : ℝ) : profileH (V x) (A x) (B x) (P x) =
      profileH (V t) (A t) (B t) (P x) + (V x - V t) * (P x + 1 / P x) / 2 -
        (A x - A t) * P x / 2 + (B x - B t) * (P x ^ 2 / (1 - P x ^ 2)) := by
    unfold profileH
    ring
  simp_rw [he]
  exact (((h₀.fun_add h₁).fun_sub h₂).fun_add h₃).congr_deriv (by simp)

def profileHv (p : ℝ) := (p + 1 / p) / 2

def profileHr (c r p : ℝ) := c * sin r * p / 2 + c * cos r * p ^ 2 / (1 - p ^ 2)

def profileHc (r p : ℝ) := -p * cos r / 2 + p ^ 2 * sin r / (1 - p ^ 2)

theorem odeRHS_hasDerivWithinAt_along (hC : HasDerivWithinAt C dc s t)
    (hR : HasDerivWithinAt R dr s t) (hV : HasDerivWithinAt V dv s t)
    (hv : 0 < V t) (hb : 1 < C t * sin (R t)) :
    HasDerivWithinAt (fun x => odeRHS (C x) (R x) (V x))
      (profileHv (odeP (C t) (R t) (V t)) * dv +
       profileHr (C t) (R t) (odeP (C t) (R t) (V t)) * dr +
       profileHc (R t) (odeP (C t) (R t) (V t)) * dc) s t := by
  have hP := ((odeP_contDiffAt hv hb).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivWithinAt t (hC.prodMk (hR.prodMk hV))
  have hA := hC.fun_mul hR.cos
  have hB := hC.fun_mul hR.sin
  have h := profileH_stationary_along hV hA hB hP (odeP_mem hv hb)
    (profileP_stationary (C t * cos (R t)) hv hb)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_ (odeRHS_eq_profileH hv hb)
  · simp only [Function.comp_apply, profileHv, profileHr, profileHc]
    ring
  · filter_upwards [hV.continuousWithinAt (Ioi_mem_nhds hv), hB.continuousWithinAt (Ioi_mem_nhds hb)]
      with x hx hy using odeRHS_eq_profileH hx hy

lemma odeRHS_hasDerivAt_v (hv : 0 < v) (hb : 1 < c * sin r) :
    HasDerivAt (odeRHS c r) (profileHv (odeP c r v)) v := by
  apply hasDerivWithinAt_univ.mp
  simpa using odeRHS_hasDerivWithinAt_along (hasDerivWithinAt_const v univ c)
    (hasDerivWithinAt_const v univ r) (hasDerivWithinAt_id v univ) hv hb

lemma odeRHS_hasDerivAt_r (hv : 0 < v) (hb : 1 < c * sin r) :
    HasDerivAt (fun x => odeRHS c x v) (profileHr c r (odeP c r v)) r := by
  apply hasDerivWithinAt_univ.mp
  simpa using odeRHS_hasDerivWithinAt_along (hasDerivWithinAt_const r univ c)
    (hasDerivWithinAt_id r univ) (hasDerivWithinAt_const r univ v) hv hb

lemma odeRHS_hasDerivAt_c (hv : 0 < v) (hb : 1 < c * sin r) :
    HasDerivAt (fun x => odeRHS x r v) (profileHc r (odeP c r v)) c := by
  apply hasDerivWithinAt_univ.mp
  simpa using odeRHS_hasDerivWithinAt_along (hasDerivWithinAt_id c univ)
    (hasDerivWithinAt_const c univ r) (hasDerivWithinAt_const c univ v) hv hb

theorem odeRHS_fderiv_apply (hv : 0 < v) (hb : 1 < c * sin r) (dc dr dv : ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ => odeRHS x.1 x.2.1 x.2.2) (c, r, v) (dc, dr, dv) =
      profileHv (odeP c r v) * dv + profileHr c r (odeP c r v) * dr +
        profileHc r (odeP c r v) * dc := by
  have line (x d : ℝ) : HasDerivAt (fun u => x + u * d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add x
  have h := ((odeRHS_contDiffAt hv hb).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 ((line c dc).prodMk ((line r dr).prodMk (line v dv))) (by simp)
  apply h.unique
  apply hasDerivWithinAt_univ.mp
  simpa only [zero_mul, add_zero, Function.comp_def] using
    odeRHS_hasDerivWithinAt_along (line c dc).hasDerivWithinAt (line r dr).hasDerivWithinAt
      ((line v dv).hasDerivWithinAt (s := univ)) (by simpa using hv) (by simpa using hb)

end DelaunayDirect.EndRegions
