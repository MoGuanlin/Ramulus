import DelaunayDirect.EndRegions.PicardComparison
import DelaunayDirect.EndRegions.ProfilePicard

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Real Set Topology

variable {a b m R B K L c d r v : ℝ} {I : Set ℝ} {x Z : ℝ → ℝ} {V : ℝ → ℝ → ℝ}

lemma profile_level_dist_le (hI : Convex ℝ I)
    (hdx : ∀ e ∈ I, HasDerivWithinAt x (Z e) I e) (hZ : ∀ e ∈ I, |Z e| ≤ L)
    (hc : c ∈ I) (hd : d ∈ I) : dist (x c) (x d) ≤ L * |c - d| := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact hI.norm_image_sub_le_of_norm_hasDerivWithin_le hdx
    (fun e he => (Real.norm_eq_abs _).trans_le (hZ e he)) hd hc

lemma odeRHS_lipschitz_c (hI : Convex ℝ I) (hv : 0 < v) (hb : ∀ e ∈ I, 1 < e * sin r)
    (hL : ∀ e ∈ I, |profileHc r (odeP e r v)| ≤ L) (hc : c ∈ I) (hd : d ∈ I) :
    dist (odeRHS c r v) (odeRHS d r v) ≤ L * |c - d| :=
  profile_level_dist_le (x := fun e => odeRHS e r v) (Z := fun e => profileHc r (odeP e r v))
    hI (fun e he => (odeRHS_hasDerivAt_c hv (hb e he)).hasDerivWithinAt) hL hc hd

def profileQuotient (V : ℝ → ℝ → ℝ) (c d r : ℝ) := slope (fun e => V e r) c d

lemma profileQuotient_apply :
    profileQuotient V c d r = (V d r - V c r) / (d - c) :=
  slope_def_field _ _ _

lemma profileQuotient_continuousOn {J : Set ℝ} (hc : ContinuousOn (V c) J)
    (hd : ContinuousOn (V d) J) : ContinuousOn (profileQuotient V c d) J :=
  ((hd.sub hc).div_const (d - c)).congr fun _ _ => profileQuotient_apply

lemma profile_level_deriv_of_tendstoUniformlyOn {J : Set ℝ}
    (hlim : TendstoUniformlyOn (profileQuotient V c) Z (𝓝[I \ {c}] c) J) (hr : r ∈ J) :
    HasDerivWithinAt (fun e => V e r) (Z r) I c :=
  hasDerivWithinAt_iff_tendsto_slope.mpr (hlim.tendsto_at hr)

section Step

variable (htube : ∀ e ∈ I, IsPicardTube (odeRHS e) a b m R B K)
    (hm : ∀ e ∈ I, dist (x e) m + B * (b - a) < R)
    (he : ∀ e ∈ I, V e a = x e)
    (hV : ∀ e ∈ I, IsIntegralCurveOn (V e) (odeRHS e) (Icc a b))

include hm he in
private lemma solution_margin {e : ℝ} (h : e ∈ I) : dist (V e a) m + B * (b - a) < R := by
  rw [he e h]
  exact hm e h

include htube hm he hV

theorem profile_solution_dist_le (hI : Convex ℝ I)
    (hpos : ∀ q ∈ closedBall m R, 0 < q) (hb : ∀ e ∈ I, ∀ t ∈ Icc a b, 1 < e * sin t)
    (hL : ∀ e ∈ I, ∀ t ∈ Icc a b, ∀ q ∈ closedBall m R, |profileHc t (odeP e t q)| ≤ L)
    (hc : c ∈ I) (hd : d ∈ I) (hr : r ∈ Icc a b) :
    dist (V c r) (V d r) ≤ (|x c - x d| + L * (b - a) * |c - d|) / (1 - K * (b - a)) := by
  have hδ (t : ℝ) (ht : t ∈ Icc a b) (q : ℝ) (hq : q ∈ closedBall m R) :=
    odeRHS_lipschitz_c hI (hpos q hq) (fun e h => hb e h t ht)
      (fun e h => hL e h t ht q hq) hc hd
  have h := (htube c hc).solution_dist_le_of_field (htube d hd) (hV c hc) (hV d hd)
    (solution_margin hm he hc) (solution_margin hm he hd) hδ hr
  rw [he c hc, he d hd, Real.dist_eq (x c) (x d), mul_right_comm L] at h
  exact h

theorem profileQuotient_integral (hc : c ∈ I) (hd : d ∈ I) (hr : r ∈ Icc a b) :
    profileQuotient V c d r = slope x c d +
      ∫ t in a..r, (odeRHS d t (V d t) - odeRHS c t (V c t)) / (d - c) := by
  have h := (htube d hd).solution_sub_eq (htube c hc) (hV d hd) (hV c hc)
    (solution_margin hm he hd) (solution_margin hm he hc) hr
  rw [profileQuotient_apply, h, he d hd, he c hc, add_div, slope_def_field,
    intervalIntegral.integral_div]

end Step

end DelaunayDirect.EndRegions
