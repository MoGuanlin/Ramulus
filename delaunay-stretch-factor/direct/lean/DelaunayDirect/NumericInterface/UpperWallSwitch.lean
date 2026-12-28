module

public import DelaunayDirect.NumericInterface.UpperWallEndpoints
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set
open scoped Topology

namespace WallSpan

variable {L θ ξ : ℝ}

theorem arcsin_sin_e (hL : L ∈ Ioc 0 1.1) : arcsin (sin (e L)) = e L :=
  arcsin_sin ((neg_lt_zero.mpr pi_div_two_pos).trans (e_pos hL)).le
    ((e_lt_b hL).trans (b_lt_pi_div_two hL)).le

theorem arcsin_sin_b (hL : L ∈ Ioc 0 1.1) : arcsin (sin (b L)) = b L :=
  arcsin_sin ((neg_lt_zero.mpr pi_div_two_pos).trans
    ((e_pos hL).trans (e_lt_b hL))).le (b_lt_pi_div_two hL).le

theorem switch_phase (hL : L ∈ Ioc 0 1.1) (h : -θ - ξ = L) :
    ODE.q θ (sin (b L)) (sin (e L)) = ξ := by
  rw [ODE.q, sub_sub, sin_sum hL, ← h, sub_sub_cancel]

theorem switch_constraint (hL : L ∈ Ioc 0 1.1) :
    ODE.C (sin (b L)) (sin (e L)) = 0 := by
  rw [ODE.C, arcsin_sin_b hL, arcsin_sin_e hL, b_sub_e, sub_sub, sin_sum hL, sub_self]

theorem switch_cos (h : -θ - ξ = L) :
    cos (e L) * cos ξ - cos (b L) * cos θ =
      -sin (b L) * sin θ - sin (e L) * sin ξ := by
  have ha : b L + θ = e L - ξ := by linarith only [b_sub_e L, h]
  have hc := congrArg cos ha
  rw [cos_add, cos_sub] at hc
  linarith only [hc]

theorem switch_cos_cap (h : -θ - ξ = L) :
    cos (e L) * cos ξ - cos (b L) * cos θ = sin L * sin (e L - θ) := by
  rw [show ξ = -(θ + L) by linarith only [h], cos_neg, b, cos_add, cos_add, sin_sub]
  ring

theorem switch_N (U : ℝ) (φ : ℝ → ℝ) (hL : L ∈ Ioc 0 1.1) (h : -θ - ξ = L) :
    ODE.N U φ θ (sin (b L)) (sin (e L)) =
      L - U * (cos (e L) * cos ξ - cos (b L) * cos θ) +
        sin (e L) * φ ξ - sin (b L) * φ θ := by
  simp only [ODE.N, switch_phase hL h, ODE.c, ← cos_arcsin, arcsin_sin_b hL,
    arcsin_sin_e hL, b_sub_e]

end WallSpan

open WallSpan

namespace ODERootData

variable (R : ODERootData) {L θ ξ : ℝ}

theorem trace_subset_capWindow : Icc (-R.D) R.p ⊆ Icc (-3 / 4) R.p :=
  Icc_subset_Icc (by linarith [R.D_bracket.2]) le_rfl

def wallCap (θ ξ : ℝ) : ℝ :=
  let a := -(θ + ξ) / 2
  let β := arcsin (a / cos a)
  2 * a - R.U_star * sin (2 * a) * sin (β - θ - a) +
    sin (β - a) * R.f ξ - sin (β + a) * R.f θ

theorem wallCap_eq_span (h : -θ - ξ = L) :
    R.wallCap θ ξ = L - R.U_star * sin L * sin (e L - θ) +
      sin (e L) * R.f ξ - sin (b L) * R.f θ := by
  simp only [wallCap, show -(θ + ξ) / 2 = L / 2 by linarith only [h], b, e]
  ring_nf

theorem N_eq_wallCap (hL : L ∈ Ioc 0 1.1) (h : -θ - ξ = L) :
    ODE.N R.U_star R.f θ (sin (b L)) (sin (e L)) = R.wallCap θ ξ := by
  rw [switch_N _ _ hL h, switch_cos_cap h, R.wallCap_eq_span h, mul_assoc]

theorem N_eq_wallTrace (hL : L ∈ Ioc 0 1.1) (h : -θ - ξ = L) :
    ODE.N R.U_star R.f θ (sin (b L)) (sin (e L)) =
      sin (e L) * R.g ξ - sin (b L) * R.j θ := by
  rw [switch_N _ _ hL h, switch_cos h, g, j]
  linear_combination -sin_sum hL

theorem wallCap_eq_trace (hL : L ∈ Ioc 0 1.1) (h : -θ - ξ = L) :
    R.wallCap θ ξ = sin (e L) * R.g ξ - sin (b L) * R.j θ :=
  (R.N_eq_wallCap hL h).symm.trans (R.N_eq_wallTrace hL h)

theorem neg_p_sub_q : -R.p - R.q = R.L_star := by linarith only [R.neg_p_sub_L_star]

theorem wallCap_star : R.wallCap R.p R.q = 0 := by
  have hL := grid_subset (R.wallSpan_subset R.L_star_mem_wallSpan)
  rw [← R.N_eq_wallCap hL R.neg_p_sub_q, R.wallAngles_star.1, R.wallAngles_star.2,
    R.sin_A_0, R.sin_E_0]
  exact R.balance

theorem hasDerivAt_wallCap_star {P Q : ℝ → ℝ} {x dp dq : ℝ}
    (hP : HasDerivAt P dp x) (hQ : HasDerivAt Q dq x) (hp : P x = R.p) (hq : Q x = R.q) :
    HasDerivAt (fun r => R.wallCap (P r) (Q r)) 0 x := by
  let l := fun r => -P r - Q r
  have hl : HasDerivAt l (-dp - dq) x := hP.fun_neg.fun_sub hQ
  have hx : l x = R.L_star := by simp only [l, hp, hq, R.neg_p_sub_q]
  have hn : Ioc 0 1.1 ∈ 𝓝 (l x) := by
    rw [hx]
    exact Ioc_mem_nhds R.L_star_mem.1 (by linarith only [R.L_star_mem.2])
  have hev := hl.continuousAt.eventually_mem hn
  have hL := hev.self_of_nhds
  have hs := ((hasDerivAt_b hL).comp x hl).sin
  have ht := ((hasDerivAt_e hL).comp x hl).sin
  have hc : HasDerivAt (fun r => ODE.C (sin (b (l r))) (sin (e (l r)))) 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with r hr
    exact switch_constraint hr
  have hd := R.stationary_on_contact hP hs ht hp
    (by rw [Function.comp_apply, hx, R.wallAngles_star.2, R.sin_A_0])
    (by rw [Function.comp_apply, hx, R.wallAngles_star.1, R.sin_E_0]) hc
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hev] with r hr
  exact (R.N_eq_wallCap hr (θ := P r) (ξ := Q r) rfl).symm

end ODERootData

namespace UpperWallEndpointCert

variable {R : ODERootData} (E : UpperWallEndpointCert R) (W : UpperWallSpanCert)
  (C : UpperSectorCurvatureCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R)
include E W C S H T

theorem wall_comparison_of_cap {b e z : ℝ} (he : 0 < e) (heb : e < b) (hb : b ≤ 1.1)
    (hc : b - sin b = e + sin e)
    (hcap : ∀ θ ∈ Icc (-R.D) R.p, ∀ ξ ∈ Icc (-R.D) R.p,
      -θ - ξ ∈ Ioc R.L_star 1.1 → R.wallCap θ ξ ≤ 0)
    (hz : z ∈ Icc (-R.D) (R.D - (b - e))) :
    sin e / sin b * R.combinedG (-z - (b - e)) ≤ R.combinedJ z := by
  refine E.wall_comparison_of_trace W C S H T he heb hb hc ?_ hz
  intro hl θ hθ hξ
  have hL : b - e ∈ Ioc 0 1.1 := ⟨sub_pos.mpr heb, by linarith only [he, hb]⟩
  have hd : -θ - (-θ - (b - e)) = b - e := sub_sub_cancel _ _
  have hn := hcap θ hθ _ hξ (by rw [hd]; exact ⟨hl, hL.2⟩)
  obtain ⟨he', hb'⟩ := angle_recovery he heb (by linarith only [hb, pi_gt_three]) rfl
    (by linarith only [hc])
  rwa [R.wallCap_eq_trace hL hd, he', hb', sub_nonpos] at hn

end UpperWallEndpointCert

end DelaunayDirect
