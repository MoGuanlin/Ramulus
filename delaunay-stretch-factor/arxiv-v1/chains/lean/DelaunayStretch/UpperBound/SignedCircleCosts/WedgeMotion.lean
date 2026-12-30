module

public import DelaunayStretch.Shape.WedgeCurvature
public import DelaunayStretch.UpperBound.SignedCircleCosts.RailCurvature
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Filter Real Set
open scoped ContDiff Topology

variable {t₀ μ ν K k D S T p : ℝ} {f w H : ℝ → ℝ} {Z : ℝ → Pt}

def wedgeOpening (f : ℝ → ℝ) (t : ℝ) : ℝ := f (exp (-t))

theorem contDiffAt_wedgeOpening {n : ℕ∞ω} (hf : ContDiffAt ℝ n f (exp (-t₀))) :
    ContDiffAt ℝ n (wedgeOpening f) t₀ :=
  hf.comp t₀ (contDiffAt_id.neg.exp)

private theorem hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun u => exp (-u)) (-exp (-t)) t := by
  simpa using (hasDerivAt_id' t).neg.exp

theorem wedge_opening_variations (hf : ContDiffAt ℝ 2 f (exp (-t₀))) :
    let r := exp (-t₀)
    let J := deriv (wedgeOpening f)
    J t₀ = -r * deriv f r ∧ J t₀ + deriv J t₀ = r ^ 2 * deriv (deriv f) r := by
  have hx := hasDerivAt_exp_neg t₀
  have he : deriv (wedgeOpening f) =ᶠ[𝓝 t₀] fun t => -exp (-t) * deriv f (exp (-t)) := by
    filter_upwards [hx.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with t ht
    have hd := (ht.differentiableAt (by norm_num)).hasDerivAt.comp t (hasDerivAt_exp_neg t)
    exact hd.deriv.trans (mul_comm _ _)
  have hdf := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hJ := hx.neg.fun_mul (hdf.comp t₀ hx)
  refine ⟨he.eq_of_nhds, ?_⟩
  rw [he.eq_of_nhds, (hJ.congr_of_eventuallyEq he).deriv]
  simp only [Function.comp_apply, Pi.neg_apply]
  ring

def wedgeProjection (D S T t₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  -S + exp (t - t₀) * projectedRotation (D + S) T (w t - w t₀)

@[simp] theorem wedgeProjection_base (D S T t₀ : ℝ) (w : ℝ → ℝ) :
    wedgeProjection D S T t₀ w t₀ = D := by
  simp [wedgeProjection]

def wedgeTerminal (D z p t₀ : ℝ) (w : ℝ → ℝ) (t : ℝ) : Pt :=
  !₂[wedgeProjection D (sin p) (cos p - z) t₀ w t,
     wedgeProjection z (-cos p) (D + sin p) t₀ w t]

@[simp] theorem wedgeTerminal_base (D z p t₀ : ℝ) (w : ℝ → ℝ) :
    wedgeTerminal D z p t₀ w t₀ = !₂[D, z] := by
  simp [wedgeTerminal]

theorem contDiffAt_wedgeTerminal {n : ℕ∞ω} (hw : ContDiffAt ℝ n w t₀) (D z p : ℝ) :
    ContDiffAt ℝ n (wedgeTerminal D z p t₀ w) t₀ := by
  have hd (d s u : ℝ) : ContDiffAt ℝ n (wedgeProjection d s u t₀ w) t₀ := by
    have hθ := hw.sub (contDiffAt_const (c := w t₀))
    exact contDiffAt_const.add (((contDiffAt_id.sub contDiffAt_const).exp).mul
      ((contDiffAt_const.mul hθ.cos).add (contDiffAt_const.mul hθ.sin)))
  apply contDiffAt_euclidean.mpr
  intro i
  fin_cases i
  · exact hd D (sin p) (cos p - z)
  · exact hd z (-cos p) (D + sin p)

private theorem hasDerivAt_wedgeProjection {t : ℝ} (hw : DifferentiableAt ℝ w t)
    (D S T t₀ : ℝ) :
    HasDerivAt (wedgeProjection D S T t₀ w)
      (exp (t - t₀) * (projectedRotation (D + S) T (w t - w t₀) +
        projectedRotation T (-(D + S)) (w t - w t₀) * deriv w t)) t := by
  have hs := ((hasDerivAt_id' t).sub_const t₀).exp
  have hr := hasDerivAt_projectedRotation (hw.hasDerivAt.sub_const (w t₀)) (D + S) T
  refine ((hs.fun_mul hr).const_add (-S)).congr_deriv ?_
  simp only [mul_one, mul_add]

theorem wedge_projection_variations (hw : ContDiffAt ℝ 2 w t₀) (D S T : ℝ) :
    let F := wedgeProjection D S T t₀ w
    let J := deriv w t₀
    HasDerivAt F (D + S + J * T) t₀ ∧
    HasDerivAt (deriv F) ((1 - J ^ 2) * (D + S) + (2 * J + deriv (deriv w) t₀) * T) t₀ := by
  have hd := hw.differentiableAt (by norm_num)
  have hθ := hd.hasDerivAt.sub_const (w t₀)
  have hJ := (hw.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hs := ((hasDerivAt_id' t₀).sub_const t₀).exp
  have hr := hasDerivAt_projectedRotation hθ (D + S) T
  have hv := hasDerivAt_projectedRotation hθ T (-(D + S))
  constructor
  · simpa [mul_comm T] using hasDerivAt_wedgeProjection hd D S T t₀
  · refine ((hs.fun_mul (hr.fun_add (hv.fun_mul hJ))).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [sub_self, exp_zero, projectedRotation_zero]
      ring
    · filter_upwards [hw.eventually (by norm_num)] with t ht
      exact (hasDerivAt_wedgeProjection (ht.differentiableAt (by norm_num)) D S T t₀).deriv

theorem wedge_stationary_variations (hw : ContDiffAt ℝ 2 w t₀)
    (hH : H =ᶠ[𝓝 t₀] fun t => μ + exp t * K)
    (hD : (fun t => x (Z t)) =ᶠ[𝓝 t₀] wedgeProjection D S T t₀ w)
    (hstat : deriv (sideExcess k H Z) t₀ = 0) :
    let J := deriv w t₀
    k * deriv (deriv H) t₀ = k * deriv H t₀ ∧
    k * deriv H t₀ = D + S + J * T ∧
    deriv (deriv (sideExcess k H Z)) t₀ =
      -(J + deriv (deriv w) t₀) * T + J ^ 2 * (D + S) := by
  have hm (t : ℝ) := ((hasDerivAt_exp t).mul_const K).const_add μ
  have hh : deriv H =ᶠ[𝓝 t₀] fun t => exp t * K :=
    hH.deriv.trans (Eventually.of_forall fun t => (hm t).deriv)
  have he : sideExcess k H Z =ᶠ[𝓝 t₀] fun t =>
      k * (μ + exp t * K) - wedgeProjection D S T t₀ w t := by
    filter_upwards [hH, hD] with t ht hd
    exact congrArg₂ (· - ·) (congrArg (k * ·) ht) hd
  have hv : deriv (sideExcess k H Z) =ᶠ[𝓝 t₀] fun t =>
      k * (exp t * K) - deriv (wedgeProjection D S T t₀ w) t := by
    apply he.deriv.trans
    filter_upwards [hw.eventually (by norm_num)] with t ht
    have hd := hasDerivAt_wedgeProjection (ht.differentiableAt (by norm_num)) D S T t₀
    exact (((hm t).const_mul k).fun_sub hd.differentiableAt.hasDerivAt).deriv
  obtain ⟨hd, hdd⟩ := wedge_projection_variations hw D S T
  have h₁ := (sub_eq_zero.mp (hv.eq_of_nhds.symm.trans hstat)).trans hd.deriv
  have h₂ := (((hasDerivAt_exp t₀).mul_const K).const_mul k).fun_sub hdd
  rw [hh.deriv_eq, ((hasDerivAt_exp t₀).mul_const K).deriv, hh.eq_of_nhds]
  refine ⟨rfl, h₁, ?_⟩
  rw [hv.deriv_eq, h₂.deriv, h₁]
  ring

theorem wedge_side_curvature_of_nonneg (hμ : |μ| ≤ 1) (hν : |ν| ≤ 1)
    (h₃ : exp (-t₀) ≤ 3 / 2) (hw : f (exp (-t₀)) ∈ Ioo 0 (π / 2))
    (hf : ContDiffAt ℝ 2 f (exp (-t₀)))
    (he : ∀ᶠ r in 𝓝 (exp (-t₀)), WedgeCurvature.chord r (f r) = μ * r + ν)
    (hT : 0 < T) (hp : 0 ≤ D + sin p + 5 / 4 * T)
    (hH : H =ᶠ[𝓝 t₀] fun t => μ + exp t * K)
    (hD : (fun t => x (Z t)) =ᶠ[𝓝 t₀] wedgeProjection D (sin p) T t₀ (wedgeOpening f))
    (hstat : deriv (sideExcess k H Z) t₀ = 0) :
    let r := exp (-t₀)
    let v := deriv f r
    let Q := deriv (deriv (sideExcess k H Z)) t₀
    Q = r ^ 2 * ((-deriv (deriv f) r - 5 / 4 * v ^ 2) * T +
      v ^ 2 * (D + sin p + 5 / 4 * T)) ∧ 0 < Q := by
  have hc := WedgeCurvature.curvature hμ hν (exp_pos _) h₃ hw hf he
  obtain ⟨hJ, hJ'⟩ := wedge_opening_variations hf
  obtain ⟨_, _, hq⟩ := wedge_stationary_variations (contDiffAt_wedgeOpening hf) hH hD hstat
  intro r v Q
  have heq : Q = r ^ 2 * ((-deriv (deriv f) r - 5 / 4 * v ^ 2) * T +
      v ^ 2 * (D + sin p + 5 / 4 * T)) := by
    unfold Q v r
    rw [hq, hJ', hJ]
    ring
  rw [heq]
  exact ⟨rfl, mul_pos (sq_pos_of_pos (exp_pos _)) (add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr hc) hT) (mul_nonneg (sq_nonneg _) hp))⟩

theorem exists_wedge_motion_of_nonneg {y₀ w₀ z : ℝ}
    (hμ : |μ| ≤ 1) (hν : |ν| ≤ 1) (hy : 2 / 3 ≤ y₀) (hw : w₀ ∈ Ioo 0 (π / 2))
    (he : WedgeCurvature.chord (1 / y₀) w₀ = μ * (1 / y₀) + ν)
    (hz : z < cos p) (hp : 0 ≤ D + sin p + 5 / 4 * (cos p - z)) :
    let t₀ := log y₀
    ∃ w : ℝ → ℝ, w t₀ = w₀ ∧ ContDiffAt ℝ ω w t₀ ∧
      (∀ᶠ t in 𝓝 t₀, w t ∈ Ioo 0 (π / 2) ∧
        WedgeCurvature.chord (exp (-t)) (w t) = μ * exp (-t) + ν) ∧
      ∀ {k K : ℝ} {H : ℝ → ℝ} {Z : ℝ → Pt},
        H =ᶠ[𝓝 t₀] (fun t => μ + exp t * K) →
        (fun t => x (Z t)) =ᶠ[𝓝 t₀] (fun t => x (wedgeTerminal D z p t₀ w t)) →
        deriv (sideExcess k H Z) t₀ = 0 →
        0 < deriv (deriv (sideExcess k H Z)) t₀ := by
  intro t₀
  have hy₀ : 0 < y₀ := lt_of_lt_of_le (by norm_num) hy
  have hx : exp (-t₀) = 1 / y₀ := by rw [exp_neg, exp_log hy₀, one_div]
  have h₃ : exp (-t₀) ≤ 3 / 2 := by
    rw [hx, div_le_iff₀ hy₀]
    linarith only [hy]
  rw [← hx] at he
  obtain ⟨f, hbase, hf, hnear⟩ := WedgeCurvature.exists_branch (exp_pos _) hw he
  refine ⟨wedgeOpening f, hbase, contDiffAt_wedgeOpening hf,
    (hasDerivAt_exp_neg t₀).continuousAt.tendsto.eventually hnear, ?_⟩
  intro k K H Z hH hD hstat
  exact (wedge_side_curvature_of_nonneg hμ hν h₃ (hbase.symm ▸ hw) (hf.of_le (by simp))
    (hnear.mono fun _ h => h.2) (sub_pos.mpr hz) hp hH hD hstat).2

end DelaunayStretch.SignedCircleCosts
