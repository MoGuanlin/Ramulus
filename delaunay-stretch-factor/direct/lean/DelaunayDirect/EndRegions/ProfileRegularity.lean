import DelaunayDirect.EndRegions.ProfileMinimum
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Filter Real Set Topology
open scoped ContDiff

variable {v a b p c r : ℝ}

private lemma smooth_local_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E × ℝ → ℝ} {u : E} {d : ℝ}
    (hf : ContDiffAt ℝ ∞ f (u, p)) (hz : f (u, p) = 0)
    (hd : HasDerivAt (fun q => f (u, q)) d p) (hne : d ≠ 0) :
    ∃ g : E → ℝ, ContDiffAt ℝ ∞ g u ∧ g u = p ∧ ∀ᶠ x in 𝓝 u, f (x, g x) = 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hinv : (fderiv ℝ f (u, p) ∘L .inr ℝ E ℝ).IsInvertible := by
    have h := (hf.differentiableAt hn).hasFDerivAt.comp p (hasFDerivAt_prodMk_right u p)
    rw [h.unique hd.hasFDerivAt]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := .toSpanSingleton ℝ d⁻¹)
    · ext
      simp [hne]
    · ext
      simp [hne]
  refine ⟨hf.implicitFunction hn hinv, hf.contDiffAt_implicitFunction hn hinv,
    hf.implicitFunction_apply_self hn hinv, ?_⟩
  filter_upwards [hf.eventually_apply_implicitFunction hn hinv] with x hx using hx.trans hz

theorem profileP_contDiffAt (a : ℝ) (hv : 0 < v) (hb : 1 < b) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => profileP x.1 x.2.1 x.2.2) (v, a, b) := by
  let p := profileP v a b
  let f := fun x : (ℝ × ℝ × ℝ) × ℝ => profileHp x.1.1 x.1.2.1 x.1.2.2 x.2
  have hp : p ∈ Ioo (0 : ℝ) 1 := (profileP_spec a hv hb).1
  have hf : ContDiffAt ℝ ∞ f ((v, a, b), p) := by
    have h₀ := hp.1.ne'
    have h₁ := (profile_denom_pos hp).ne'
    unfold f profileHp
    fun_prop (disch := simp [h₀, h₁])
  obtain ⟨g, hg, he, hz⟩ := smooth_local_root hf (profileP_stationary a hv hb)
    (profileHp_hasDerivAt v a b hp) (profileHpp_pos hv hb hp).ne'
  have hmem : ∀ᶠ x in 𝓝 (v, a, b), g x ∈ Ioo (0 : ℝ) 1 :=
    hg.continuousAt (isOpen_Ioo.mem_nhds (he.symm ▸ hp))
  apply hg.congr_of_eventuallyEq
  filter_upwards [hz, hmem, continuousAt_fst (Ioi_mem_nhds hv),
    continuousAt_snd.snd (Ioi_mem_nhds hb)] with x hx hx' hv' hb'
  exact ((profileHp_eq_zero_iff hv' hb' hx').mp hx).symm

def odeP (c r v : ℝ) := profileP v (c * cos r) (c * sin r)

def odeAngle (c r v : ℝ) := 2 * arctan (odeP c r v)

lemma odeP_mem (hv : 0 < v) (hb : 1 < c * sin r) : odeP c r v ∈ Ioo (0 : ℝ) 1 :=
  (profileP_spec (c * cos r) hv hb).1

theorem odeAngle_spec (hv : 0 < v) (hb : 1 < c * sin r) :
    odeAngle c r v ∈ Ioo 0 P_pi2 ∧ IsMinOn (odeObj c r v) (Ioo 0 P_pi2) (odeAngle c r v) := by
  have hj := two_mul_arctan_mem (odeP_mem hv hb)
  refine ⟨hj, (odeObj_isMinOn_iff c r v hj).mpr ?_⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero, tan_arctan]
  exact (profileP_spec (c * cos r) hv hb).2

lemma odeP_contDiffAt (hv : 0 < v) (hb : 1 < c * sin r) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => odeP x.1 x.2.1 x.2.2) (c, r, v) := by
  let f := fun x : ℝ × ℝ × ℝ => (x.2.2, x.1 * cos x.2.1, x.1 * sin x.2.1)
  have hf : ContDiffAt ℝ ∞ f (c, r, v) := by unfold f; fun_prop
  exact (profileP_contDiffAt (c * cos r) hv hb).comp (f := f) (c, r, v) hf

theorem odeAngle_contDiffAt (hv : 0 < v) (hb : 1 < c * sin r) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => odeAngle x.1 x.2.1 x.2.2) (c, r, v) :=
  contDiffAt_const.mul (odeP_contDiffAt hv hb).arctan

theorem odeRHS_contDiffAt (hv : 0 < v) (hb : 1 < c * sin r) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => odeRHS x.1 x.2.1 x.2.2) (c, r, v) := by
  have hp := odeP_mem hv hb
  have h₀ := hp.1.ne'
  have h₁ := (profile_denom_pos hp).ne'
  have hd := odeP_contDiffAt hv hb
  have h : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ =>
      profileH x.2.2 (x.1 * cos x.2.1) (x.1 * sin x.2.1) (odeP x.1 x.2.1 x.2.2)) (c, r, v) := by
    unfold profileH
    fun_prop (disch := simp [h₀, h₁])
  have hs : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.1 * sin x.2.1) (c, r, v) := by fun_prop
  apply h.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.snd (Ioi_mem_nhds hv), hs (Ioi_mem_nhds hb)]
    with x hv' hb' using odeRHS_eq_profileH hv' hb'

end DelaunayDirect.EndRegions
