module

public import DelaunayDirect.NumericInterface.UpperWallCapFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODE

def stepTube (a b lo hi : ℝ) : Set ℝ := Icc (lo - (b - a)) (hi + (b - a))

variable {a b lo hi x z : ℝ}

theorem closedBall_subset_stepTube (hx : x ∈ Icc lo hi) :
    Metric.closedBall x (b - a) ⊆ stepTube a b lo hi := by
  rw [Real.closedBall_eq_Icc]
  exact Icc_subset_Icc (sub_le_sub hx.1 le_rfl) (add_le_add hx.2 le_rfl)

section FirstExit

variable {V : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
  (hX : IsIntegralCurveOn X V (Icc a b)) (h₀ : X a ∈ Icc lo hi)
  (hv : ∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi, |V t w| < 1)
include hX h₀ hv

theorem flow_displacement_lt (hz : z ∈ Ioc a b) : |X z - X a| < z - a := by
  by_contra! hfar
  have hc : ContinuousOn (fun t => |X t - X a|) (Icc a z) :=
    ((hX.continuousOn.mono (Icc_subset_Icc_right hz.2)).sub continuousOn_const).abs
  have hcompact : IsCompact {t ∈ Icc a z | z - a ≤ |X t - X a|} :=
    (isCompact_Icc (a := a) (b := z)).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := z - a)))
      (fun _ ht => ht.1)
  obtain ⟨t, ⟨ht, hreach⟩, hfirst⟩ :=
    hcompact.exists_isLeast ⟨z, right_mem_Icc.mpr hz.1.le, hfar⟩
  have hat : a < t := by
    refine ht.1.lt_of_ne fun he => ?_
    rw [← he, sub_self, abs_zero] at hreach
    exact (sub_pos.mpr hz.1).not_ge hreach
  have hXt := hX.mono (Icc_subset_Icc_right (ht.2.trans hz.2))
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope X (fun r => V r (X r)) hat
    hXt.continuousOn (fun r hr =>
      (hXt r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
  have huz : u ∈ Icc a z := ⟨hu.1.le, hu.2.le.trans ht.2⟩
  have hnear : |X u - X a| < z - a :=
    lt_of_not_ge fun h => hu.2.not_ge (hfirst ⟨huz, h⟩)
  have huX : X u ∈ stepTube a b lo hi := by
    apply closedBall_subset_stepTube h₀
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hnear.le.trans (sub_le_sub hz.2 le_rfl)
  have hspeed := hv u (Icc_subset_Icc_right hz.2 huz) _ huX
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hat), div_lt_one (sub_pos.mpr hat)] at hspeed
  exact hreach.not_gt (hspeed.trans_le (sub_le_sub ht.2 le_rfl))

theorem flow_mapsTo_stepTube : MapsTo X (Icc a b) (stepTube a b lo hi) := by
  intro z hz
  apply closedBall_subset_stepTube h₀
  rw [Metric.mem_closedBall, Real.dist_eq]
  refine le_trans ?_ (sub_le_sub hz.2 (le_refl a))
  rcases hz.1.eq_or_lt with he | hlt
  · rw [← he, sub_self, sub_self, abs_zero]
  · exact (flow_displacement_lt hX h₀ hv ⟨hlt, hz.2⟩).le

end FirstExit

variable {U m M : ℝ}

theorem lipschitzOnWith_G {l u : ℝ} (hd : ∀ w ∈ Icc l u, denom U z w ≠ 0)
    (hb : ∀ w ∈ Icc l u, Gw U z w ∈ Icc m M) :
    LipschitzOnWith (max |m| |M|).toNNReal (G U z) (Icc l u) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  obtain ⟨w, hw, he⟩ := exists_G_sub_eq hd hx hy
  obtain ⟨hm, hM⟩ := hb w ((convex_Icc _ _).segment_subset hy hx hw)
  rw [Real.dist_eq, Real.dist_eq, he, abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_le_max_abs_abs hm hM).trans (Real.le_coe_toNNReal _)) (abs_nonneg _)

theorem continuousOn_G_phase (hd : ∀ t ∈ Icc a b, denom U t x ≠ 0) :
    ContinuousOn (fun t => G U t x) (Icc a b) := by
  unfold G
  refine ContinuousOn.div ?_ ?_ hd
  · fun_prop
  · unfold denom
    fun_prop

variable (hv : ∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi, |G U t w| < 1)
  (hd : ∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi, denom U t w ≠ 0)
  (hb : ∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi, Gw U t w ∈ Icc m M)
include hv hd hb

theorem exists_flow_on_step (hab : a ≤ b) (hx : x ∈ Icc lo hi) :
    ∃ X : ℝ → ℝ, X a = x ∧ IsIntegralCurveOn X (G U) (Icc a b) ∧
      MapsTo X (Icc a b) (stepTube a b lo hi) := by
  let h : NNReal := ⟨b - a, sub_nonneg.mpr hab⟩
  have hs : Metric.closedBall x h ⊆ stepTube a b lo hi := closedBall_subset_stepTube hx
  have hp : IsPicardLindelof (G U) (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) x h 0 1
      (max |m| |M|).toNNReal := by
    refine ⟨fun t ht => (lipschitzOnWith_G (hd t ht) (hb t ht)).mono hs,
      fun w hw => continuousOn_G_phase (fun t ht => hd t ht w (hs hw)), ?_, ?_⟩
    · intro t ht w hw
      rw [Real.norm_eq_abs, NNReal.coe_one]
      exact (hv t ht w (hs hw)).le
    · simp only [NNReal.coe_one, NNReal.coe_zero, sub_self, max_eq_left (sub_nonneg.mpr hab),
        one_mul, sub_zero]
      exact le_rfl
  obtain ⟨X, he, hX⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨X, he, hX, flow_mapsTo_stepTube hX (he.symm ▸ hx) hv⟩

theorem exists_midpoint_flow (hab : a ≤ b) (hlo : lo ≤ hi) :
    ∃ Y : ℝ → ℝ, Y a = (lo + hi) / 2 ∧ IsIntegralCurveOn Y (G U) (Icc a b) ∧
      MapsTo Y (Icc a b) (stepTube a b lo hi) :=
  exists_flow_on_step hv hd hb hab (by constructor <;> linarith only [hlo])

end ODE

namespace ODERootData

variable (R : ODERootData) {a b lo hi m M : ℝ}
  (hs : Icc a b ⊆ Icc (-R.D) R.p) (h₀ : R.sigma a ∈ Icc lo hi)
  (hv : ∀ t ∈ Icc a b, ∀ w ∈ ODE.stepTube a b lo hi, |ODE.G R.U_star t w| < 1)
include hs h₀ hv

theorem sigma_mapsTo_stepTube : MapsTo R.sigma (Icc a b) (ODE.stepTube a b lo hi) :=
  ODE.flow_mapsTo_stepTube (R.isIntegralCurveOn_sigma.mono hs) h₀ hv

variable (hd : ∀ t ∈ Icc a b, ∀ w ∈ ODE.stepTube a b lo hi, ODE.denom R.U_star t w ≠ 0)
  (hb : ∀ t ∈ Icc a b, ∀ w ∈ ODE.stepTube a b lo hi, ODE.Gw R.U_star t w ∈ Icc m M)
include hd hb

theorem sigma_mem_of_midpoint_enclosure {δ v₁ v₂ : ℝ} (hδ : δ ∈ Icc 0 (b - a))
    (hencl : ∀ Y : ℝ → ℝ, Y a = (lo + hi) / 2 → IsIntegralCurveOn Y (ODE.G R.U_star) (Icc a b) →
      MapsTo Y (Icc a b) (ODE.stepTube a b lo hi) → Y (a + δ) ∈ Icc v₁ v₂) :
    R.sigma (a + δ) ∈ Icc (v₁ - exp (M * δ) * ((hi - lo) / 2))
      (v₂ + exp (M * δ) * ((hi - lo) / 2)) := by
  have hab := sub_nonneg.mp (hδ.1.trans hδ.2)
  obtain ⟨Y, hmid, hY, hy⟩ := ODE.exists_midpoint_flow hv hd hb hab (h₀.1.trans h₀.2)
  exact R.sigma_mem_of_midpoint hs hY (R.sigma_mapsTo_stepTube hs h₀ hv) hy hd hb
    h₀ hmid hδ (hencl Y hmid hY hy)

end ODERootData

end DelaunayDirect
