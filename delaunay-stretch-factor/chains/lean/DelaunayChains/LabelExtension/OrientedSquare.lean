module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Set Filter Metric
open scoped Gradient Topology InnerProductSpace

structure OrientedSquare where
  center : Pt
  frame : Pt ≃ₗᵢ[ℝ] Pt
  radius : ℝ
  pos : 0 < radius

namespace OrientedSquare

variable (e : Pt ≃ₗᵢ[ℝ] Pt) (B : OrientedSquare)

def axis (i : Fin 2) : Pt := e.symm (EuclideanSpace.single i 1)

def direction : Option (Fin 2) → Pt
  | some i => axis e i
  | none => (Real.sqrt 2)⁻¹ • (axis e 0 - axis e 1)

def chart : Pt ≃L[ℝ] (Fin 2 → ℝ) :=
  e.toContinuousLinearEquiv.trans (EuclideanSpace.equiv _ _)

def region := chart B.frame ⁻¹' ball (chart B.frame B.center) B.radius

theorem isOpen_region : IsOpen B.region := isOpen_ball.preimage (chart B.frame).continuous

theorem closure_region :
    closure B.region = chart B.frame ⁻¹' closedBall (chart B.frame B.center) B.radius := by
  rw [region, ← (chart B.frame).isOpenMap.preimage_closure_eq_closure_preimage
    (chart B.frame).continuous, closure_ball _ B.pos.ne']

def side (i : Fin 2) (s : Bool) : Set Pt :=
  {p ∈ closure B.region | B.frame p i - B.frame B.center i = if s then B.radius else -B.radius}

theorem mem_side {p : Pt} (hp : p ∈ closure B.region) (hn : p ∉ B.region) :
    ∃ i s, p ∈ B.side i s := by
  have hc := hp
  rw [closure_region, mem_preimage, mem_closedBall] at hc
  obtain ⟨i, hi⟩ := ((dist_pi_eq_iff B.pos).mp (hc.antisymm (le_of_not_gt hn))).1
  rw [Real.dist_eq, abs_eq B.pos.le] at hi
  exact hi.elim (fun h => ⟨i, true, hp, h⟩) (fun h => ⟨i, false, hp, h⟩)

variable {Ω : Set Pt} {F : Pt → ℝ}

structure Adapted (F : Pt → ℝ) (Ω : Set Pt) : Prop where
  component : ∀ i, fderiv ℝ F B.center (axis B.frame i) = ‖∇ F B.center‖ / Real.sqrt 2
  bounds : ∀ p ∈ closure B.region, p ∈ Ω ∧ ∀ d, ‖fderiv ℝ F p (direction B.frame d)‖ < 1

theorem exists_frame (g : Pt) :
    ∃ e : Pt ≃ₗᵢ[ℝ] Pt, ∀ i, ⟪g, axis e i⟫_ℝ = ‖g‖ / Real.sqrt 2 := by
  let v : Pt := WithLp.toLp 2 fun _ => ‖g‖ / Real.sqrt 2
  have hn : ‖g‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq v]
    simp only [Fin.sum_univ_two, v, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  let e := (ℝ ∙ (g - v))ᗮ.reflection
  have he : e g = v := Submodule.reflection_sub hn
  refine ⟨e, fun i => ?_⟩
  rw [← e.inner_map_map, he, axis, e.apply_symm_apply, EuclideanSpace.inner_single_right]
  simp [v]

theorem exists_adapted (ho : IsOpen Ω) (hf : ContDiffOn ℝ 1 F Ω) {p : Pt}
    (hp : p ∈ Ω) (hg : ‖∇ F p‖ < Real.sqrt 2) :
    ∃ B : OrientedSquare, B.center = p ∧ p ∈ B.region ∧ B.Adapted F Ω := by
  obtain ⟨e, he⟩ := exists_frame (∇ F p)
  simp_rw [inner_gradient_left] at he
  have hd : ∀ d, ‖fderiv ℝ F p (direction e d)‖ < 1 := by
    rintro (_ | i)
    · simp [direction, he]
    · rw [direction, he, Real.norm_of_nonneg (by positivity)]
      exact (div_lt_one (by positivity)).mpr hg
  let V := {q ∈ Ω | ∀ d, ‖fderiv ℝ F q (direction e d)‖ < 1}
  have hc := (hf.contDiffAt (ho.mem_nhds hp)).continuousAt_fderiv (by simp)
  have hV : V ∈ 𝓝 p := inter_mem (ho.mem_nhds hp) (eventually_all.mpr fun d =>
    (hc.clm_apply continuousAt_const).norm.eventually_lt continuousAt_const (hd d))
  have hW : (chart e).symm ⁻¹' V ∈ 𝓝 (chart e p) :=
    (chart e).symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp hW
  refine ⟨⟨p, e, r, hr⟩, rfl, mem_ball_self hr, he, fun q hq => ?_⟩
  rw [closure_region] at hq
  have h : (chart e).symm (chart e q) ∈ V := hs hq
  rwa [ContinuousLinearEquiv.symm_apply_apply] at h

private theorem parallel {p q : Pt} {i : Fin 2} (h : e p i = e q i) :
    p - q = (e (p - q) i.rev) • axis e i.rev := by
  apply e.injective
  rw [axis, map_smul, e.apply_symm_apply]
  ext j
  fin_cases i <;> fin_cases j <;> simp_all [Fin.rev]

theorem lipschitzOnWith_side (ho : IsOpen Ω) (hf : ContDiffOn ℝ 1 F Ω)
    (hb : B.Adapted F Ω) (i : Fin 2) (s : Bool) : LipschitzOnWith 1 F (B.side i s) := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun p hp q hq => ?_
  have cv : Convex ℝ (closure B.region) := by
    rw [closure_region]
    exact (convex_closedBall _ _).linear_preimage (chart B.frame).toLinearMap
  let g := (AffineMap.lineMap q p : ℝ → Pt)
  have hm : MapsTo g (Icc 0 1) (closure B.region) := cv.mapsTo_lineMap hq.1 hp.1
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (F ∘ g)
      (fderiv ℝ F (g t) (p - q)) (Icc 0 1) t := fun t ht =>
    ((hf.contDiffAt (ho.mem_nhds (hb.bounds _ (hm ht)).1)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap
  have hl : ∀ t ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ F (g t) (p - q)‖ ≤ ‖p - q‖ := by
    intro t ht
    have h := (hb.bounds _ (hm (Ico_subset_Icc_self ht))).2 (some i.rev)
    rw [parallel B.frame (sub_left_inj.mp (hp.2.trans hq.2.symm)), map_smul,
      norm_smul, norm_smul, axis, LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]
    exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
  simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hd hl

end OrientedSquare
end DelaunayChains.LabelExtension
