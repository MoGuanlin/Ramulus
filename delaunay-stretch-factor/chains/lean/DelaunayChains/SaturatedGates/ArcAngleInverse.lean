module

public import DelaunayChains.SaturatedGates.ArcAngleBound
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates.ArcTriangle
open Filter Topology
open scoped ContDiff Real

variable (A : ArcTriangle)

def angleArcInverse : ℝ → ℝ :=
  (A.hasStrictDerivAt_angleArc A.ω_mem).localInverse _ _ _ A.angleArc_deriv_pos.ne'

@[simp] theorem angleArcInverse_initial : A.angleArcInverse (A.angleArc A.ω) = A.ω :=
  ((A.hasStrictDerivAt_angleArc A.ω_mem).eventually_left_inverse
    A.angleArc_deriv_pos.ne').self_of_nhds

theorem tendsto_angleArcInverse :
    Tendsto A.angleArcInverse (𝓝 (A.angleArc A.ω)) (𝓝 A.ω) := by
  have hc : ContinuousAt A.angleArcInverse (A.angleArc A.ω) :=
    ((A.hasStrictDerivAt_angleArc A.ω_mem).to_localInverse
      A.angleArc_deriv_pos.ne').hasDerivAt.continuousAt
  simpa only [A.angleArcInverse_initial] using hc.tendsto

theorem eventually_angleArcInverse_regular :
    ∀ᶠ y in 𝓝 (A.angleArc A.ω), ContDiffAt ℝ ∞ A.angleArcInverse y ∧
      HasDerivAt A.angleArcInverse (deriv A.angleArc (A.angleArcInverse y))⁻¹ y := by
  have hf := (A.hasStrictDerivAt_angleArc A.ω_mem).hasStrictFDerivAt_equiv
    A.angleArc_deriv_pos.ne'
  let e := hf.toOpenPartialHomeomorph A.angleArc
  have ht : e.target ∈ 𝓝 (A.angleArc A.ω) :=
    e.open_target.mem_nhds hf.image_mem_toOpenPartialHomeomorph_target
  filter_upwards [ht, A.tendsto_angleArcInverse (Ioo_mem_nhds A.ω_mem.1 A.ω_mem.2)] with y hy hθ
  let B : ArcTriangle := { A with «ω» := A.angleArcInverse y, ω_mem := hθ }
  have hp : 0 < deriv A.angleArc (A.angleArcInverse y) := B.angleArc_deriv_pos
  have hd := (A.hasStrictDerivAt_angleArc hθ).hasDerivAt
  exact ⟨e.contDiffAt_symm_deriv hp.ne' hy hd (A.contDiffAt_angleArc hθ),
    e.hasDerivAt_symm hy hp.ne' hd⟩

def angleIncrement (t : ℝ) : ℝ := A.angleArcInverse (A.angleArc A.ω + t) - A.ω

@[simp] theorem angleIncrement_zero : A.angleIncrement 0 = 0 := by
  rw [angleIncrement, add_zero, A.angleArcInverse_initial, sub_self]

theorem add_angleIncrement (t : ℝ) :
    A.ω + A.angleIncrement t = A.angleArcInverse (A.angleArc A.ω + t) := by
  rw [angleIncrement, add_sub_cancel]

private theorem tendsto_length_add :
    Tendsto (fun t => A.angleArc A.ω + t) (𝓝 0) (𝓝 (A.angleArc A.ω)) := by
  simpa only [id_eq, add_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (A.angleArc A.ω)

theorem tendsto_angleIncrement : Tendsto A.angleIncrement (𝓝 0) (𝓝 0) := by
  simpa only [sub_self] using! (A.tendsto_angleArcInverse.comp A.tendsto_length_add).sub_const A.ω

theorem eventually_angleIncrement_mem :
    ∀ᶠ t in 𝓝 0, A.ω + A.angleIncrement t ∈ Set.Ioo 0 π := by
  simp only [A.add_angleIncrement]
  exact (A.tendsto_angleArcInverse.comp A.tendsto_length_add) (Ioo_mem_nhds A.ω_mem.1 A.ω_mem.2)

theorem eventually_angleArc_add_increment :
    ∀ᶠ t in 𝓝 0, A.angleArc (A.ω + A.angleIncrement t) = A.angleArc A.ω + t := by
  simp only [A.add_angleIncrement]
  exact A.tendsto_length_add.eventually
    ((A.hasStrictDerivAt_angleArc A.ω_mem).eventually_right_inverse A.angleArc_deriv_pos.ne')

theorem eventually_contDiffAt_angleIncrement :
    ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ A.angleIncrement t := by
  filter_upwards [A.tendsto_length_add.eventually A.eventually_angleArcInverse_regular]
    with t ⟨hc, _⟩
  have ht : ContDiffAt ℝ ∞ (fun s => A.angleArc A.ω + s) t :=
    contDiffAt_const.add contDiffAt_id
  exact (hc.fun_comp t ht).sub contDiffAt_const

theorem eventually_hasDerivAt_angleIncrement :
    ∀ᶠ t in 𝓝 0, HasDerivAt A.angleIncrement (deriv A.angleArc (A.ω + A.angleIncrement t))⁻¹ t := by
  filter_upwards [A.tendsto_length_add.eventually A.eventually_angleArcInverse_regular]
    with t ⟨_, hd⟩
  rw [A.add_angleIncrement]
  have ht := (hasDerivAt_id' t).const_add (A.angleArc A.ω)
  simpa only [mul_one] using! (hd.comp t ht).sub_const A.ω

def k : ℝ := 1 / deriv A.angleArc A.ω

theorem k_pos : 0 < A.k := one_div_pos.mpr A.angleArc_deriv_pos

theorem angleIncrement_derivatives :
    HasDerivAt A.angleIncrement A.k 0 ∧
      HasDerivAt (deriv A.angleIncrement) (-A.Λ * A.k ^ 2) 0 := by
  have h₁ : HasDerivAt A.angleIncrement A.k 0 := by
    simpa only [A.angleIncrement_zero, add_zero, k, one_div] using
      A.eventually_hasDerivAt_angleIncrement.self_of_nhds
  refine ⟨h₁, ?_⟩
  have he : deriv A.angleIncrement =ᶠ[𝓝 0] fun t =>
      (deriv A.angleArc (A.ω + A.angleIncrement t))⁻¹ :=
    A.eventually_hasDerivAt_angleIncrement.mono fun _ ht => ht.deriv
  have h₀ : A.ω = A.ω + A.angleIncrement 0 := by rw [A.angleIncrement_zero, add_zero]
  have h₂ := A.angleArc_derivatives.2.differentiableAt.hasDerivAt
  have hd := h₂.comp_of_eq 0 (h₁.const_add A.ω) h₀
  have hn : deriv A.angleArc (A.ω + A.angleIncrement 0) ≠ 0 := by
    rw [← h₀]
    exact A.angleArc_deriv_pos.ne'
  refine ((hd.inv hn).congr_of_eventuallyEq he).congr_deriv ?_
  rw [Function.comp_apply, ← h₀, Λ, k]
  field_simp [A.angleArc_deriv_pos.ne']

end DelaunayChains.SaturatedGates.ArcTriangle
