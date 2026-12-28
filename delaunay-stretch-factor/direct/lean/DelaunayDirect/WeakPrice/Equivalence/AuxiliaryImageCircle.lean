module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryFractionalLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace TwoPin

def inverseScale (α β v : ℂ) : ℂ := (1 + invParam v) * (β - α)

def circleForm (α β c : ℂ) (ρ : ℝ) (v y : ℂ) : ℝ :=
  let D := denom α β (invParam v) y
  ‖inverseScale α β v * (y - α) - (c - α) * D‖ ^ 2 - ρ ^ 2 * ‖D‖ ^ 2

def circleLead (α β c v : ℂ) : ℝ :=
  let q := inverseScale α β v
  ‖q‖ ^ 2 - 2 * (q * conj ((c - α) * invParam v)).re

def imageCenter (α β c v : ℂ) : ℂ :=
  α + (circleLead α β c v)⁻¹ • (conj (inverseScale α β v) * ((β - α) * (c - α)))

def imageRadius (α β c v : ℂ) : ℝ := dist α (imageCenter α β c v)

variable {α β c v y : ℂ} {ρ : ℝ}

theorem circleForm_eq_mul (hd : denom α β (invParam v) y ≠ 0) (c : ℂ) (ρ : ℝ) :
    circleForm α β c ρ v y =
      (dist (move α β (invParam v) y) c ^ 2 - ρ ^ 2) * ‖denom α β (invParam v) y‖ ^ 2 := by
  have hm : (move α β (invParam v) y - c) * denom α β (invParam v) y =
      inverseScale α β v * (y - α) - (c - α) * denom α β (invParam v) y := by
    rw [← sub_sub_sub_cancel_right _ _ α, sub_mul, move_sub_left hd, div_mul_cancel₀ _ hd]
    rfl
  rw [dist_eq_norm, sub_mul, ← mul_pow, ← norm_mul, hm]
  rfl

private theorem expand_form (q d w a x : ℂ) :
    ‖q * x - a * (d + w * x)‖ ^ 2 - ‖a‖ ^ 2 * ‖d + w * x‖ ^ 2 =
      (‖q‖ ^ 2 - 2 * (q * conj (a * w)).re) * ‖x‖ ^ 2 -
        2 * inner ℝ (conj q * (d * a)) x := by
  have cross : q * x * conj (a * (d + w * x)) =
      x * conj (conj q * (d * a)) + ‖x‖ ^ 2 • (q * conj (a * w)) := by
    rw [Complex.real_smul, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_mul, map_add, starRingEnd_self_apply]
    ring
  rw [norm_sub_sq_real, real_inner_comm _ (q * x), Complex.inner, cross, Complex.add_re,
    Complex.smul_re, smul_eq_mul, Complex.inner, norm_mul q, norm_mul a]
  ring

theorem circleForm_expand (ha : dist α c = ρ) (β v y : ℂ) :
    circleForm α β c ρ v y = circleLead α β c v * ‖y - α‖ ^ 2 -
      2 * inner ℝ (conj (inverseScale α β v) * ((β - α) * (c - α))) (y - α) := by
  rw [← ha, dist_comm, dist_eq_norm]
  exact expand_form (inverseScale α β v) (β - α) (invParam v) (c - α) (y - α)

private theorem complete_square {L : ℝ} (hL : L ≠ 0) (α y K : ℂ) :
    L * ‖y - α‖ ^ 2 - 2 * inner ℝ K (y - α) =
      L * (dist y (α + L⁻¹ • K) ^ 2 - dist α (α + L⁻¹ • K) ^ 2) := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub, sub_add_cancel_left, norm_neg,
    norm_sub_sq_real (y - α), real_inner_comm (L⁻¹ • K), real_inner_smul_left]
  field_simp
  ring

theorem circleForm_eq_power (ha : dist α c = ρ) (hL : circleLead α β c v ≠ 0) (y : ℂ) :
    circleForm α β c ρ v y = circleLead α β c v *
      (dist y (imageCenter α β c v) ^ 2 - imageRadius α β c v ^ 2) := by
  rw [circleForm_expand ha]
  exact complete_square hL α y _

@[simp] theorem inverseScale_zero (α β : ℂ) : inverseScale α β 0 = β - α := by
  simp [inverseScale]

@[simp] theorem circleLead_zero (α β c : ℂ) : circleLead α β c 0 = ‖β - α‖ ^ 2 := by
  simp [circleLead]

theorem imageCenter_zero (h : α ≠ β) (c : ℂ) : imageCenter α β c 0 = c := by
  have hd := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm))
  rw [imageCenter, circleLead_zero, inverseScale_zero, ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.real_smul, inv_smul_smul₀ hd, add_sub_cancel]

theorem tendsto_circleLead (α β c : ℂ) :
    Tendsto (circleLead α β c) (𝓝 0) (𝓝 (‖β - α‖ ^ 2)) := by
  have hw := (analyticAt_invParam (by simp : (0 : ℂ) ≠ -1)).continuousAt
  rw [← circleLead_zero]
  change ContinuousAt (circleLead α β c) 0
  unfold circleLead inverseScale
  fun_prop

theorem eventually_circleLead_pos (h : α ≠ β) (c : ℂ) :
    ∀ᶠ v in 𝓝 (0 : ℂ), 0 < circleLead α β c v :=
  (tendsto_circleLead α β c).eventually
    (lt_mem_nhds (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)) 2))

theorem tendsto_imageCenter (h : α ≠ β) (c : ℂ) :
    Tendsto (imageCenter α β c) (𝓝 0) (𝓝 c) := by
  have hw := (analyticAt_invParam (by simp : (0 : ℂ) ≠ -1)).continuousAt
  have hL : ContinuousAt (circleLead α β c) 0 := by
    simpa only [ContinuousAt, circleLead_zero] using tendsto_circleLead α β c
  have h₀ := (eventually_circleLead_pos h c).self_of_nhds.ne'
  suffices hc : ContinuousAt (imageCenter α β c) 0 by
    simpa only [imageCenter_zero h] using hc.tendsto
  unfold imageCenter inverseScale
  fun_prop (disch := exact h₀)

theorem tendsto_imageRadius (h : α ≠ β) (ha : dist α c = ρ) :
    Tendsto (imageRadius α β c) (𝓝 0) (𝓝 ρ) := by
  rw [← ha]
  exact tendsto_const_nhds.dist (tendsto_imageCenter h c)

theorem circleForm_eq_zero_iff (h : α ≠ β) (hv : v ≠ -1) (hρ : 0 ≤ ρ) (c y : ℂ) :
    circleForm α β c ρ v y = 0 ↔
      denom α β (invParam v) y ≠ 0 ∧ move α β (invParam v) y ∈ sphere c ρ := by
  by_cases hd : denom α β (invParam v) y = 0
  · have hy : y ≠ α := by
      intro he
      exact sub_ne_zero.mpr h.symm (by simpa [he] using hd)
    have hq : inverseScale α β v ≠ 0 :=
      mul_ne_zero (one_add_ne_zero (invParam_ne_neg_one hv)) (sub_ne_zero.mpr h.symm)
    simp [circleForm, hd, hq, sub_ne_zero.mpr hy]
  · rw [circleForm_eq_mul hd, mul_eq_zero, or_iff_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)),
      sub_eq_zero, sq_eq_sq₀ dist_nonneg hρ, and_iff_right hd, mem_sphere]

theorem mem_imageCircle_iff (h : α ≠ β) (hv : v ≠ -1) (ha : dist α c = ρ)
    (hL : circleLead α β c v ≠ 0) (y : ℂ) :
    y ∈ sphere (imageCenter α β c v) (imageRadius α β c v) ↔
      denom α β (invParam v) y ≠ 0 ∧ move α β (invParam v) y ∈ sphere c ρ := by
  have hr : 0 ≤ imageRadius α β c v := dist_nonneg
  rw [← circleForm_eq_zero_iff h hv (dist_nonneg.trans_eq ha), circleForm_eq_power ha hL,
    mul_eq_zero, or_iff_right hL, sub_eq_zero, sq_eq_sq₀ dist_nonneg hr, mem_sphere]

theorem bijOn_move_sphere (h : α ≠ β) (hv : v ≠ -1) (ha : dist α c = ρ)
    (hL : circleLead α β c v ≠ 0) (hd : ∀ z ∈ sphere c ρ, denom α β v z ≠ 0) :
    BijOn (move α β v) (sphere c ρ) (sphere (imageCenter α β c v) (imageRadius α β c v)) := by
  refine ⟨?_, (bijOn_move h hv).injOn.mono (fun z hz => hd z hz), ?_⟩
  · intro z hz
    rw [mem_imageCircle_iff h hv ha hL]
    exact ⟨denom_invParam_move_ne_zero h hv (hd z hz), by rwa [move_invParam_move h hv (hd z hz)]⟩
  · intro y hy
    obtain ⟨hd', hz⟩ := (mem_imageCircle_iff h hv ha hL y).mp hy
    exact ⟨_, hz, (invOn_move h hv).2 hd'⟩

theorem eventually_imageCircle (h : α ≠ β) (ha : dist α c = ρ) (hρ : 0 < ρ) :
    ∀ᶠ v in 𝓝 (0 : ℂ), 0 < imageRadius α β c v ∧
      BijOn (move α β v) (sphere c ρ) (sphere (imageCenter α β c v) (imageRadius α β c v)) := by
  filter_upwards [eventually_ne_nhds (by simp : (0 : ℂ) ≠ -1),
    eventually_denom_ne_zero h (isCompact_sphere c ρ), eventually_circleLead_pos h c,
    (tendsto_imageRadius h ha).eventually (lt_mem_nhds hρ)] with v hv hd hL hr
  exact ⟨hr, bijOn_move_sphere h hv ha hL.ne' hd⟩

end TwoPin

namespace AuxiliaryCell

open TwoPin

variable {a b : Option Separator} (C : AuxiliaryCell a b)

theorem eventually_imageCircle {i j : C.Vertex} (hij : i ≠ j) :
    ∀ᶠ v in 𝓝 (0 : ℂ), 0 < imageRadius (C.vertex i) (C.vertex j) C.center v ∧
      Function.Injective (move (C.vertex i) (C.vertex j) v ∘ C.vertex) ∧
      ∀ k, dist (move (C.vertex i) (C.vertex j) v (C.vertex k))
        (imageCenter (C.vertex i) (C.vertex j) C.center v) =
          imageRadius (C.vertex i) (C.vertex j) C.center v := by
  filter_upwards [C.eventually_twoPin hij,
    TwoPin.eventually_imageCircle (C.vertex_injective.ne hij) (C.dist_vertex_center i)
      C.radius_pos] with v hp hc
  exact ⟨hc.1, hp.2.2, fun k =>
    mem_sphere.mp (hc.2.mapsTo (mem_sphere.mpr (C.dist_vertex_center k)))⟩

end AuxiliaryCell

end DelaunayDirect.SaturatedPrice
