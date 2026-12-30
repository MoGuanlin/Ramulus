module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Equiv

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Set

structure CurveMotionAt (z : ℝ → Pt) (b : ℝ → ℝ) (v : ℝ → Pt) (speed s : ℝ) : Prop where
  speed_pos : 0 < speed
  unit : ‖v s‖ = 1
  point_deriv : HasDerivWithinAt z (speed • v s) (Icc 0 1) s
  value_deriv : HasDerivWithinAt b speed (Icc 0 1) s
  tangent_deriv : ∃ w, HasDerivWithinAt v w (Icc 0 1) s ∧ ‖w‖ ≤ 2

def CurveMotion (z : ℝ → Pt) (b : ℝ → ℝ) (v : ℝ → Pt) (speed : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, CurveMotionAt z b v (speed s) s

namespace CurveMotion

variable {z v : ℝ → Pt} {b speed : ℝ → ℝ} (h : CurveMotion z b v speed)
include h

theorem similarity (e : Pt ≃ₗᵢ[ℝ] Pt) {r : ℝ} (hr : 0 < r) (T τ : Pt) (L f : ℝ) :
    CurveMotion (fun s => T + r • e (z s - τ)) (fun s => L + r * (b s - f))
      (e ∘ v) (fun s => r * speed s) := by
  intro s hs
  have hm := h s hs
  refine ⟨mul_pos hr hm.speed_pos, (e.norm_map _).trans hm.unit, ?_,
    ((hm.value_deriv.sub_const f).const_mul r).const_add L, ?_⟩
  · have hd := e.hasFDerivAt.comp_hasDerivWithinAt s (hm.point_deriv.sub_const τ)
    refine ((hd.fun_const_smul r).const_add T).congr_deriv ?_
    change r • e (speed s • v s) = (r * speed s) • e (v s)
    rw [map_smul, smul_smul]
  · obtain ⟨w, hw, hw'⟩ := hm.tangent_deriv
    exact ⟨e w, e.hasFDerivAt.comp_hasDerivWithinAt s hw, (e.norm_map w).trans_le hw'⟩

theorem isometry (e : Pt ≃ₗᵢ[ℝ] Pt) : CurveMotion (e ∘ z) b (e ∘ v) speed := by
  simpa only [sub_zero, one_smul, one_mul, zero_add, Function.comp_def] using
    h.similarity e zero_lt_one 0 0 0 0

theorem norm_derivWithin_point {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin z (Icc 0 1) s‖ = speed s := by
  have hm := h s hs
  rw [hm.point_deriv.derivWithin (uniqueDiffOn_Icc_zero_one s hs), norm_smul, hm.unit,
    mul_one, Real.norm_of_nonneg hm.speed_pos.le]

theorem derivWithin_value_eq_norm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin b (Icc 0 1) s = ‖derivWithin z (Icc 0 1) s‖ := by
  rw [h.norm_derivWithin_point hs, (h s hs).value_deriv.derivWithin (uniqueDiffOn_Icc_zero_one s hs)]

theorem strictMonoOn_value : StrictMonoOn b (Icc 0 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
    (fun s hs => (h s hs).value_deriv.continuousWithinAt)
    (fun s hs => (h s (interior_subset hs)).value_deriv.mono interior_subset)
    (fun s hs => (h s (interior_subset hs)).speed_pos)

theorem norm_derivWithin_tangent_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin v (Icc 0 1) s‖ ≤ 2 := by
  obtain ⟨w, hw, hle⟩ := (h s hs).tangent_deriv
  rwa [hw.derivWithin (uniqueDiffOn_Icc_zero_one s hs)]

theorem lipschitzOnWith_tangent : LipschitzOnWith 2 v (Icc 0 1) := by
  refine (convex_Icc ..).lipschitzOnWith_of_nnNorm_derivWithin_le ?_ fun s hs => ?_
  · intro s hs
    obtain ⟨_, hw, _⟩ := (h s hs).tangent_deriv
    exact hw.differentiableWithinAt
  · exact NNReal.coe_le_coe.mp ((h.norm_derivWithin_tangent_le hs).trans_eq
      (NNReal.coe_ofNat 2).symm)

end CurveMotion
end DelaunayChains.LabelExtension
