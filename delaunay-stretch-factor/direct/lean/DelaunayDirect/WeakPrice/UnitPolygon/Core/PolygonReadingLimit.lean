module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonReadingSum
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Filter Polygon Set
open scoped ENNReal Topology

theorem tendsto_ε : Tendsto ε atTop (𝓝 0) := by
  simpa only [inv_pow, ← ε_eq_inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))

theorem tendsto_reconstructionPrice (V : ℝ) :
    Tendsto (fun b' => V + 3 * ε b') atTop (𝓝 V) := by
  simpa only [mul_zero, add_zero] using (tendsto_ε.const_mul 3).const_add V

namespace HasReconstructedReadings

variable {V : ℝ} (hR : HasReconstructedReadings V) (hV : V ∈ Icc (1 : ℝ) 2)
  {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {p q : P.vertices}

include hR hV

theorem graphDist_le_at_precision {b' : ℕ} (hb' : 32 ≤ b')
    (hX : P.LegalPlacement X) (p q : P.vertices) :
    graphDist X p q ≤ (V + 3 * ε b') * intrinsicDist X (P.vertex p) (P.vertex q) := by
  obtain ⟨f, hf⟩ := hR b' hb'
  have hP : 0 ≤ V + 3 * ε b' :=
    add_nonneg (zero_le_one.trans hV.1) (mul_nonneg (by norm_num) (ε_pos b').le)
  exact hf.graphDist_le hP hX p q

theorem graphDist_le (hX : P.LegalPlacement X) (p q : P.vertices) :
    graphDist X p q ≤ V * intrinsicDist X (P.vertex p) (P.vertex q) := by
  refine ge_of_tendsto ((tendsto_reconstructionPrice V).mul_const _) ?_
  exact (eventually_ge_atTop 32).mono fun _ hb' =>
    hR.graphDist_le_at_precision hV hb' hX p q

variable {γ : Path (P.vertex p) (P.vertex q)}

theorem W_le (b : ℕ) : W b ≤ V :=
  W_le_of_vertexComparison b hV.1 fun hX => hR.graphDist_le hV hX

end HasReconstructedReadings

end DelaunayDirect.WeakPrice.UnitPolygon
