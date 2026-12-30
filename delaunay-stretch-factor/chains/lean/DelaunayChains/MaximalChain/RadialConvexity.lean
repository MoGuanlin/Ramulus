module

public import DelaunayChains.MaximalChain.RadialLength
public import DelaunayChains.MaximalChain.SeparationCurvature
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open AffineSubspace EuclideanGeometry Filter NormedSpace Set Topology

namespace RadialTriple

variable {O : Disk} {A F B : Pt} (h : RadialTriple O A F B)
include h

theorem distance_sq :
    ∃ u : ℝ, 0 < Metric.infDist F (line[ℝ, A, B] : Set Pt) ∧ ∀ t : ℝ,
      dist (radialPoint A B t) F ^ 2 =
        (t - u) ^ 2 + Metric.infDist F (line[ℝ, A, B] : Set Pt) ^ 2 := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (orthogonalProjection_mem (s := line[ℝ, A, B]) F)
  let u := r * ‖B - A‖
  have hu : (orthogonalProjection line[ℝ, A, B] F : Pt) = radialPoint A B u := by
    rw [← hr, AffineMap.lineMap_apply_module', radialPoint, show u = r * ‖B - A‖ from rfl,
      mul_smul, norm_smul_normalize, add_comm]
  refine ⟨u, ?_, fun t => ?_⟩
  · rw [← dist_orthogonalProjection_eq_infDist, hu]
    exact dist_pos.mpr (h.fixed_ne_radialPoint u)
  · rw [sq, dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq F
      (radialPoint_mem_line A B t), ← sq, ← sq, dist_orthogonalProjection_eq_infDist, hu,
      dist_eq_norm, radialPoint, radialPoint, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      norm_normalize (sub_ne_zero.mpr h.tip_ne_moving.symm), mul_one, Real.norm_eq_abs, sq_abs]

theorem distance_derivatives :
    let f := fun t => dist (radialPoint A B t) F
    let d := Metric.infDist F (line[ℝ, A, B] : Set Pt)
    ∃ u : ℝ, 0 < d ∧ ∀ t, HasTwoDerivsAt f ((t - u) / f t) (d ^ 2 / f t ^ 3) t := by
  intro f d
  obtain ⟨u, hd, hs⟩ := h.distance_sq
  have hp (t : ℝ) : 0 < f t := dist_pos.mpr (h.fixed_ne_radialPoint t).symm
  have he (t : ℝ) : f t ^ 2 = (t - u) ^ 2 + d ^ 2 := hs t
  have first (t : ℝ) : HasDerivAt f ((t - u) / f t) t := by
    have hx := (hasDerivAt_id' t).sub_const u
    have hf : HasDerivAt (fun s => f s ^ 2) (2 * (t - u)) t := by
      simp only [he, sq]
      apply ((hx.fun_mul hx).add_const _).congr_deriv
      ring
    have root (s : ℝ) : Real.sqrt (f s ^ 2) = f s := Real.sqrt_sq (hp s).le
    simpa only [root, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      hf.sqrt (pow_ne_zero 2 (hp t).ne')
  refine ⟨u, hd, fun t => ⟨fun s => (s - u) / f s, .of_forall first, rfl, ?_⟩⟩
  have hn := (hp t).ne'
  apply (((hasDerivAt_id' t).sub_const u).fun_div (first t) hn).congr_deriv
  field_simp
  linarith only [he t]

theorem strictConvexOn_mul_dist {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ univ (fun t => c * dist (radialPoint A B t) F) := by
  obtain ⟨_, hd, hf⟩ := h.distance_derivatives
  apply strictConvexOn_of_deriv2_pos' convex_univ
    (continuous_const.mul ((continuous_radialPoint A B).dist continuous_const)).continuousOn
  intro t _
  change 0 < deriv (deriv (fun s => c * dist (radialPoint A B s) F)) t
  rw [((hf t).const_mul c).second.deriv]
  exact mul_pos hc (div_pos (pow_pos hd 2)
    (pow_pos (dist_pos.mpr (h.fixed_ne_radialPoint t).symm) 3))

end RadialTriple

namespace AdjacentWedges

variable {n : ℕ} {C : DiskChain (n + 2)} {j : Fin n} (h : AdjacentWedges C j)
include h

theorem strictConvexOn_radialSum : StrictConvexOn ℝ univ (radialSum C j) :=
  (h.leftTriple.strictConvexOn_mul_dist h.left.coeff_pos).add
    (h.rightTriple.strictConvexOn_mul_dist h.right.coeff_pos)

theorem radialSum_increase (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    radialSum C j t < radialSum C j (t - δ) ∨ radialSum C j t < radialSum C j (t + δ) := by
  have hm := h.strictConvexOn_radialSum.2 (mem_univ (t - δ)) (mem_univ (t + δ))
    ((sub_lt_self t hδ).trans (lt_add_of_pos_right t hδ)).ne
    (half_pos zero_lt_one) (half_pos zero_lt_one) (add_halves (1 : ℝ))
  simp only [smul_eq_mul, show 1 / 2 * (t - δ) + 1 / 2 * (t + δ) = t by ring] at hm
  by_contra! hn
  linarith only [hm, hn.1, hn.2]

theorem eventually_larger_lowerSum :
    ∀ᶠ δ in 𝓝[>] 0, ∃ t D, |t - ‖B C j - A C j‖| = δ ∧
      h.RadialCompetitor t D ∧ lowerSum C j < lowerSum D j := by
  let s := ‖B C j - A C j‖
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun δ => s - δ) (𝓝[>] 0) (𝓝 s) := by
    simpa only [sub_zero] using hi.const_sub s
  have hp : Tendsto (fun δ => s + δ) (𝓝[>] 0) (𝓝 s) := by
    simpa only [add_zero] using hi.const_add s
  filter_upwards [eventually_mem_nhdsWithin, hm.eventually h.eventually_competitor,
    hp.eventually h.eventually_competitor] with δ hδ hminus hplus
  change 0 < δ at hδ
  rcases h.radialSum_increase s hδ with hl | hr
  · obtain ⟨D, hd⟩ := hminus
    refine ⟨s - δ, D, ?_, hd, ?_⟩
    · rw [show s - δ - s = -δ by ring, abs_neg, abs_of_pos hδ]
    · rw [hd.lowerSum_eq, ← h.radialSum_start]
      exact hl
  · obtain ⟨D, hd⟩ := hplus
    refine ⟨s + δ, D, ?_, hd, ?_⟩
    · rw [add_sub_cancel_left, abs_of_pos hδ]
    · rw [hd.lowerSum_eq, ← h.radialSum_start]
      exact hr

theorem exists_larger_lowerSum :
    ∃ t D, h.RadialCompetitor t D ∧ lowerSum C j < lowerSum D j ∧ C.P ≤ D.P := by
  obtain ⟨_, t, D, _, hd, hl⟩ := h.eventually_larger_lowerSum.exists
  exact ⟨t, D, hd, hl, hd.P_le_of_lowerSum_le hl.le⟩

end AdjacentWedges
end DelaunayChains.MaximalChain
