module

public import DelaunayChains.SaturatedGates.RadialLengths
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

section Distance

variable {a b c : Pt}

theorem radialPoint_eq_lineMap (a b : Pt) (t : ℝ) :
    radialPoint a b t = AffineMap.lineMap a b (t / dist a b) := by
  rw [AffineMap.lineMap_apply_module', ← radialPoint_sub, sub_add_cancel]

theorem radialPoint_mem_line (a b : Pt) (t : ℝ) : radialPoint a b t ∈ line[ℝ, a, b] := by
  rw [radialPoint_eq_lineMap]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

theorem realign_radialPoint (hab : a ≠ b) (t : ℝ) :
    realign 0 a b (radialPoint a b t) = !₂[t, 0] := by
  have he : realign 0 a b (radialPoint a b t) =
      AffineMap.lineMap (realign 0 a b a) (realign 0 a b b) (t / dist a b) := by
    rw [radialPoint_eq_lineMap]
    exact (realign 0 a b).toAffineEquiv.apply_lineMap _ _ _
  rw [he, realign_left, realign_right, zero_add, AffineMap.lineMap_apply_module',
    sub_zero, add_zero]
  exact PiLp.ext (Fin.forall_fin_two.mpr
    ⟨div_mul_cancel₀ _ (dist_ne_zero.mpr hab), mul_zero _⟩)

theorem dist_radialPoint_sq (hab : a ≠ b) (c : Pt) (t : ℝ) :
    dist (radialPoint a b t) c ^ 2 =
      (t - x (realign 0 a b c)) ^ 2 + y (realign 0 a b c) ^ 2 := by
  rw [← dist_realign 0 a b, realign_radialPoint hab, dist_sq_coordinates]
  simp [x, y]

theorem infDist_line_eq_abs_y (hab : a ≠ b) (c : Pt) :
    Metric.infDist c (line[ℝ, a, b] : Set Pt) = |y (realign 0 a b c)| := by
  let u := x (realign 0 a b c)
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem (radialPoint_mem_line a b u)).trans_eq ?_
    rw [dist_comm, ← sq_eq_sq₀ dist_nonneg (abs_nonneg _)]
    simp [dist_radialPoint_sq hab, u]
  · refine (Metric.le_infDist ⟨a, left_mem_affineSpan_pair ℝ a b⟩).mpr ?_
    intro p hp
    obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    have he : radialPoint a b (s * dist a b) = AffineMap.lineMap a b s := by
      rw [radialPoint_eq_lineMap, mul_div_cancel_right₀ _ (dist_ne_zero.mpr hab)]
    rw [← he, dist_comm, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, dist_radialPoint_sq hab]
    exact le_add_of_nonneg_left (sq_nonneg _)

variable (h : ¬Collinear ℝ ({a, b, c} : Set Pt))
include h

theorem infDist_line_pos :
    0 < Metric.infDist c (line[ℝ, a, b] : Set Pt) := by
  have hab := ne₁₂_of_not_collinear h
  rw [infDist_line_eq_abs_y hab]
  exact abs_pos.mpr ((realign_y_eq_zero_iff hab).not.mpr h)

theorem dist_radialPoint_pos (t : ℝ) : 0 < dist (radialPoint a b t) c := by
  rw [dist_comm]
  exact (infDist_line_pos h).trans_le (Metric.infDist_le_dist_of_mem (radialPoint_mem_line a b t))

theorem hasDerivAt_dist_radialPoint (t : ℝ) :
    HasDerivAt (fun s => dist (radialPoint a b s) c)
      ((t - x (realign 0 a b c)) / dist (radialPoint a b t) c) t := by
  have hd : HasDerivAt (fun s => dist (radialPoint a b s) c ^ 2)
      (2 * (t - x (realign 0 a b c))) t := by
    simp_rw [dist_radialPoint_sq (ne₁₂_of_not_collinear h)]
    simpa using (((hasDerivAt_id' t).sub_const (x (realign 0 a b c))).fun_pow 2).add_const
      (y (realign 0 a b c) ^ 2)
  simpa only [Real.sqrt_sq dist_nonneg, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using hd.sqrt (pow_ne_zero 2 (dist_radialPoint_pos h t).ne')

theorem hasDerivAt_deriv_dist_radialPoint (t : ℝ) :
    HasDerivAt (deriv fun s => dist (radialPoint a b s) c)
      (Metric.infDist c (line[ℝ, a, b] : Set Pt) ^ 2 / dist (radialPoint a b t) c ^ 3) t := by
  have hab := ne₁₂_of_not_collinear h
  have hn := (dist_radialPoint_pos h t).ne'
  rw [funext fun s => (hasDerivAt_dist_radialPoint h s).deriv]
  refine (((hasDerivAt_id' t).sub_const (x (realign 0 a b c))).fun_div
    (hasDerivAt_dist_radialPoint h t) hn).congr_deriv ?_
  rw [infDist_line_eq_abs_y hab, sq_abs]
  field_simp
  rw [dist_radialPoint_sq hab]
  ring

theorem dist_radialPoint_second_pos (t : ℝ) :
    0 < deriv (deriv fun s => dist (radialPoint a b s) c) t := by
  rw [(hasDerivAt_deriv_dist_radialPoint h t).deriv]
  exact div_pos (pow_pos (infDist_line_pos h) 2) (pow_pos (dist_radialPoint_pos h t) 3)

theorem strictConvexOn_dist_radialPoint :
    StrictConvexOn ℝ Set.univ (fun t => dist (radialPoint a b t) c) :=
  strictConvexOn_univ_of_deriv2_pos ((continuous_radialPoint a b).dist continuous_const)
    (dist_radialPoint_second_pos h)

end Distance

section LowerSum

variable {n : ℕ} {C : DiskChain n} {j : Fin n}

private theorem strictConvexOn_pos_mul {f : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hf : StrictConvexOn ℝ Set.univ f) : StrictConvexOn ℝ Set.univ (fun t => k * f t) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simpa only [smul_eq_mul, mul_add, mul_left_comm k a, mul_left_comm k b] using
    mul_lt_mul_of_pos_left (hf.2 hx hy hxy ha hb hab) hk

variable (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ upper)
include hl hr

theorem strictConvexOn_radialLowerSum : StrictConvexOn ℝ Set.univ (radialLowerSum C j) := by
  obtain ⟨h₁, h₂⟩ := radialLowerSum_coefficients hl hr
  have hL := strictConvexOn_dist_radialPoint hl.exit_triple.swap.noncollinear
  have hR := strictConvexOn_dist_radialPoint hr.entrance_triple.swap.noncollinear
  exact (strictConvexOn_pos_mul h₁ hL).add (strictConvexOn_pos_mul h₂ hR)

theorem radialLowerSum_lt_max (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    radialLowerSum C j t <
      max (radialLowerSum C j (t - ε)) (radialLowerSum C j (t + ε)) := by
  have hne : t - ε ≠ t + ε := ((sub_lt_self t hε).trans (lt_add_of_pos_right t hε)).ne
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) (t - ε) (t + ε)
  rw [midpoint_sub_add] at hm
  exact (strictConvexOn_radialLowerSum hl hr).lt_on_openSegment
    (Set.mem_univ _) (Set.mem_univ _) hne hm

theorem eventually_radial_increase :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ L R : DiskChain n,
      RadialCompetitor C j (C.g j.castSucc.succ - ε) L ∧
      RadialCompetitor C j (C.g j.castSucc.succ + ε) R ∧
      C.rail j.castSucc lower + C.rail j.succ lower <
        max (L.rail j.castSucc lower + L.rail j.succ lower)
          (R.rail j.castSucc lower + R.rail j.succ lower) := by
  obtain ⟨A, _, _, hA⟩ := exists_radial_competitors hl hr
  let t := C.g j.castSucc.succ
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun ε => t - ε) (𝓝[>] 0) (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub he
  have hp : Tendsto (fun ε => t + ε) (𝓝[>] 0) (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add he
  filter_upwards [hm.eventually hA, hp.eventually hA, eventually_mem_nhdsWithin] with ε hL hR hε
  refine ⟨A (t - ε), A (t + ε), hL, hR, ?_⟩
  rw [← radialLowerSum_initial hl hr, hL.lower_pair_eq, hR.lower_pair_eq]
  exact radialLowerSum_lt_max hl hr t hε

theorem exists_radial_competitor_increase :
    ∃ (t : ℝ) (A : DiskChain n), RadialCompetitor C j t A ∧
      C.rail j.castSucc lower + C.rail j.succ lower <
        A.rail j.castSucc lower + A.rail j.succ lower := by
  obtain ⟨ε, L, R, hL, hR, hinc⟩ := (eventually_radial_increase hl hr).exists
  rcases lt_max_iff.mp hinc with h | h
  · exact ⟨_, L, hL, h⟩
  · exact ⟨_, R, hR, h⟩

end LowerSum

end DelaunayChains.SaturatedGates
