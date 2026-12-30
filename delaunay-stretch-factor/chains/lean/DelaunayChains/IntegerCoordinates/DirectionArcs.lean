module

public import DelaunayChains.Basic
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Abel

@[expose] public noncomputable section

namespace DelaunayChains.IntegerCoordinates
open Real MeasureTheory
open scoped NNReal EuclideanGeometry

abbrev Direction := AddCircle (2 * π)

scoped instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private def lift (u : Direction) : ℝ := Real.Angle.toReal u

private theorem coe_lift (u : Direction) : (↑(lift u) : Direction) = u :=
  Real.Angle.coe_toReal u

private theorem lift_coe {x : ℝ} (h : |x| < π) : lift (x : Direction) = x :=
  Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩

private theorem norm_eq_abs_lift (u : Direction) : ‖u‖ = |lift u| := by
  have h : |lift u| ≤ π := Real.Angle.abs_toReal_le_pi u
  nth_rw 1 [← coe_lift u]
  apply (AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr
  rwa [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]

private theorem norm_coe_le (x : ℝ) : ‖(x : Direction)‖ ≤ |x| := by
  rw [← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

private theorem shortArc_eq_closedBall {a b : Direction} (h : dist a b < π) :
    ∃ m, {u | dist a b = dist a u + dist u b} = Metric.closedBall m (dist a b / 2) := by
  let d := lift (b - a)
  have hd : dist a b = |d| := by rw [dist_comm, dist_eq_norm, norm_eq_abs_lift]
  let m := a + (↑(d / 2) : Direction)
  refine ⟨m, Set.ext fun u => ?_⟩
  rw [Set.mem_ofPred_eq, Metric.mem_closedBall, hd, dist_comm a u, dist_comm u b,
    dist_eq_norm, dist_eq_norm, dist_eq_norm]
  constructor
  · intro he
    let x := lift (u - a)
    let y := lift (b - u)
    have hxy : |x| + |y| = |d| := by
      rw [norm_eq_abs_lift, norm_eq_abs_lift] at he
      exact he.symm
    have hs : x + y = d := by
      have hlt := (abs_add_le x y).trans_lt (hxy.trans_lt (hd.symm.trans_lt h))
      rw [← lift_coe hlt, AddCircle.coe_add, coe_lift, coe_lift, add_comm, sub_add_sub_cancel]
    have hm : u - m = (↑(x - d / 2) : Direction) := by
      rw [AddCircle.coe_sub, coe_lift, sub_add_eq_sub_sub]
    rw [hm]
    refine (norm_coe_le _).trans (abs_le.mpr ⟨?_, ?_⟩) <;>
      linarith only [hs, hxy, le_abs_self x, le_abs_self y, neg_le_abs x, neg_le_abs y]
  · intro he
    let z := lift (u - m)
    rw [norm_eq_abs_lift] at he
    have hz : -(|d| / 2) ≤ z ∧ z ≤ |d| / 2 := abs_le.mp he
    have hx : u - a = (↑(z + d / 2) : Direction) := by
      rw [AddCircle.coe_add, coe_lift, show m = a + ↑(d / 2) from rfl]
      abel
    have hy : b - u = (↑(d / 2 - z) : Direction) := by
      rw [AddCircle.coe_sub, coe_lift, show m = a + ↑(d / 2) from rfl]
      have hd' : (↑(d / 2) : Direction) + ↑(d / 2) = b - a := by
        rw [← AddCircle.coe_add, add_halves, coe_lift]
      rw [← sub_add_sub_cancel b a u, ← hd']
      abel
    apply le_antisymm
    · rw [← hd, ← dist_eq_norm, ← dist_eq_norm, dist_comm u a, dist_comm b u]
      exact dist_triangle ..
    rw [hx, hy]
    refine (add_le_add (norm_coe_le _) (norm_coe_le _)).trans ?_
    rcases le_total 0 d with hd₀ | hd₀
    · rw [abs_of_nonneg hd₀] at hz ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ z + d / 2),
        abs_of_nonneg (by linarith : 0 ≤ d / 2 - z)]
      linarith
    · rw [abs_of_nonpos hd₀] at hz ⊢
      rw [abs_of_nonpos (by linarith : z + d / 2 ≤ 0),
        abs_of_nonpos (by linarith : d / 2 - z ≤ 0)]
      linarith

local instance : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩

def planeOrientation := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
def firstAxis : Pt := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0
private theorem firstAxis_ne : firstAxis ≠ 0 := Module.Basis.ne_zero _ _

def ray (u : Direction) : Pt := planeOrientation.rotation u firstAxis

theorem ray_ne (u : Direction) : ray u ≠ 0 :=
  (map_ne_zero_iff _ (planeOrientation.rotation u).injective).mpr firstAxis_ne

def direction (v : Pt) : Direction := planeOrientation.oangle firstAxis v

theorem direction_ray (u : Direction) : direction (ray u) = u :=
  planeOrientation.oangle_rotation_self_right firstAxis_ne u

theorem direction_smul {r : ℝ} (hr : 0 < r) (v : Pt) : direction (r • v) = direction v :=
  planeOrientation.oangle_smul_right_of_pos _ _ hr

theorem dist_direction {v w : Pt} (hv : v ≠ 0) (hw : w ≠ 0) :
    dist (direction v) (direction w) = InnerProductGeometry.angle v w := by
  rw [dist_comm, dist_eq_norm, norm_eq_abs_lift]
  change |(planeOrientation.oangle firstAxis w - planeOrientation.oangle firstAxis v).toReal| = _
  rw [planeOrientation.oangle_sub_left firstAxis_ne hv hw,
    planeOrientation.angle_eq_abs_oangle_toReal hv hw]

def directions (p : Pt) (K : Set Pt) : Set Direction :=
  {u | ∃ r : ℝ, 0 < r ∧ p + r • ray u ∈ K}

variable {p a b : Pt}

theorem mem_directions_triangle (u : Direction) :
    u ∈ directions p (convexHull ℝ {p, a, b}) ↔
      ray u ∈ Submodule.span ℝ≥0 {a - p, b - p} := by
  let C := Submodule.span ℝ≥0 ({a - p, b - p} : Set Pt)
  constructor
  · rintro ⟨r, hr, h⟩
    have hs : convexHull ℝ {p, a, b} ⊆ {z | z - p ∈ C} := by
      apply convexHull_min
      · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq, sub_self]
        exact ⟨C.zero_mem, Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
      · intro x hx y hy s t hs ht hst
        change s • x + t • y - p ∈ C
        have he : s • (x - p) + t • (y - p) = s • x + t • y - p := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
        rw [← he]
        exact C.add_mem (C.smul_mem (⟨s, hs⟩ : ℝ≥0) hx) (C.smul_mem (⟨t, ht⟩ : ℝ≥0) hy)
    have hm : p + r • ray u - p ∈ C := hs h
    rw [add_sub_cancel_left] at hm
    exact (C.smul_mem_iff (S := ℝ≥0) (show (⟨r, hr.le⟩ : ℝ≥0) ≠ 0 from
      fun he => hr.ne' (congrArg NNReal.toReal he))).mp hm
  · intro h
    obtain ⟨s, t, he⟩ := Submodule.mem_span_pair.mp h
    let l := (s : ℝ) + t
    have hl : 0 < l := by
      by_contra! hle
      have hzero : s + t = 0 := NNReal.coe_eq_zero.mp (by
        rw [NNReal.coe_add]
        exact le_antisymm hle (by positivity))
      obtain ⟨hs, ht⟩ := add_eq_zero_iff_of_nonneg zero_le zero_le |>.mp hzero
      exact ray_ne u (by simpa [hs, ht] using he.symm)
    refine ⟨l⁻¹, inv_pos.mpr hl, ?_⟩
    rw [← he, NNReal.smul_def, NNReal.smul_def, smul_sub, smul_sub, sub_add_sub_comm,
      ← add_smul, smul_sub, inv_smul_smul₀ hl.ne', add_sub_cancel, smul_add, smul_smul, smul_smul]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (mul_nonneg (inv_pos.mpr hl).le s.2)
      (mul_nonneg (inv_pos.mpr hl).le t.2) (by rw [← mul_add, inv_mul_cancel₀ hl.ne'])

theorem directions_triangle (hn : ¬Collinear ℝ ({a, p, b} : Set Pt)) :
    MeasurableSet (directions p (convexHull ℝ {p, a, b})) ∧
      volume.real (directions p (convexHull ℝ {p, a, b})) = ∠ a p b := by
  have ha := sub_ne_zero.mpr (ne₁₂_of_not_collinear hn)
  have hb := sub_ne_zero.mpr (ne₂₃_of_not_collinear hn).symm
  have hd : dist (direction (a - p)) (direction (b - p)) = ∠ a p b := dist_direction ha hb
  have hlt := EuclideanGeometry.angle_lt_pi_of_not_collinear hn
  obtain ⟨m, hm⟩ := shortArc_eq_closedBall (hd.trans_lt hlt)
  have he : directions p (convexHull ℝ {p, a, b}) = Metric.closedBall m (∠ a p b / 2) := by
    rw [← hd, ← hm]
    ext u
    rw [mem_directions_triangle, Set.mem_ofPred_eq, ← direction_ray u,
      dist_direction ha hb, dist_direction ha (ray_ne u), dist_direction (ray_ne u) hb,
      InnerProductGeometry.angle_eq_angle_add_angle_iff (ray_ne u), direction_ray]
    exact (or_iff_right hlt.ne).symm
  rw [he, Measure.real, AddCircle.volume_closedBall, mul_div_cancel₀ _ two_ne_zero,
    min_eq_right (by linarith [Real.pi_pos]),
    ENNReal.toReal_ofReal (EuclideanGeometry.angle_nonneg ..)]
  exact ⟨measurableSet_closedBall, rfl⟩

end DelaunayChains.IntegerCoordinates
