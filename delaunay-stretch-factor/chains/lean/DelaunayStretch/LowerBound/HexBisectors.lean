module

public import DelaunayStretch.LowerBound.HexLattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set
open scoped InnerProductSpace

variable {p : Pt} {i j : ℤ}

theorem hexOffset_zero : hexOffset 0 = !₂[1, 0] := by
  norm_num [hexOffset]

theorem hexOffset_one : hexOffset 1 = !₂[1 / 2, √3 / 2] := by
  norm_num [hexOffset, cos_pi_div_three, sin_pi_div_three]

theorem hexOffset_two : hexOffset 2 = !₂[-1 / 2, √3 / 2] := by
  norm_num [hexOffset, show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, sin_pi_sub,
    cos_pi_div_three, sin_pi_div_three]

theorem hexOffset_three : hexOffset 3 = !₂[-1, 0] := by
  norm_num [hexOffset, show 3 * π / 3 = π by ring]

theorem hexOffset_four : hexOffset 4 = !₂[-1 / 2, -(√3 / 2)] := by
  norm_num [hexOffset, show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, sin_add_pi,
    cos_pi_div_three, sin_pi_div_three]

theorem hexOffset_five : hexOffset 5 = !₂[1 / 2, -(√3 / 2)] := by
  norm_num [hexOffset, show 5 * π / 3 = 2 * π - π / 3 by ring, cos_two_pi_sub, sin_two_pi_sub,
    cos_pi_div_three, sin_pi_div_three]

def unitHexagon : Set Pt := convexHull ℝ (range hexOffset)

theorem convex_unitHexagon : Convex ℝ unitHexagon := convex_convexHull ℝ _

theorem hexOffset_mem_unitHexagon (k : Fin 6) : hexOffset k ∈ unitHexagon :=
  subset_convexHull ℝ _ (mem_range_self k)

theorem unitHexagon_subset_closedBall : unitHexagon ⊆ Metric.closedBall 0 1 := by
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_hexOffset]

theorem norm_le_one_of_mem_unitHexagon (hp : p ∈ unitHexagon) : ‖p‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using unitHexagon_subset_closedBall hp

theorem norm_eq_one_iff_of_mem_unitHexagon (hp : p ∈ unitHexagon) :
    ‖p‖ = 1 ↔ p ∈ range hexOffset := by
  constructor
  · intro h
    have hs : p ∈ Metric.sphere (0 : Pt) 1 := by rwa [Metric.mem_sphere, dist_zero_right]
    exact extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset unitHexagon_subset_closedBall
        ⟨hp, StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _ hs⟩)
  · rintro ⟨k, rfl⟩
    exact norm_hexOffset k

private theorem norm_le_dist_iff (p q : Pt) :
    ‖p‖ ≤ dist p q ↔ 2 * ⟪q, p⟫_ℝ ≤ ‖q‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) dist_nonneg, dist_comm, dist_eq_norm, norm_sub_sq_real]
  constructor <;> intro h <;> linarith only [h]

theorem two_mul_inner_hexLattice (i j : ℤ) (p : Pt) :
    2 * ⟪hexLattice i j, p⟫_ℝ =
      (i : ℝ) * (3 * x p) + ((i : ℝ) + 2 * j) * (√3 * y p) := by
  have he : ⟪hexLattice i j, p⟫_ℝ = x (hexLattice i j) * x p + y (hexLattice i j) * y p := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, x, y, mul_comm]
  rw [he, x_hexLattice, y_hexLattice]
  ring

private theorem six_inequalities (X Y : ℝ) :
    (∀ z ∈ hexNeighborOffsets, (z.1 : ℝ) * X + ((z.1 : ℝ) + 2 * z.2) * Y ≤ 3) ↔
      2 * |Y| ≤ 3 ∧ |X| + |Y| ≤ 3 := by
  simp only [abs_eq_max_neg, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← max_add_add_right, ← max_add_add_left, max_le_iff]
  norm_num [hexNeighborOffsets, Finset.forall_mem_insert]
  simp only [and_assoc, and_left_comm, and_comm]

theorem hexBisectors_iff_coordinates (p : Pt) :
    (∀ z ∈ hexNeighborOffsets, ‖p‖ ≤ dist p (hexLattice z.1 z.2)) ↔
      2 * |y p| ≤ √3 ∧ 3 * |x p| + √3 * |y p| ≤ 3 := by
  calc
    _ ↔ ∀ z ∈ hexNeighborOffsets,
        (z.1 : ℝ) * (3 * x p) + ((z.1 : ℝ) + 2 * z.2) * (√3 * y p) ≤ 3 := by
      refine forall_congr' fun z => forall_congr' fun hz => ?_
      rw [norm_le_dist_iff, two_mul_inner_hexLattice, norm_hexLattice_sq,
        (hexForm_eq_one_iff _ _).mpr hz, Int.cast_one, mul_one]
    _ ↔ _ := by
      rw [six_inequalities, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      apply and_congr_left'
      rw [mul_left_comm, ← mul_le_mul_iff_right₀ (by positivity : 0 < √3)
        (b := 2 * |y p|) (c := √3), mul_self_sqrt (by norm_num)]

private theorem hexOffset_bounds (k : Fin 6) :
    2 * |y (hexOffset k)| ≤ √3 ∧ 3 * |x (hexOffset k)| + √3 * |y (hexOffset k)| ≤ 3 := by
  fin_cases k <;>
    norm_num [hexOffset_zero, hexOffset_one, hexOffset_two, hexOffset_three, hexOffset_four,
      hexOffset_five, x, y, abs_div, abs_of_nonneg (sqrt_nonneg _)] <;>
    constructor <;> linarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem norm_le_dist_hexNeighbor (hp : p ∈ unitHexagon) (z : ℤ × ℤ)
    (hz : z ∈ hexNeighborOffsets) : ‖p‖ ≤ dist p (hexLattice z.1 z.2) := by
  refine convexHull_min (t := {q : Pt | ‖q‖ ≤ dist q (hexLattice z.1 z.2)}) ?_ ?_ hp
  · rintro _ ⟨k, rfl⟩
    exact (hexBisectors_iff_coordinates _).mpr (hexOffset_bounds k) z hz
  · simp only [norm_le_dist_iff]
    exact convex_halfSpace_le ((2 : ℝ) • innerₗ Pt (hexLattice z.1 z.2)).isLinear _

private theorem mem_unitHexagon_of_row {l r : Pt} (hl : l ∈ unitHexagon) (hr : r ∈ unitHexagon)
    (hly : y l = y p) (hry : y r = y p) (hx : x p ∈ Icc (x l) (x r)) : p ∈ unitHexagon := by
  rw [← segment_eq_Icc (hx.1.trans hx.2)] at hx
  obtain ⟨a, b, ha, hb, hab, he⟩ := hx
  have hp : a • l + b • r = p := by
    apply pt_ext
    · exact he
    · change a * y l + b * y r = y p
      rw [hly, hry, ← add_mul, hab, one_mul]
  exact hp ▸ convex_unitHexagon hl hr ha hb hab

private theorem mem_unitHexagon_of_coordinates (hy : 2 * |y p| ≤ √3)
    (hx : 3 * |x p| + √3 * |y p| ≤ 3) : p ∈ unitHexagon := by
  obtain ⟨v, hl, hr, hv, hseg⟩ : ∃ v : ℝ, !₂[-1 / 2, v] ∈ unitHexagon ∧
      !₂[1 / 2, v] ∈ unitHexagon ∧ |v| = √3 / 2 ∧ y p ∈ segment ℝ 0 v := by
    rcases le_total 0 (y p) with h | h
    · rw [abs_of_nonneg h] at hy
      refine ⟨√3 / 2, hexOffset_two ▸ hexOffset_mem_unitHexagon 2,
        hexOffset_one ▸ hexOffset_mem_unitHexagon 1, abs_of_nonneg (by positivity), ?_⟩
      rw [segment_eq_Icc (by positivity)]
      exact ⟨h, by linarith only [hy]⟩
    · rw [abs_of_nonpos h] at hy
      refine ⟨-(√3 / 2), hexOffset_four ▸ hexOffset_mem_unitHexagon 4,
        hexOffset_five ▸ hexOffset_mem_unitHexagon 5, ?_, ?_⟩
      · rw [abs_neg, abs_of_nonneg (by positivity)]
      · rw [segment_symm, segment_eq_Icc (neg_nonpos.mpr (by positivity))]
        exact ⟨by linarith only [hy], h⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  have hw : |x p| ≤ a + b / 2 := by
    have he' : b * v = y p := by simpa only [smul_eq_mul, mul_zero, zero_add] using he
    rw [← he', abs_mul, abs_of_nonneg hb, hv] at hx
    have hs := congrArg (b * ·) (sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
    linarith only [hx, hab, hs]
  have hleft := convex_unitHexagon (hexOffset_mem_unitHexagon 3) hl ha hb hab
  have hright := convex_unitHexagon (hexOffset_mem_unitHexagon 0) hr ha hb hab
  rw [hexOffset_three] at hleft
  rw [hexOffset_zero] at hright
  refine mem_unitHexagon_of_row hleft hright he he ?_
  change a * -1 + b * (-1 / 2) ≤ x p ∧ x p ≤ a * 1 + b * (1 / 2)
  constructor <;> linarith only [abs_le.mp hw]

theorem mem_unitHexagon_iff_coordinates (p : Pt) :
    p ∈ unitHexagon ↔ 2 * |y p| ≤ √3 ∧ 3 * |x p| + √3 * |y p| ≤ 3 :=
  ⟨fun hp => (hexBisectors_iff_coordinates p).mp (norm_le_dist_hexNeighbor hp),
    fun h => mem_unitHexagon_of_coordinates h.1 h.2⟩

theorem mem_unitHexagon_iff_neighbors (p : Pt) :
    p ∈ unitHexagon ↔ ∀ z ∈ hexNeighborOffsets, ‖p‖ ≤ dist p (hexLattice z.1 z.2) :=
  (mem_unitHexagon_iff_coordinates p).trans (hexBisectors_iff_coordinates p).symm

theorem norm_lt_dist_hexLattice_of_far (hp : p ∈ unitHexagon)
    (hne : (i, j) ≠ (0, 0)) (hfar : (i, j) ∉ hexNeighborOffsets) :
    ‖p‖ < dist p (hexLattice i j) := by
  have h := dist_triangle_left 0 (hexLattice i j) p
  rw [dist_zero_left, dist_zero_right] at h
  have hgap := two_lt_sqrt_six.trans_le (sqrt_six_le_norm_hexLattice hne hfar)
  linarith only [h, hgap, norm_le_one_of_mem_unitHexagon hp]

theorem mem_unitHexagon_iff_nearest (p : Pt) :
    p ∈ unitHexagon ↔ ∀ i j : ℤ, ‖p‖ ≤ dist p (hexLattice i j) := by
  refine ⟨fun hp i j => ?_, fun h => (mem_unitHexagon_iff_neighbors p).mpr fun z _ => h z.1 z.2⟩
  by_cases he : (i, j) = (0, 0)
  · rw [(hexLattice_eq_zero_iff i j).mpr (Prod.mk.inj he), dist_zero_right]
  by_cases hn : (i, j) ∈ hexNeighborOffsets
  · exact norm_le_dist_hexNeighbor hp (i, j) hn
  exact (norm_lt_dist_hexLattice_of_far hp he hn).le

end DelaunayStretch.LowerBound.TwoWingChain
