import DelaunayChains.LimitFigure.StationaryMinimum
import DelaunayChains.LimitFigure.StationaryQuadratic

namespace DelaunayChains.LimitFigure

open ODEModel Set

noncomputable section

variable {C : ℝ} {y : ℝ × ℝ}

theorem mem_interior_boxB_iff_abs_lt :
    y ∈ interior boxB ↔ |y.1 - g0_center| < 1 / 10 ^ 6 ∧ |y.2 - q0_center| < 1 / 10 ^ 6 := by
  simp only [mem_interior_boxB_iff, gInterval, qInterval, interior_Icc, ← Real.ball_eq_Ioo,
    Metric.mem_ball, Real.dist_eq]

theorem angularLength_ge_of_mem_frontier_boxB (hy : y ∈ frontier boxB) :
    1 / 10 ^ 6 ≤ angularLength (y - centerAngles) := by
  obtain ⟨hg, hq⟩ := abs_le_angularLength (y - centerAngles)
  exact le_of_not_gt fun hs =>
    hy.2 (mem_interior_boxB_iff_abs_lt.mpr ⟨hg.trans_lt hs, hq.trans_lt hs⟩)

private theorem lower_near :
    |c0_center - 1 / 10 ^ 13 - c0_center| ≤ 1 / 10 ^ 13 := by
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by norm_num)]

private theorem upper_near :
    |c0_center + 1 / 10 ^ 13 - c0_center| ≤ 1 / 10 ^ 13 := by
  rw [add_sub_cancel_left, abs_of_pos (by norm_num)]

namespace StationaryChecks

variable {fig : LimitFigureBounds} (B : StationaryChecks fig)
include B

theorem D_center_lt_of_mem_frontier (h : |C - c0_center| ≤ 1 / 10 ^ 13)
    (hy : y ∈ frontier boxB) : D fig C centerAngles < D fig C y := by
  let s := angularLength (y - centerAngles)
  have hs : 1 / 10 ^ 6 ≤ s := angularLength_ge_of_mem_frontier_boxB hy
  have hcost : 2 / 10 ^ 12 * s < 3 / 2000 * s ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith only [hs]) (lt_of_lt_of_le (by norm_num) hs)
  calc
    _ < D fig C centerAngles - 2 / 10 ^ 12 * s + 3 / 2000 * s ^ 2 := by linarith only [hcost]
    _ ≤ _ := B.D_quadratic_near h (isCompact_boxB.isClosed.frontier_subset hy)

theorem minAngles_mem_interior (h : |C - c0_center| ≤ 1 / 10 ^ 13) :
    minAngles fig (mem_boxI_of_near h) ∈ interior boxB := by
  have hC := mem_boxI_of_near h
  rw [mem_interior_iff_notMem_frontier (minAngles_mem_boxB fig hC)]
  exact fun hy => (B.D_center_lt_of_mem_frontier h hy).not_ge
    (isMinOn_minAngles fig hC centerAngles_mem_boxB)

theorem D_center_bracket :
    D fig (c0_center - 1 / 10 ^ 13) centerAngles < 0 ∧
      1 / 10 ^ 13 < D fig (c0_center + 1 / 10 ^ 13) centerAngles := by
  obtain ⟨hl, hu⟩ := abs_lt.mp B.center_bounds.1
  constructor
  · have hd := (D_level_growth fig (mem_boxI_of_near lower_near) c0_center_mem_boxI
      (sub_lt_self _ (by norm_num)) centerAngles_mem_boxB).1
    linarith only [hd, hu]
  · have hd := (D_level_growth fig c0_center_mem_boxI (mem_boxI_of_near upper_near)
      (lt_add_of_pos_right _ (by norm_num)) centerAngles_mem_boxB).1
    linarith only [hd, hl]

theorem D_drop_le (h : |C - c0_center| ≤ 1 / 10 ^ 13) (hy : y ∈ boxB) :
    D fig C centerAngles - D fig C y ≤ (2 / 10 ^ 12) ^ 2 / (6 / 1000) := by
  let s := angularLength (y - centerAngles)
  have hd : D fig C centerAngles - 2 / 10 ^ 12 * s + 3 / 2000 * s ^ 2 ≤ D fig C y :=
    B.D_quadratic_near h hy
  calc
    _ ≤ 2 / 10 ^ 12 * s - 3 / 2000 * s ^ 2 := by linarith only [hd]
    _ = (2 / 10 ^ 12) ^ 2 / (6 / 1000) -
        (3 / 1000 * s - 2 / 10 ^ 12) ^ 2 / (6 / 1000) := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

theorem m_bracket :
    m fig (c0_center - 1 / 10 ^ 13) < 0 ∧ 0 < m fig (c0_center + 1 / 10 ^ 13) := by
  obtain ⟨hl, hu⟩ := B.D_center_bracket
  refine ⟨(m_lt_iff fig (mem_boxI_of_near lower_near)).mpr ⟨_, centerAngles_mem_boxB, hl⟩,
    (lt_m_iff fig (mem_boxI_of_near upper_near)).mpr ?_⟩
  intro y hy
  have hd := (B.D_drop_le upper_near hy).trans_lt
    (by norm_num : (2 / (10 : ℝ) ^ 12) ^ 2 / (6 / 1000) < 1 / 10 ^ 13)
  linarith only [hu, hd]

theorem exists_m_eq_zero_near :
    ∃ C, |C - c0_center| < 1 / 10 ^ 13 ∧ m fig C = 0 := by
  have hs := Icc_subset_Icc (mem_boxI_of_near lower_near).1 (mem_boxI_of_near upper_near).2
  have hc := (continuousOn_m fig).mono hs
  obtain ⟨C, hC, he⟩ := intermediate_value_Ioo (by linarith) hc B.m_bracket
  rw [← Real.ball_eq_Ioo, Metric.mem_ball, Real.dist_eq] at hC
  exact ⟨C, hC, he⟩

theorem existsUnique_m_eq_zero : ∃! C, C ∈ boxI ∧ m fig C = 0 := by
  obtain ⟨C, h, he⟩ := B.exists_m_eq_zero_near
  have hC := mem_boxI_of_near h.le
  refine ⟨C, ⟨hC, he⟩, ?_⟩
  rintro c ⟨hc, hz⟩
  exact (strictMonoOn_m fig).injOn hc hC (hz.trans he.symm)

theorem m_eq_zero_bounds (hC : C ∈ boxI) (he : m fig C = 0) :
    |C - c0_center| < 1 / 10 ^ 13 ∧ C ∈ interior boxI ∧ minAngles fig hC ∈ interior boxB := by
  obtain ⟨c, hc, hz⟩ := B.exists_m_eq_zero_near
  have heq := B.existsUnique_m_eq_zero.unique ⟨hC, he⟩ ⟨mem_boxI_of_near hc.le, hz⟩
  subst c
  refine ⟨hc, ?_, B.minAngles_mem_interior hc.le⟩
  rw [boxI, interior_Icc, ← Real.ball_eq_Ioo, Metric.mem_ball, Real.dist_eq]
  exact hc.trans (by norm_num)

theorem m_eq_zero_enclosure (hC : C ∈ boxI) (he : m fig C = 0) :
    1593498601846073 / 10 ^ 15 < C ∧ C < 1593498601846273 / 10 ^ 15 := by
  have h := (B.m_eq_zero_bounds hC he).1
  rw [c0_center, abs_lt] at h
  constructor <;> linarith only [h]

end StationaryChecks

end

end DelaunayChains.LimitFigure
