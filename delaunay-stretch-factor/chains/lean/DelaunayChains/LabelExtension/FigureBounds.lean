import DelaunayChains.LabelExtension.FrameData
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.LabelBounds
import DelaunayChains.LabelExtension.BoundarySites
import DelaunayChains.LabelExtension.NormalizedCurves
import DelaunayChains.LabelExtension.CurveTangents
import DelaunayChains.LabelExtension.BallBounds

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

variable {N : LimitFigureBounds} {P : UnitPeriod N} {s κ : ℝ} {X z τ d : Pt}

theorem Central.site_bounds (hX : X ∈ Central.sites N) :
    ‖X‖ < 3 ∧ |(Central.label N).val X| < 3 := by
  rcases hX with rfl | ⟨t, ht, rfl⟩
  · rw [Central.label_apex]
    norm_num [Central.apex, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · rw [Central.label_point N ht, Central.point, norm_tangent]
    exact ⟨by norm_num, (abs_le.mpr ht).trans_lt (by linarith only [N.hH_root.2.1])⟩

namespace MainRun

variable (M : MainRun N) (F : M.run.ShortLabel (2 * N.H))

theorem short_displacement (hs : s ∈ Icc M.run.a M.run.g) :
    dist (M.run.site .short s) (Central.endpoint N) ≤ F.value M.run.g - 2 * N.H := by
  have hm := M.anchored.normalizedMotion M.start.ge F .short
  have hd := hm.dist_le_value_sub (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [Function.comp_apply, curveParam_zero, curveParam_one,
    PositiveRun.ShortLabel.along, F.start] at hd
  rw [← M.short_start]
  refine le_trans ?_ hd
  have shape := M.anchored.shape M.start.ge
  have hx := (shape.site_x_strictMonoOn .short).monotoneOn.mapsTo_Icc hs
  have hy := shape.short_y_strictAntiOn.antitoneOn.mapsTo_Icc hs
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_coordinates, dist_sq_coordinates]
  apply add_le_add
  · rw [sq_le_sq, abs_of_nonneg (sub_nonneg.mpr hx.1),
      abs_of_nonneg (sub_nonneg.mpr (hx.1.trans hx.2))]
    exact sub_le_sub hx.2 le_rfl
  · rw [sq_le_sq, abs_of_nonpos (sub_nonpos.mpr hy.2),
      abs_of_nonpos (sub_nonpos.mpr (hy.1.trans hy.2))]
    exact neg_le_neg (sub_le_sub hy.1 le_rfl)

theorem short_norm_le (hs : s ∈ Icc M.run.a M.run.g) :
    ‖M.run.site .short s‖ ≤ 1 + (F.value M.run.g - 2 * N.H) := by
  simpa only [Central.endpoint, Central.point, norm_tangent] using
    norm_le_norm_add_const_of_dist_le (M.short_displacement F hs)

theorem main_chord_le (hs : s ∈ Icc M.run.a M.run.g) :
    dist (M.run.site .long s) (M.run.site .short s) ≤ 2 * N.H := by
  have ha := left_mem_Icc.mpr M.run.ordered.le
  have hr := M.run.radius_strictAntiOn.antitoneOn ha hs hs.1
  have ht := (M.anchored.shape M.start.ge).profile.antitoneOn ha hs hs.1
  rw [dist_comm, M.run.site_dist hs, ← M.start_height]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hr ht (le_trans (by norm_num) (M.run.strip s hs).1.le)
      (M.run.disk M.run.a).radius_pos.le) zero_le_two

theorem main_site_bounds (h₀ : F.value M.run.g < 2) (i : RunSite)
    (hs : s ∈ Icc M.run.a M.run.g) :
    ‖M.run.site i s‖ < 3 ∧ |F.along i s| < 3 := by
  obtain ⟨hl, hu⟩ := F.along_bounds (by rw [M.start_height]) i hs
  rw [abs_of_nonneg hl]
  refine ⟨?_, hu.trans_lt (h₀.trans (by norm_num))⟩
  have ha := M.short_norm_le F hs
  cases i
  · linarith only [ha, h₀, N.hH_root.1]
  · linarith only [ha, h₀, norm_le_norm_add_const_of_dist_le (M.main_chord_le hs)]

variable (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) (h : P.Tests τ)
  (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ) (ho : PlacementBounds M.origin M.scale)

include h ho in
theorem tip_norm_lt_two (h₀ : F.value M.run.g < 166 / 100) : ‖M.place τ‖ < 2 := by
  have ha := M.short_norm_le F (right_mem_Icc.mpr M.run.ordered.le)
  have hd : dist (M.place τ) (M.run.site .short M.run.g) < 592 / 1000 * (13 / 10) := by
    rw [M.short_end, dist_comm, M.dist_place]
    exact mul_lt_mul_of_pos ho.scale_hi (h.site_bounds (mem_insert ..)).2.2.2
      M.scale_pos (by norm_num)
  linarith only [norm_le_norm_add_const_of_dist_le hd.le, ha, h₀, N.hH_bounds.1]

local notation "Φ" => PieceLabel.val (label M F G h hk hj ho)

theorem forward_errors_lt_one (hz : z ∈ P.forwardSites τ κ) :
    dist (M.place z) (M.place τ) < 1 ∧ |Φ (M.place z) - M.tipLabel F G κ| < 1 := by
  rcases hz with rfl | hz
  · rw [dist_self, M.label_tip, sub_self, abs_zero]
    exact ⟨zero_lt_one, zero_lt_one⟩
  obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.mp hz
  have hp := mul_pos M.scale_pos (pow_pos hk.pos l)
  have hr : M.scale * κ ^ l < 592 / 1000 :=
    (mul_le_of_le_one_right M.scale_pos.le (pow_le_one₀ hk.pos.le hk.lt_one.le)).trans_lt ho.scale_hi
  rw [M.dist_place, dist_periodMap_tip hk.pos.le, ← mul_assoc,
    M.label_level F G h hk hj ho l hw, add_sub_cancel_left, abs_mul, abs_of_pos hp]
  exact ⟨(mul_lt_mul_of_pos hr (h.site_bounds hw).2.2.2 hp (by norm_num)).trans (by norm_num),
    (mul_lt_mul_of_pos hr (h.label_sub_tip_lt G hk hw) hp (by norm_num)).trans (by norm_num)⟩

variable (he : MainEndOrdinates (M.run.site .short M.run.g) (M.run.site .long M.run.g))
include he

theorem arm_bounds (hX : X ∈ M.arm P τ κ) : ‖X‖ < 3 ∧ |Φ X| < 3 := by
  obtain ⟨h₀, hL⟩ := M.scalar_bounds F G h hk ho he
  rcases hX with hX | ⟨z, hz, rfl⟩
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hX
    rw [M.label_main F G h hk hj ho i hs]
    exact M.main_site_bounds F h₀.2 i hs
  · have ht := M.tip_norm_lt_two F h ho (M.scalar_bounds_for_rays F G h hk ho he).1.2
    obtain ⟨hd, hb⟩ := M.forward_errors_lt_one F G h hk hj ho hz
    refine ⟨lt_of_le_of_lt (norm_le_norm_add_const_of_dist_le hd.le) (by linarith only [ht]), ?_⟩
    rw [abs_lt] at hb ⊢
    exact ⟨by linarith only [hb.1, hL.1], by linarith only [hb.2, hL.2]⟩

theorem figure_bounds (hX : X ∈ M.sites P τ κ) : ‖X‖ < 3 ∧ |Φ X| < 3 := by
  rcases hX with (hc | ha) | ⟨Y, hY, rfl⟩
  · rw [M.label_central F G h hk hj ho hc]
    exact Central.site_bounds hc
  · exact M.arm_bounds F G h hk hj ho he ha
  · rw [starPt.norm_map, M.label_star_arm F G h hk hj ho hY, abs_neg]
    exact M.arm_bounds F G h hk hj ho he hY

include F G h hk hj ho

theorem sites_subset_box : M.sites P τ κ ⊆ centeredBox 3 :=
  fun _ hX => mem_centeredBox_of_norm_le (M.figure_bounds F G h hk hj ho he hX).1.le

theorem label_abs_lt_three (hX : X ∈ M.sites P τ κ) : |Φ X| < 3 :=
  (M.figure_bounds F G h hk hj ho he hX).2

theorem frame_separation (hX : X ∈ M.sites P τ κ) {Y : Pt} (hY : Y ∈ frontier Qb) :
    7 ≤ dist X Y :=
  seven_le_dist_frame (M.sites_subset_box F G h hk hj ho he hX) hY

theorem boundaryLabel_frame : EqOn (M.boundaryLabel F G h hk hj ho) 0 (frontier Qb) := by
  intro Y hY
  exact indicator_of_notMem (fun hs => hY.2 (centeredBox_three_subset_interior_Qb
    (M.sites_subset_box F G h hk hj ho he hs))) _

end MainRun
end DelaunayChains.LabelExtension
