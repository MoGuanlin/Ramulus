import DelaunayChains.LabelExtension.LevelSites
import DelaunayChains.LabelExtension.RunLabelSpeed
import DelaunayChains.LabelExtension.FigureLabels

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

variable {N : LimitFigureBounds} {P : UnitPeriod N} {τ d z X : Pt} {κ : ℝ} {l : ℕ}

namespace Switch

variable (N)

theorem two_sin_w_bounds : 2 * sin (N.wfun N.q_star) ∈ Ioo 0 (6 / 100) := by
  obtain ⟨hl, hu⟩ : 293 / 10000 < N.wfun N.q_star ∧ N.wfun N.q_star < 294 / 10000 :=
    N.hstrip_w _ N.hrootA.2.1
  have hw : 0 < N.wfun N.q_star := lt_trans (by norm_num) hl
  exact ⟨mul_pos zero_lt_two (sin_pos_of_pos_of_lt_pi hw
    (by linarith only [hu, one_le_pi_div_two])), by linarith only [sin_le hw.le, hu]⟩

theorem two_sin_q_lt : 2 * sin N.q_star < 14 / 10 := by
  have he := arcLabel_end N
  unfold arcLabel at he
  linarith only [he, (angle_bounds N).1.1, (angle_bounds N).2.2, (two_sin_w_bounds N).1]

end Switch

namespace UnitPeriod.Tests

open Switch

variable (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) (h : P.Tests τ)
include h

theorem increment_bounds : P.increment G ∈ Ioo 0 (1 / 10) := by
  have hg := G.growth_lt (P.anchored.shape_U P.start).1
  have ha := h.fan.end_y.1
  have hb := h.run.short_y_hi
  rw [← P.short_start, y_conjPt] at ha
  rw [y_conjPt] at hb
  refine ⟨(two_sin_w_bounds N).1.trans G.start_lt_end, ?_⟩
  unfold increment
  linarith only [hg, ha, hb, (two_sin_w_bounds N).2]

theorem label_bounds (hz : z ∈ P.sites) :
    (h.label G).val z ∈ Icc (-(2 * sin N.q_star)) (P.increment G) := by
  have hq := neg_nonpos.mpr (mul_pos zero_lt_two (sin_q_pos N)).le
  rw [sites, mem_insert_iff, mem_union] at hz
  rcases hz with rfl | ⟨θ, hθ, rfl⟩ | ⟨w, hw, rfl⟩
  · rw [h.label_fan G (mem_insert ..), Switch.label_apex]
    exact ⟨hq, (h.increment_bounds G).1.le⟩
  · have ha : normal θ ∈ arc N := mem_image_of_mem _ hθ
    rw [h.label_fan G (mem_insert_of_mem _ ha), Switch.label_point N h.fan hθ]
    have hm : Monotone (arcLabel N) := fun _ _ hle => sub_le_sub (sub_le_sub hle le_rfl) le_rfl
    rw [← arcLabel_start]
    refine ⟨hm hθ.1, (hm hθ.2).trans ?_⟩
    rw [arcLabel_end]
    exact G.start_lt_end.le
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hw
    rw [h.label_site G i hs]
    exact Icc_subset_Icc hq le_rfl (G.along_bounds (by rw [P.start_chord.1]) i hs)

variable (hk : PeriodScaleBounds κ)
include hk

theorem tipLabel_bounds : P.tipLabel G κ ∈ Ioo 0 (11 / 100) := by
  have hp := sub_pos.mpr hk.lt_one
  obtain ⟨hl, hu⟩ := h.increment_bounds G
  exact ⟨div_pos hl hp, (div_lt_iff₀ hp).mpr (by linarith only [hu, hk.upper])⟩

theorem label_sub_tip_lt (hz : z ∈ P.sites) :
    |(h.label G).val z - P.tipLabel G κ| < 151 / 100 := by
  obtain ⟨hl, hu⟩ := h.label_bounds G hz
  obtain ⟨ht, ht'⟩ := h.tipLabel_bounds G hk
  exact abs_lt.mpr ⟨by linarith only [hl, ht', two_sin_q_lt N],
    by linarith only [hu, ht, (h.increment_bounds G).2]⟩

theorem unit_bounds (hz : z ∈ P.sites) :
    dist z τ < 2 ∧ |(h.label G).val z - P.tipLabel G κ| < 2 :=
  ⟨(h.site_bounds hz).2.2.2.trans (by norm_num), (h.label_sub_tip_lt G hk hz).trans (by norm_num)⟩

end UnitPeriod.Tests

theorem Central.endpoint_y_lt (N : LimitFigureBounds) : y (Central.endpoint N) < 93 / 1000 := by
  rw [Central.endpoint, Central.y_point, cos_two_mul, N.hH_root.2.2]
  linarith only [(sq_lt_sq₀ N.hH_root.1.le (by norm_num)).mpr N.hH_bounds.2]

namespace MainRun

variable (M : MainRun N) (F : M.run.ShortLabel (2 * N.H))
  (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) (h : P.Tests τ)
  (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ) (ho : PlacementBounds M.origin M.scale)

include h hk ho in
theorem scalar_bounds_for_rays
    (he : MainEndOrdinates (M.run.site .short M.run.g) (M.run.site .long M.run.g)) :
    F.value M.run.g ∈ Ioo 0 (166 / 100) ∧ M.tipLabel F G κ ∈ Ioo 0 (173 / 100) := by
  have hg := F.growth_lt (M.anchored.shape M.start.ge)
  rw [M.short_start] at hg
  have hp := (mul_pos zero_lt_two N.hH_root.1).trans F.start_lt_end
  have hu : F.value M.run.g < 166 / 100 := by
    linarith only [hg, Central.endpoint_y_lt N, N.hH_bounds.2, he.short_lo]
  obtain ⟨ht, ht'⟩ := h.tipLabel_bounds G hk
  unfold tipLabel
  exact ⟨⟨hp, hu⟩, add_pos hp (mul_pos M.scale_pos ht),
    (add_lt_add hu (mul_lt_mul_of_pos ho.scale_hi ht' M.scale_pos (by norm_num))).trans
      (by norm_num)⟩

include h hk ho in
theorem scalar_bounds
    (he : MainEndOrdinates (M.run.site .short M.run.g) (M.run.site .long M.run.g)) :
    F.value M.run.g ∈ Ioo 0 2 ∧ M.tipLabel F G κ ∈ Ioo 0 2 := by
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := M.scalar_bounds_for_rays F G h hk ho he
  exact ⟨⟨h₀, h₁.trans (by norm_num)⟩, h₂, h₃.trans (by norm_num)⟩

def tailRadius (κ : ℝ) : ℝ := 2 * M.scale * κ ^ 4

include hk in
theorem tailRadius_pos : 0 < M.tailRadius κ :=
  mul_pos (mul_pos zero_lt_two M.scale_pos) (pow_pos hk.pos _)

include hk in
private theorem scaled_lt_tailRadius (hl : 4 ≤ l) {r : ℝ} (hr : r < 2) :
    M.scale * κ ^ l * r < M.tailRadius κ := by
  have hle := pow_le_pow_of_le_one hk.pos.le hk.lt_one.le hl
  rw [tailRadius, mul_assoc 2 M.scale, mul_comm 2]
  exact (mul_lt_mul_of_pos_left hr (mul_pos M.scale_pos (pow_pos hk.pos _))).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle M.scale_pos.le) zero_le_two)

theorem tail_bounds (hX : X ∈ M.tailSites P τ κ) :
    dist X (M.place τ) < M.tailRadius κ ∧
      |(M.label F G h hk hj ho).val X - M.tipLabel F G κ| < M.tailRadius κ := by
  rcases hX with rfl | hX
  · rw [dist_self, M.label_tip, sub_self, abs_zero]
    exact ⟨M.tailRadius_pos hk, M.tailRadius_pos hk⟩
  obtain ⟨l, hl, z, hz, rfl⟩ := mem_iUnion₂.mp hX
  rw [Function.comp_apply, M.dist_place, dist_periodMap_tip hk.pos.le, ← mul_assoc,
    M.label_level F G h hk hj ho l hz, add_sub_cancel_left, abs_mul,
    abs_of_pos (mul_pos M.scale_pos (pow_pos hk.pos l))]
  obtain ⟨hp, hb⟩ := h.unit_bounds G hk hz
  exact ⟨M.scaled_lt_tailRadius hk hl hp, M.scaled_lt_tailRadius hk hl hb⟩

end MainRun
end DelaunayChains.LabelExtension
