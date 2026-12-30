import DelaunayChains.LabelExtension.FutureProjection
import DelaunayChains.LabelExtension.OutgoingGeometry

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set Switch
open scoped InnerProductSpace

variable {N : LimitFigureBounds} {R : PositiveRun} {X τ : Pt} {s t : ℝ}

namespace Switch

variable (N)

theorem start_x_lt : x (normal (startAngle N)) < 544 / 1000 := by
  obtain ⟨hg, hq⟩ : |N.g_star - g0_center| ≤ 1 / 10 ^ 6 ∧
      |N.q_star - q0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1
  rw [abs_le, g0_center] at hg
  rw [abs_le, q0_center] at hq
  apply start_x_lt_of_angle
  · unfold startAngle
    linarith only [hg.2, hq.1]
  · linarith only [(angle_bounds N).1.1, one_le_pi_div_two]

theorem det_lower (hf : SwitchEndpoints (apex N) (normal (startAngle N)) (normal (endAngle N)))
    {z : Pt} {a b : ℝ} (hx : x z ∈ Ioo 0 b) (hy : a < y z) (ha : 0 < a) :
    932 / 1000 * a - 362 / 1000 * b < ⟪tangent (endAngle N), z⟫_ℝ := by
  rw [inner_coordinates]
  change _ < -y (normal (endAngle N)) * x z + x (normal (endAngle N)) * y z
  rw [neg_mul, add_comm, ← sub_eq_add_neg]
  exact sub_lt_sub (mul_lt_mul_of_pos hf.end_x_lo hy (by norm_num) (ha.trans hy))
    (mul_lt_mul_of_pos' hf.end_y.2 hx.2 hx.1 (by norm_num))

theorem arc_nearest {z : Pt} (hx : 0 < x z) (hy : 0 < y z)
    (hdet : 0 < ⟪tangent (endAngle N), z⟫_ℝ)
    (hX : X ∈ arc N) (hne : X ≠ normal (endAngle N)) :
    dist (normal (endAngle N)) z < dist X z := by
  obtain ⟨θ, hθ, rfl⟩ := hX
  obtain ⟨hl, hu⟩ := angle_bounds N
  exact dist_normal_lt hx hy hdet
    ⟨hu.1, by linarith only [hu.2, one_le_pi_div_two]⟩
    ⟨by linarith only [hl.1, hθ.1, one_le_pi_div_two],
      hθ.2.lt_of_ne fun e => hne (congrArg normal e)⟩

theorem power_lt_on_arc {D : Disk} (hx : 0 < x D.center) (hy : 0 < y D.center)
    (hdet : 0 < ⟪tangent (endAngle N), D.center⟫_ℝ)
    (hX : X ∈ arc N) (hne : X ≠ normal (endAngle N)) :
    D.power (normal (endAngle N)) < D.power X := by
  rw [Disk.power, Disk.power, sub_lt_sub_iff_right, sq_lt_sq₀ dist_nonneg dist_nonneg]
  exact arc_nearest N hx hy hdet hX hne

end Switch

theorem PositiveRun.Incoming.long_x_lt (hr : R.Incoming N) (ha : -N.H ≤ R.a)
    (ht : t ∈ Icc R.a R.g) : x (R.site .long t) < 544 / 1000 := by
  have hx := (((hr.toAnchored.shape ha).site_x_strictMonoOn .long).monotoneOn.mapsTo_Icc ht).2
  rw [hr.long_end] at hx
  exact hx.trans_lt (start_x_lt N)

theorem PositiveRun.conj_contacts (R : PositiveRun) (hs : s ∈ Icc R.a R.g) :
    Disjoint (conjDisk (R.disk s)).openDisk (conjPt '' R.sites) ∧
      (conjDisk (R.disk s)).closedDisk ∩ (conjPt '' R.sites) =
        {conjPt (R.site .short s), conjPt (R.site .long s)} := by
  have ho : conjPt ⁻¹' (conjDisk (R.disk s)).openDisk = (R.disk s).openDisk := by
    ext X
    rw [mem_preimage, ← Disk.power_neg_iff, conjDisk_power, Disk.power_neg_iff]
  have hc : conjPt ⁻¹' (conjDisk (R.disk s)).closedDisk = (R.disk s).closedDisk := by
    ext X
    rw [mem_preimage, ← Disk.power_nonpos_iff, conjDisk_power, Disk.power_nonpos_iff]
  rw [Set.disjoint_image_right, ho, ← image_preimage_inter, hc,
    R.closedDisk_inter_sites hs, image_pair]
  exact ⟨R.disjoint_openDisk_sites hs, rfl⟩

namespace UnitPeriod

variable (P : UnitPeriod N)

theorem start_power (hs : s ∈ Icc P.U.a P.U.g)
    (hX : X = apex N ∨ X = normal (endAngle N)) :
    0 ≤ (conjDisk (P.U.disk s)).power X ∧
      ((conjDisk (P.U.disk s)).power X = 0 ↔ s = P.U.a) := by
  obtain ⟨i, rfl⟩ : ∃ i, conjPt (P.U.site i P.U.a) = X := by
    rcases hX with rfl | rfl
    · exact ⟨.long, P.long_start⟩
    · exact ⟨.short, P.short_start⟩
  have ha := left_mem_Icc.mpr P.U.ordered.le
  rw [conjDisk_power]
  refine ⟨P.U.power_nonneg i hs ha, ?_, ?_⟩
  · intro hz
    exact by_contra fun hne => (P.U.power_pos_of_ne i hs ha (Ne.symm hne)).ne' hz
  · rintro rfl
    exact P.U.power_self i ha

namespace Tests

variable {P} (h : P.Tests τ)
include h

theorem outgoing_det_pos (hs : s ∈ Icc P.U.a P.U.g) :
    0 < ⟪tangent (endAngle N), conjPt (P.U.disk s).center⟫_ℝ := by
  have hb := h.run_bounds hs
  have hx := lt_trans (by norm_num : (0 : ℝ) < 888 / 1000) hb.center_x.1
  exact lt_trans (by norm_num)
    (det_lower N h.fan ⟨hx, hb.center_x.2⟩ hb.center_y.1 (by norm_num))

theorem outgoing_arc_power_pos (hs : s ∈ Icc P.U.a P.U.g)
    (hX : X ∈ arc N) (hne : X ≠ normal (endAngle N)) :
    0 < (conjDisk (P.U.disk s)).power X := by
  have hb := h.run_bounds hs
  exact (P.start_power hs (Or.inr rfl)).1.trans_lt (power_lt_on_arc N
    (lt_trans (by norm_num) hb.center_x.1) (lt_trans (by norm_num) hb.center_y.1)
    (h.outgoing_det_pos hs) hX hne)

theorem backward_direction_pos (hs : s ∈ Icc P.U.a P.U.g) {α : ℝ}
    (hsin : sin α < 34 / 100) (hcos : 93 / 100 < cos α) :
    0 < ⟪tangent α, apex N - conjPt (P.U.disk s).center⟫_ℝ := by
  have hb := h.run_bounds hs
  let o := conjPt (P.U.disk s).center
  have hx : 0 < x (apex N) - x o := by
    unfold o
    linarith only [h.fan.apex_x_lo, hb.center_x.2]
  have hdx : x (apex N) - x o < 910 / 1000 - 888 / 1000 := by
    unfold o
    linarith only [apex_x_lt N h.fan, hb.center_x.1]
  have hdy : 4153 / 10000 - 376 / 1000 < y (apex N) - y o :=
    sub_lt_sub h.fan.apex_y.1 hb.center_y.2
  rw [inner_coordinates]
  change 0 < -sin α * (x (apex N) - x o) + cos α * (y (apex N) - y o)
  linarith only [mul_lt_mul_of_pos' hsin hdx hx (by norm_num),
    mul_lt_mul_of_pos' hcos hdy (by norm_num) (lt_trans (by norm_num) hcos)]

variable (hr : R.Incoming N) (ha : -N.H ≤ R.a)
include hr ha

theorem outgoing_long_power_pos (hs : s ∈ Icc P.U.a P.U.g) (ht : t ∈ Icc R.a R.g) :
    0 < (conjDisk (P.U.disk s)).power (R.site .long t) := by
  have hb := h.run_bounds hs
  apply power_pos_of_left
  change _ < x (conjPt (P.U.disk s).center) - (P.U.disk s).radius
  linarith only [hr.long_x_lt ha ht, hb.center_x.1, hb.radius]

theorem outgoing_short_power_lt (hs : s ∈ Icc P.U.a P.U.g) (ht : t ∈ Ico R.a R.g) :
    (conjDisk (P.U.disk s)).power (apex N) <
      (conjDisk (P.U.disk s)).power (R.site .short t) := by
  apply power_lt_of_inner_pos
  rw [← hr.short_end]
  refine R.short_backward_projection_pos ht fun w hw => ?_
  rw [hr.short_end]
  obtain ⟨_, hsin, hcos, _⟩ := (hr.toAnchored.shape ha).angles w hw
  exact h.backward_direction_pos hs hsin hcos

theorem outgoing_short_power_pos (hs : s ∈ Icc P.U.a P.U.g) (ht : t ∈ Ico R.a R.g) :
    0 < (conjDisk (P.U.disk s)).power (R.site .short t) :=
  (P.start_power hs (Or.inl rfl)).1.trans_lt (h.outgoing_short_power_lt hr ha hs ht)

theorem outgoing_power (hs : s ∈ Icc P.U.a P.U.g)
    (hX : X ∈ R.sites ∪ insert (apex N) (arc N)) :
    0 ≤ (conjDisk (P.U.disk s)).power X ∧
      ((conjDisk (P.U.disk s)).power X = 0 ↔
        s = P.U.a ∧ (X = apex N ∨ X = normal (endAngle N))) := by
  by_cases hj : X = apex N ∨ X = normal (endAngle N)
  · obtain ⟨hn, hz⟩ := P.start_power hs hj
    exact ⟨hn, hz.trans (and_iff_left hj).symm⟩
  have hp : 0 < (conjDisk (P.U.disk s)).power X := by
    obtain ⟨he, hd⟩ := not_or.mp hj
    rcases hX with hX | rfl | hX
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hX
      cases i with
      | long => exact h.outgoing_long_power_pos hr ha hs ht
      | short =>
        have hlt := ht.2.lt_of_ne fun e => he (e ▸ hr.short_end)
        exact h.outgoing_short_power_pos hr ha hs ⟨ht.1, hlt⟩
    · exact (he rfl).elim
    · exact h.outgoing_arc_power_pos hs hX hd
  exact ⟨hp.le, iff_of_false hp.ne' (fun he => hj he.2)⟩

theorem outgoing_disk_contacts (hs : s ∈ Icc P.U.a P.U.g) :
    Disjoint (conjDisk (P.U.disk s)).openDisk (R.sites ∪ insert (apex N) (arc N)) ∧
      (conjDisk (P.U.disk s)).closedDisk ∩ (R.sites ∪ insert (apex N) (arc N)) =
        if s = P.U.a then {apex N, normal (endAngle N)} else ∅ := by
  refine ⟨Set.disjoint_left.mpr fun _ hd hX =>
    (h.outgoing_power hr ha hs hX).1.not_gt ((Disk.power_neg_iff ..).mpr hd), ?_⟩
  ext X
  have hm : X ∈ (if s = P.U.a then {apex N, normal (endAngle N)} else (∅ : Set Pt)) ↔
      s = P.U.a ∧ (X = apex N ∨ X = normal (endAngle N)) := by
    by_cases he : s = P.U.a <;> simp [he]
  rw [hm, mem_inter_iff, ← Disk.power_nonpos_iff]
  constructor
  · rintro ⟨hd, hX⟩
    obtain ⟨hn, hz⟩ := h.outgoing_power hr ha hs hX
    exact hz.mp (le_antisymm hd hn)
  · intro he
    have hX : X ∈ R.sites ∪ insert (apex N) (arc N) := by
      right
      rcases he.2 with rfl | rfl
      · exact mem_insert ..
      · exact mem_insert_of_mem _ (end_mem_arc N)
    exact ⟨((h.outgoing_power hr ha hs hX).2.mpr he).le, hX⟩

theorem outgoing_run_contacts (hs : s ∈ Icc P.U.a P.U.g) :
    Disjoint (conjDisk (P.U.disk s)).openDisk (R.sites ∪ P.sites) ∧
      (conjDisk (P.U.disk s)).closedDisk ∩ (R.sites ∪ P.sites) =
        {conjPt (P.U.site .short s), conjPt (P.U.site .long s)} := by
  obtain ⟨hd, hc⟩ := h.outgoing_disk_contacts hr ha hs
  obtain ⟨hu, hp⟩ := P.U.conj_contacts hs
  rw [sites, ← insert_union, ← union_assoc, Set.disjoint_union_right,
    inter_union_distrib_left, hc, hp]
  refine ⟨⟨hd, hu⟩, ?_⟩
  by_cases he : s = P.U.a
  · rw [ite_eq_left he, he, P.short_start, P.long_start, pair_comm (apex N), union_self]
  · rw [ite_eq_right he, empty_union]

end Tests
end UnitPeriod
end DelaunayChains.LabelExtension
