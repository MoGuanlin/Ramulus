import DelaunayChains.LabelExtension.PeriodBounds
import DelaunayChains.LabelExtension.SwitchChord

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set Switch
open scoped InnerProductSpace

variable {N : LimitFigureBounds} {R : PositiveRun} {s : ℝ}

def Switch.u (N : LimitFigureBounds) : ℝ := N.g_star + N.q_star - N.wfun N.q_star

private theorem join_contacts (f : Pt → Pt) {θ φ : ℝ} (hs : s ∈ Icc R.a R.g)
    (hA : f (R.site .short s) = normal θ) (hY : f (R.site .long s) = normal φ)
    (hpos : ∀ i x, x ∈ Icc R.a R.g → x ≠ s → 0 < unitDisk.power (f (R.site i x))) :
    Disjoint unitDisk.openDisk (f '' R.sites) ∧
      unitDisk.closedDisk ∩ (f '' R.sites) = {normal θ, normal φ} := by
  have hz (i : RunSite) : unitDisk.power (f (R.site i s)) = 0 := by
    cases i <;> simp only [hA, hY, unitDisk_power_normal]
  have hm (i : RunSite) : f (R.site i s) ∈ unitDisk.closedDisk ∩ (f '' R.sites) :=
    ⟨(Disk.power_nonpos_iff ..).mp (hz i).le,
      mem_image_of_mem f (mem_iUnion.mpr ⟨i, s, hs, rfl⟩)⟩
  constructor
  · refine Set.disjoint_left.mpr ?_
    rintro _ hd ⟨X, hX, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hX
    have hneg := (Disk.power_neg_iff ..).mpr hd
    rcases eq_or_ne x s with rfl | hne
    · exact hneg.ne (hz i)
    · exact hneg.not_ge (hpos i x hx hne).le
  · apply Subset.antisymm
    · rintro _ ⟨hd, X, hX, rfl⟩
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hX
      have he : x = s := by_contra fun hne =>
        (hpos i x hx hne).not_ge ((Disk.power_nonpos_iff ..).mpr hd)
      subst x
      cases i <;> simp [hA, hY]
    · rw [pair_subset_iff, ← hA, ← hY]
      exact ⟨hm .short, hm .long⟩

structure PositiveRun.Incoming (R : PositiveRun) (N : LimitFigureBounds) : Prop
    extends R.Anchored N where
  short_end : R.site .short R.g = apex N
  long_end : R.site .long R.g = normal (startAngle N)

namespace PositiveRun.Incoming

variable (h : R.Incoming N)
include h

theorem end_chord :
    (R.disk R.g).radius * R.t R.g = sin N.q_star ∧
      (R.disk R.g).center = centerCoeff N.q_star (arcsin (R.t R.g)) • normal N.g_star := by
  rw [← h.finish]
  apply R.unit_chord (right_mem_Icc.mpr R.ordered.le)
  · rw [h.short_end, h.finish]; rfl
  · rw [h.long_end, h.finish]; rfl

theorem coeff_neg : centerCoeff N.q_star (arcsin (R.t R.g)) < 0 := by
  have hg := right_mem_Icc.mpr R.ordered.le
  refine centerCoeff_neg (lt_trans (by norm_num) (R.angle_bounds hg).1) ?_ ?_
  · rw [h.profile hg, h.finish]
    exact N.hgeom_p_at_g
  · have hq : |N.q_star - q0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1.2
    rw [abs_le, q0_center] at hq
    linarith only [hq.2, one_le_pi_div_two]

theorem power_sub (X : Pt) :
    unitDisk.power X - (R.disk R.g).power X =
      2 * (centerCoeff N.q_star (arcsin (R.t R.g)) * ⟪X - apex N, normal N.g_star⟫_ℝ) := by
  have he := R.power_self .short (right_mem_Icc.mpr R.ordered.le)
  rw [h.short_end] at he
  have hE : unitDisk.power (apex N) = 0 := unitDisk_power_normal _
  rw [unitDisk_power_sub hE he, h.end_chord.2, real_inner_smul_right]

theorem projection_neg (i : RunSite) (hs : s ∈ Ico R.a R.g) :
    ⟪R.site i s - apex N, normal N.g_star⟫_ℝ < 0 := by
  have hg := right_mem_Icc.mpr R.ordered.le
  rw [← h.short_end, ← h.finish, inner_sub_left, sub_neg, ← R.projection_eq i hg]
  exact R.projection_strictMonoOn i hg (Ico_subset_Icc_self hs) hg hs.2

theorem power_pos (i : RunSite) (hs : s ∈ Ico R.a R.g) :
    0 < unitDisk.power (R.site i s) := by
  have hg := right_mem_Icc.mpr R.ordered.le
  refine (R.power_nonneg i hg (Ico_subset_Icc_self hs)).trans_lt (sub_pos.mp ?_)
  rw [h.power_sub]
  exact mul_pos zero_lt_two (mul_pos_of_neg_of_neg h.coeff_neg (h.projection_neg i hs))

theorem contacts :
    Disjoint unitDisk.openDisk R.sites ∧
      unitDisk.closedDisk ∩ R.sites = {apex N, normal (startAngle N)} := by
  rw [← image_id R.sites]
  exact join_contacts (R := R) id (right_mem_Icc.mpr R.ordered.le) h.short_end h.long_end
    fun i _ hx hne => h.power_pos i ⟨hx.1, hx.2.lt_of_ne hne⟩

end PositiveRun.Incoming

namespace UnitPeriod

variable (P : UnitPeriod N)

theorem normal_start : conjPt (normal P.U.a) = normal (u N) := by
  rw [conjPt_normal, P.start, j_arg, u]
  congr 1
  ring

theorem start_chord :
    (P.U.disk P.U.a).radius * P.U.t P.U.a = sin (N.wfun N.q_star) ∧
      (conjDisk (P.U.disk P.U.a)).center =
        centerCoeff (N.wfun N.q_star) (arcsin (P.U.t P.U.a)) • normal (u N) := by
  have hA : P.U.site .short P.U.a = normal (P.U.a + N.wfun N.q_star) := by
    apply conjPt.injective
    rw [P.short_start, conjPt_normal, P.start, j_arg, endAngle]
    congr 1
    ring
  have hY : P.U.site .long P.U.a = normal (P.U.a - N.wfun N.q_star) := by
    apply conjPt.injective
    rw [P.long_start, conjPt_normal, P.start, j_arg, apex]
    congr 1
    ring
  obtain ⟨hr, hc⟩ := P.U.unit_chord (left_mem_Icc.mpr P.U.ordered.le) hA hY
  refine ⟨hr, ?_⟩
  rw [conjDisk, hc, map_smul, P.normal_start]

theorem coeff_pos : 0 < centerCoeff (N.wfun N.q_star) (arcsin (P.U.t P.U.a)) := by
  have ha := left_mem_Icc.mpr P.U.ordered.le
  refine centerCoeff_pos (lt_trans (by norm_num) (N.hstrip_w _ N.hrootA.2.1).1) ?_
    ((P.U.angle_bounds ha).2.trans (by linarith [pi_pos]))
  rw [P.anchored.profile ha, P.start]
  exact N.hgeom_p_at_j

theorem start_power_sub (X : Pt) :
    unitDisk.power X - (conjDisk (P.U.disk P.U.a)).power X =
      2 * (centerCoeff (N.wfun N.q_star) (arcsin (P.U.t P.U.a)) *
        ⟪X - normal (endAngle N), normal (u N)⟫_ℝ) := by
  have hd : (conjDisk (P.U.disk P.U.a)).power (normal (endAngle N)) = 0 := by
    rw [← P.short_start, conjDisk_power]
    exact P.U.power_self .short (left_mem_Icc.mpr P.U.ordered.le)
  rw [unitDisk_power_sub (unitDisk_power_normal _) hd, P.start_chord.2, real_inner_smul_right]

theorem projection_pos (i : RunSite) (hs : s ∈ Ioc P.U.a P.U.g) :
    0 < ⟪conjPt (P.U.site i s) - normal (endAngle N), normal (u N)⟫_ℝ := by
  have ha := left_mem_Icc.mpr P.U.ordered.le
  rw [← P.short_start, ← P.normal_start, ← map_sub, conjPt.inner_map_map,
    inner_sub_left, sub_pos, ← P.U.projection_eq i ha]
  exact P.U.projection_strictMonoOn i ha ha (Ioc_subset_Icc_self hs) hs.1

theorem power_pos (i : RunSite) (hs : s ∈ Ioc P.U.a P.U.g) :
    0 < unitDisk.power (conjPt (P.U.site i s)) := by
  have ha := left_mem_Icc.mpr P.U.ordered.le
  have hn := P.U.power_nonneg i ha (Ioc_subset_Icc_self hs)
  rw [← conjDisk_power] at hn
  refine hn.trans_lt (sub_pos.mp ?_)
  rw [P.start_power_sub]
  exact mul_pos zero_lt_two (mul_pos P.coeff_pos (P.projection_pos i hs))

theorem outgoing_contacts :
    Disjoint unitDisk.openDisk (conjPt '' P.U.sites) ∧
      unitDisk.closedDisk ∩ (conjPt '' P.U.sites) = {normal (endAngle N), apex N} :=
  join_contacts (R := P.U) conjPt (left_mem_Icc.mpr P.U.ordered.le) P.short_start P.long_start
    fun i _ hx hne => P.power_pos i ⟨hx.1.lt_of_ne hne.symm, hx.2⟩

theorem switch_contacts :
    Disjoint unitDisk.openDisk P.sites ∧
      unitDisk.closedDisk ∩ P.sites = insert (apex N) (arc N) := by
  have hz : ∀ X ∈ insert (apex N) (arc N), unitDisk.power X = 0 := by
    rintro _ (rfl | ⟨θ, _, rfl⟩) <;> exact unitDisk_power_normal _
  have hsub : insert (apex N) (arc N) ⊆ unitDisk.closedDisk :=
    fun _ hx => (Disk.power_nonpos_iff ..).mp (hz _ hx).le
  have hle := ((angle_bounds N).1.2.trans (angle_bounds N).2.1).le
  rw [sites, ← insert_union, Set.disjoint_union_right, inter_union_distrib_left,
    inter_eq_right.mpr hsub, P.outgoing_contacts.2]
  refine ⟨⟨Set.disjoint_left.mpr ?_, P.outgoing_contacts.1⟩, union_eq_self_of_subset_right ?_⟩
  · exact fun _ hd hx => ((Disk.power_neg_iff ..).mpr hd).ne (hz _ hx)
  · exact pair_subset_iff.mpr ⟨mem_insert_of_mem _ ⟨_, right_mem_Icc.mpr hle, rfl⟩,
      mem_insert ..⟩

theorem incident_contacts (h : R.Incoming N) :
    Disjoint unitDisk.openDisk (R.sites ∪ P.sites) ∧
      unitDisk.closedDisk ∩ (R.sites ∪ P.sites) = insert (apex N) (arc N) := by
  have hle := ((angle_bounds N).1.2.trans (angle_bounds N).2.1).le
  rw [Set.disjoint_union_right, inter_union_distrib_left, h.contacts.2, P.switch_contacts.2]
  refine ⟨⟨h.contacts.1, P.switch_contacts.1⟩, union_eq_self_of_subset_left ?_⟩
  exact pair_subset_iff.mpr ⟨mem_insert .., mem_insert_of_mem _ ⟨_, left_mem_Icc.mpr hle, rfl⟩⟩

end UnitPeriod
end DelaunayChains.LabelExtension
