import DelaunayChains.LabelExtension.MainRun
import DelaunayChains.LabelExtension.IncomingPower

noncomputable section

namespace DelaunayChains.LabelExtension.MainRun

open Set
open scoped InnerProductSpace

variable {N : LimitFigureBounds} (M : MainRun N) {X : Pt} {s : ℝ}

theorem initial_power_lt (hp : 0 < ⟪X - Central.endpoint N, normal M.run.a⟫_ℝ) :
    (M.run.disk M.run.a).power X < unitDisk.power X := by
  have hP := Central.power_eq_zero N (mem_insert_of_mem _ (Central.endpoint_mem_arc N))
  have hm := M.run.power_self .short (left_mem_Icc.mpr M.run.ordered.le)
  rw [M.short_start] at hm
  rw [← sub_pos, unitDisk_power_sub hP hm,
    M.anchored.initial_center M.start M.long_start M.start_radius, real_inner_smul_right]
  exact mul_pos zero_lt_two (mul_pos N.hgeom_init_center hp)

theorem main_projection_pos (i : RunSite) (hs : s ∈ Ioc M.run.a M.run.g) :
    0 < ⟪M.run.site i s - Central.endpoint N, normal M.run.a⟫_ℝ := by
  have ha := left_mem_Icc.mpr M.run.ordered.le
  rw [← M.short_start, inner_sub_left, sub_pos, ← M.run.projection_eq i ha]
  exact M.run.projection_strictMonoOn i ha ha (Ioc_subset_Icc_self hs) hs.1

theorem main_power_pos (i : RunSite) (hs : s ∈ Ioc M.run.a M.run.g) :
    0 < unitDisk.power (M.run.site i s) :=
  (M.run.power_nonneg i (left_mem_Icc.mpr M.run.ordered.le) (Ioc_subset_Icc_self hs)).trans_lt
    (M.initial_power_lt (M.main_projection_pos i hs))

theorem main_contacts :
    Disjoint unitDisk.openDisk M.run.sites ∧
      unitDisk.closedDisk ∩ M.run.sites = {Central.endpoint N, Central.apex} := by
  have hs := M.run.closedDisk_inter_sites (left_mem_Icc.mpr M.run.ordered.le)
  rw [M.short_start, M.long_start] at hs
  have hcases {X : Pt} (hX : X ∈ M.run.sites) :
      X ∈ ({Central.endpoint N, Central.apex} : Set Pt) ∨ 0 < unitDisk.power X := by
    obtain ⟨i, s, ht, rfl⟩ := mem_iUnion.mp hX
    rcases ht.1.eq_or_lt with he | he
    · subst s
      left
      cases i <;> simp [M.short_start, M.long_start]
    · exact Or.inr (M.main_power_pos i ⟨he, ht.2⟩)
  constructor
  · refine Set.disjoint_left.mpr fun X hd hX => ?_
    have hn := (Disk.power_neg_iff ..).mpr hd
    exact hn.ne (Central.power_eq_zero N (Central.starts_subset N
      ((hcases hX).resolve_right hn.asymm)))
  · apply Subset.antisymm
    · rintro X ⟨hd, hX⟩
      exact (hcases hX).resolve_right ((Disk.power_nonpos_iff ..).mpr hd).not_gt
    · refine subset_inter ((Central.starts_subset N).trans
        (inter_eq_right.mp (Central.contacts N).2)) ?_
      rw [← hs]
      exact inter_subset_right

variable (P : UnitPeriod N) (τ : Pt) (κ : ℝ)

def arm : Set Pt := M.run.sites ∪ M.place '' P.forwardSites τ κ

def sites : Set Pt := Central.sites N ∪ M.arm P τ κ ∪ starPt '' M.arm P τ κ

variable {P τ κ} (h : P.Tests τ) (hk : PeriodScaleBounds κ) {z : Pt}
include h hk

theorem forward_signs (hz : z ∈ P.forwardSites τ κ) :
    0 < ⟪M.place z - Central.endpoint N, normal M.run.a⟫_ℝ ∧
      0 ≤ (M.run.disk M.run.a).power (M.place z) := by
  have hZ : M.scale⁻¹ • (M.place z - M.origin) ∈ P.forwardSites τ κ := by
    rwa [M.unplace_place]
  have hp := h.incoming_projection_pos hk M.incoming hZ (s := M.run.a) ⟨le_rfl, M.run.ordered⟩
  have hd := h.incoming_power_nonneg hk M.incoming hZ (s := M.run.a) ⟨le_rfl, M.run.ordered.le⟩
  have hi := inv_pos.mpr M.scale_pos
  rw [M.run.inFrame_projection, mul_pos_iff_of_pos_left hi, M.short_start] at hp
  rw [M.run.inFrame_power, mul_nonneg_iff_of_pos_left (pow_pos hi 2)] at hd
  exact ⟨hp, hd⟩

theorem forward_power_pos (hz : z ∈ P.forwardSites τ κ) : 0 < unitDisk.power (M.place z) := by
  obtain ⟨hp, hd⟩ := M.forward_signs h hk hz
  exact hd.trans_lt (M.initial_power_lt hp)

theorem forward_disjoint : Disjoint unitDisk.closedDisk (M.place '' P.forwardSites τ κ) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ hd ⟨z, hz, rfl⟩
  exact (M.forward_power_pos h hk hz).not_ge ((Disk.power_nonpos_iff ..).mpr hd)

theorem arm_contacts :
    Disjoint unitDisk.openDisk (M.arm P τ κ) ∧
      unitDisk.closedDisk ∩ M.arm P τ κ = {Central.endpoint N, Central.apex} := by
  have hd := M.forward_disjoint h hk
  rw [arm, Set.disjoint_union_right, inter_union_distrib_left, M.main_contacts.2,
    hd.inter_eq, union_empty]
  exact ⟨⟨M.main_contacts.1, hd.mono_left Metric.ball_subset_closedBall⟩, rfl⟩

theorem central_right_contacts :
    Disjoint unitDisk.openDisk (Central.sites N ∪ M.arm P τ κ) ∧
      unitDisk.closedDisk ∩ (Central.sites N ∪ M.arm P τ κ) = Central.sites N := by
  obtain ⟨hd, hc⟩ := M.arm_contacts h hk
  rw [Set.disjoint_union_right, inter_union_distrib_left, (Central.contacts N).2, hc]
  exact ⟨⟨(Central.contacts N).1, hd⟩, union_eq_self_of_subset_right (Central.starts_subset N)⟩

theorem central_contacts :
    Disjoint unitDisk.openDisk (M.sites P τ κ) ∧
      unitDisk.closedDisk ∩ M.sites P τ κ = Central.sites N := by
  have ho : starPt ⁻¹' unitDisk.openDisk = unitDisk.openDisk := by
    ext X
    rw [mem_preimage, ← Disk.power_neg_iff, unitDisk_power_starPt, Disk.power_neg_iff]
  have hc : starPt ⁻¹' unitDisk.closedDisk = unitDisk.closedDisk := by
    ext X
    rw [mem_preimage, ← Disk.power_nonpos_iff, unitDisk_power_starPt, Disk.power_nonpos_iff]
  obtain ⟨hd, he⟩ := M.central_right_contacts h hk
  obtain ⟨ha, hp⟩ := M.arm_contacts h hk
  rw [sites, Set.disjoint_union_right, Set.disjoint_image_right, ho, inter_union_distrib_left,
    he, ← image_preimage_inter, hc, hp]
  exact ⟨⟨hd, ha⟩, union_eq_self_of_subset_right (image_subset_iff.mpr fun _ hX =>
    Central.star_mem N (Central.starts_subset N hX))⟩

end DelaunayChains.LabelExtension.MainRun
