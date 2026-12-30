import DelaunayChains.LabelExtension.OppositeArm
import DelaunayChains.LabelExtension.PeriodJoins

noncomputable section

namespace DelaunayChains.LabelExtension

open Set

variable {N : LimitFigureBounds} {P : UnitPeriod N} {κ s t : ℝ} {τ z X Y : Pt}

theorem Central.star_sites (N : LimitFigureBounds) : starPt '' sites N = sites N :=
  Subset.antisymm (image_subset_iff.mpr fun _ hx => star_mem N hx)
    fun X hx => ⟨_, star_mem N hx, starPt_starPt X⟩

namespace MainRun

variable (M : MainRun N)

theorem place_injective : Function.Injective M.place := by
  intro z w he
  rwa [← dist_eq_zero, M.dist_place, mul_eq_zero_iff_left M.scale_pos.ne', dist_eq_zero] at he

theorem main_eq_apex_iff {i : RunSite} (hs : s ∈ Icc M.run.a M.run.g) :
    M.run.site i s = Central.apex ↔ i = .long ∧ s = M.run.a := by
  rw [← M.long_start, M.run.site_eq_site_iff hs (left_mem_Icc.mpr M.run.ordered.le)]

theorem main_eq_arc_iff {i : RunSite} (hs : s ∈ Icc M.run.a M.run.g)
    (ht : t ∈ Icc (-(2 * N.H)) (2 * N.H)) :
    M.run.site i s = Central.point t ↔ i = .short ∧ s = M.run.a ∧ t = 2 * N.H := by
  constructor
  · intro he
    have hz := Central.power_eq_zero N (mem_insert_of_mem _ ⟨t, ht, he.symm⟩)
    have ha := hs.1.eq_or_lt.resolve_right fun hlt => (M.main_power_pos i ⟨hlt, hs.2⟩).ne' hz
    subst s
    cases i with
    | short =>
      exact ⟨rfl, rfl, Central.arc_injOn N ht (right_mem_Icc.mpr (ht.1.trans ht.2))
        (he.symm.trans M.short_start)⟩
    | long => exact (Central.apex_notMem_arc N ⟨t, ht, he.symm.trans M.long_start⟩).elim
  · rintro ⟨rfl, rfl, rfl⟩
    exact M.short_start

variable (h : P.Tests τ) (hk : PeriodScaleBounds κ)
include h hk

theorem main_eq_forward_iff (i : RunSite) (hs : s ∈ Icc M.run.a M.run.g)
    (hz : z ∈ P.forwardSites τ κ) :
    M.run.site i s = M.place z ↔ s = M.run.g ∧ z = Switch.entry N i := by
  rw [← M.place_inFrame_site, M.place_injective.eq_iff]
  exact h.incoming_eq_forward_iff hk M.incoming i hs hz

theorem main_eq_level_iff (i : RunSite) (hs : s ∈ Icc M.run.a M.run.g)
    (l : ℕ) (hz : z ∈ P.sites) :
    M.run.site i s = M.place (periodMap τ κ l z) ↔
      s = M.run.g ∧ l = 0 ∧ z = Switch.entry N i := by
  have hf : periodMap τ κ l z ∈ P.forwardSites τ κ :=
    mem_insert_of_mem _ (mem_iUnion.mpr ⟨l, mem_image_of_mem _ hz⟩)
  rw [M.main_eq_forward_iff h hk i hs hf, h.periodMap_eq_entry_iff hk i hz]

theorem main_inter_forwardSites :
    M.run.sites ∩ M.place '' P.forwardSites τ κ =
      {M.place (Switch.apex N), M.place (normal (Switch.startAngle N))} := by
  rw [← M.place_inFrame_sites, ← image_inter M.place_injective,
    h.incoming_inter_forwardSites hk M.incoming, image_pair]

theorem main_disjoint_laterSites : Disjoint M.run.sites (M.place '' P.laterSites τ κ) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ hx ⟨z, hz, rfl⟩
  obtain ⟨i, s, hs, he⟩ := mem_iUnion.mp hx
  have hf : z ∈ P.forwardSites τ κ := by rw [UnitPeriod.forwardSites_eq]; exact Or.inr hz
  have he' := ((M.main_eq_forward_iff h hk i hs hf).mp he).2
  exact Set.disjoint_left.mp (h.fan_disjoint_laterSites hk) (Switch.entry_mem_fan N i) (he' ▸ hz)

theorem central_inter_arm :
    Central.sites N ∩ M.arm P τ κ = {Central.endpoint N, Central.apex} := by
  rw [← (Central.contacts N).2, inter_comm unitDisk.closedDisk, inter_assoc,
    (M.arm_contacts h hk).2, inter_eq_self_of_subset_right (Central.starts_subset N)]

theorem central_inter_star_arm :
    Central.sites N ∩ starPt '' M.arm P τ κ = {Central.point (-(2 * N.H)), Central.apex} := by
  rw [← Central.star_sites N, ← image_inter starPt.injective, M.central_inter_arm h hk,
    image_pair, Central.star_apex, Central.endpoint, Central.star_point]

theorem arm_eq_star_iff (ho : PlacementBounds M.origin M.scale)
    (hx : X ∈ M.arm P τ κ) (hy : Y ∈ M.arm P τ κ) :
    X = starPt Y ↔ X = Central.apex ∧ Y = Central.apex := by
  constructor
  · rintro rfl
    have he : starPt Y ∈ M.arm P τ κ ∩ starPt '' M.arm P τ κ :=
      ⟨hx, mem_image_of_mem _ hy⟩
    rw [M.arm_inter_star h hk ho, mem_singleton_iff] at he
    exact ⟨he, starPt.injective (he.trans Central.star_apex.symm)⟩
  · rintro ⟨rfl, rfl⟩
    exact Central.star_apex.symm

end MainRun
end DelaunayChains.LabelExtension
