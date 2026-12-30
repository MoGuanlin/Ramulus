import DelaunayChains.LabelExtension.RightCenters
import DelaunayChains.LabelExtension.LaterArc

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set
open scoped InnerProductSpace

variable {X z : Pt} {D : Disk}

namespace Central

variable (N : LimitFigureBounds)

theorem arc_x_lt (hX : X ∈ arc N) (hne : X ≠ endpoint N) : x X < x (endpoint N) := by
  obtain ⟨s, hs, rfl⟩ := hX
  have hs' : s < 2 * N.H := hs.2.lt_of_ne fun e => hne (congrArg point e)
  exact arc_x_strictMonoOn N hs (right_mem_Icc.mpr (hs.1.trans hs.2)) hs'

theorem endpoint_y_le (hX : X ∈ arc N) : y (endpoint N) ≤ y X := by
  obtain ⟨s, hs, rfl⟩ := hX
  rw [endpoint, y_point, y_point, ← cos_abs s]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith only [angle_lt N, pi_pos]) (abs_le.mpr hs)

theorem arc_nearest (hx : 0 < x z) (hy : y z < 0) (hX : X ∈ arc N) (hne : X ≠ endpoint N) :
    dist (endpoint N) z < dist X z := by
  have hi : ⟪X, z⟫_ℝ < ⟪endpoint N, z⟫_ℝ := by
    rw [inner_coordinates, inner_coordinates]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right (arc_x_lt N hX hne) hx)
      (mul_le_mul_of_nonpos_right (endpoint_y_le N hX) hy.le)
  have hn : ‖X‖ = 1 := by
    obtain ⟨s, _, rfl⟩ := hX
    exact norm_tangent _
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
    norm_sub_sq_real, norm_sub_sq_real, hn, show ‖endpoint N‖ = 1 from norm_tangent _]
  linarith only [hi]

theorem power_lt_on_arc (hx : 0 < x D.center) (hy : y D.center < 0)
    (hX : X ∈ arc N) (hne : X ≠ endpoint N) : D.power (endpoint N) < D.power X := by
  rw [Disk.power, Disk.power, sub_lt_sub_iff_right, sq_lt_sq₀ dist_nonneg dist_nonneg]
  exact arc_nearest N hx hy hX hne

theorem contacts_of_starts (hx : 0 < x D.center) (hy : y D.center < 0)
    (hp : ∀ V ∈ ({endpoint N, apex} : Set Pt), 0 ≤ D.power V) :
    Disjoint D.openDisk (sites N) ∧
      D.closedDisk ∩ sites N = D.closedDisk ∩ {endpoint N, apex} := by
  have hc {X : Pt} (hX : X ∈ sites N) (hd : X ∈ D.closedDisk) :
      X ∈ ({endpoint N, apex} : Set Pt) := by
    rcases hX with rfl | hX
    · exact mem_insert_of_mem _ (mem_singleton _)
    rcases eq_or_ne X (endpoint N) with rfl | hne
    · exact mem_insert ..
    have hpos := (hp _ (mem_insert ..)).trans_lt (power_lt_on_arc N hx hy hX hne)
    exact (hpos.not_ge ((Disk.power_nonpos_iff ..).mpr hd)).elim
  constructor
  · exact Set.disjoint_left.mpr fun X hd hX =>
      (hp X (hc hX (Metric.ball_subset_closedBall hd))).not_gt ((Disk.power_neg_iff ..).mpr hd)
  · exact Subset.antisymm (fun _ h => ⟨h.1, hc h.2 h.1⟩)
      (inter_subset_inter_right _ (starts_subset N))

theorem disjoint_of_starts (hx : 0 < x D.center) (hy : y D.center < 0)
    (hp : ∀ V ∈ ({endpoint N, apex} : Set Pt), 0 < D.power V) :
    Disjoint D.closedDisk (sites N) := by
  rw [Set.disjoint_iff_inter_eq_empty, (contacts_of_starts N hx hy (fun V hv => (hp V hv).le)).2]
  exact (Set.disjoint_left.mpr fun V hd hv =>
    (hp V hv).not_ge ((Disk.power_nonpos_iff ..).mpr hd)).inter_eq

end Central

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) {s t κ : ℝ} {τ : Pt} {P : UnitPeriod N}

theorem start_site (hX : X ∈ ({Central.endpoint N, Central.apex} : Set Pt)) :
    ∃ i, M.run.site i M.run.a = X := by
  simp only [mem_insert_iff, mem_singleton_iff] at hX
  rcases hX with rfl | rfl
  · exact ⟨.short, M.short_start⟩
  · exact ⟨.long, M.long_start⟩

theorem initial_central_contacts :
    Disjoint (M.run.disk M.run.a).openDisk (Central.sites N) ∧
      (M.run.disk M.run.a).closedDisk ∩ Central.sites N = {Central.endpoint N, Central.apex} := by
  have ha := left_mem_Icc.mpr M.run.ordered.le
  have hp (V : Pt) (hv : V ∈ ({Central.endpoint N, Central.apex} : Set Pt)) :
      (M.run.disk M.run.a).power V = 0 := by
    obtain ⟨i, rfl⟩ := M.start_site hv
    exact M.run.power_self i ha
  obtain ⟨hx, hy⟩ := M.main_center_signs ha
  obtain ⟨hd, hc⟩ := Central.contacts_of_starts N hx hy (fun V hv => (hp V hv).ge)
  refine ⟨hd, hc.trans (inter_eq_right.mpr ?_)⟩
  exact fun V hv => (Disk.power_nonpos_iff ..).mp (hp V hv).le

theorem main_central_disjoint (hs : s ∈ Ioc M.run.a M.run.g) :
    Disjoint (M.run.disk s).closedDisk (Central.sites N) := by
  have hm := Ioc_subset_Icc_self hs
  obtain ⟨hx, hy⟩ := M.main_center_signs hm
  refine Central.disjoint_of_starts N hx hy fun V hv => ?_
  obtain ⟨i, rfl⟩ := M.start_site hv
  exact M.run.power_pos_of_ne i hm (left_mem_Icc.mpr M.run.ordered.le) hs.1.ne

variable (h : P.Tests τ) (hk : PeriodScaleBounds κ)
include h hk

theorem period_power_pos_before_end (l : ℕ) (hD : D ∈ P.disks) (i : RunSite)
    (ht : t ∈ Ico M.run.a M.run.g) :
    0 < (M.placeDisk (periodDisk τ hk.pos l D)).power (M.run.site i t) := by
  have hp := h.forward_disk_power_pos_before_end hk M.incoming M.start.ge l hD i ht
  rw [← M.placeDisk_power_pos_iff, M.place_inFrame_site] at hp
  exact hp

variable (ho : PlacementBounds M.origin M.scale)
include ho

theorem period_central_disjoint (l : ℕ) (hD : D ∈ P.disks) :
    Disjoint (M.placeDisk (periodDisk τ hk.pos l D)).closedDisk (Central.sites N) := by
  obtain ⟨hx, hy⟩ := M.period_center_signs h hk ho l hD
  refine Central.disjoint_of_starts N hx hy fun V hv => ?_
  obtain ⟨i, rfl⟩ := M.start_site hv
  exact M.period_power_pos_before_end h hk l hD i ⟨le_rfl, M.run.ordered⟩

open scoped Classical in
theorem right_central_contacts (hD : D ∈ M.rightDisks P τ hk.pos) :
    Disjoint D.openDisk (Central.sites N) ∧
      D.closedDisk ∩ Central.sites N =
        if D = M.run.disk M.run.a then {Central.endpoint N, Central.apex} else ∅ := by
  by_cases he : D = M.run.disk M.run.a
  · rw [ite_eq_left he, he]
    exact M.initial_central_contacts
  have hd : Disjoint D.closedDisk (Central.sites N) := by
    rcases hD with ⟨s, hs, rfl⟩ | hl
    · have hne : M.run.a ≠ s := fun e => he (congrArg M.run.disk e.symm)
      exact M.main_central_disjoint ⟨hs.1.lt_of_ne hne, hs.2⟩
    obtain ⟨l, B, hB, rfl⟩ := mem_iUnion.mp hl
    exact M.period_central_disjoint h hk ho l hB
  rw [ite_eq_right he]
  exact ⟨hd.mono_left Metric.ball_subset_closedBall, hd.inter_eq⟩

theorem right_central_power (hD : D ∈ M.rightDisks P τ hk.pos) (hX : X ∈ Central.sites N) :
    0 ≤ D.power X ∧ (D.power X = 0 ↔
      D = M.run.disk M.run.a ∧ (X = Central.endpoint N ∨ X = Central.apex)) := by
  obtain ⟨hd, hc⟩ := M.right_central_contacts h hk ho hD
  have hn : 0 ≤ D.power X := le_of_not_gt fun hneg =>
    Set.disjoint_left.mp hd ((Disk.power_neg_iff ..).mp hneg) hX
  have hm : D.power X = 0 ↔ X ∈ D.closedDisk ∩ Central.sites N := by
    rw [mem_inter_iff, and_iff_left hX, ← Disk.power_nonpos_iff]
    exact ⟨fun he => he.le, fun he => le_antisymm he hn⟩
  refine ⟨hn, ?_⟩
  rw [hm, hc]
  by_cases he : D = M.run.disk M.run.a <;> simp [he]

end MainRun
end DelaunayChains.LabelExtension
