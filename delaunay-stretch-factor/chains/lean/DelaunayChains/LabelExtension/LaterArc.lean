import DelaunayChains.LabelExtension.IncomingFrame
import DelaunayChains.LabelExtension.LaterCenters

noncomputable section

namespace DelaunayChains.LabelExtension.UnitPeriod

open Set Switch

variable {N : LimitFigureBounds} {τ d X : Pt} {κ t : ℝ} {D : Disk} {l : ℕ}
  (P : UnitPeriod N)

namespace Tests

variable {P} (h : P.Tests τ) (hk : PeriodScaleBounds κ)
include h hk

theorem forward_disk_power_pos_before_end {R : PositiveRun} (hr : R.Incoming N)
    (ha : -N.H ≤ R.a) (l : ℕ) (hD : D ∈ P.disks) (i : RunSite) (ht : t ∈ Ico R.a R.g) :
    0 < (periodDisk τ hk.pos l D).power (R.site i t) := by
  cases l with
  | zero =>
    rw [periodDisk_zero]
    rcases hD with rfl | ⟨s, hs, rfl⟩
    · exact hr.power_pos i ht
    · cases i with
      | short => exact h.outgoing_short_power_pos hr ha hs ht
      | long => exact h.outgoing_long_power_pos hr ha hs (Ico_subset_Icc_self ht)
  | succ m =>
    exact h.later_incoming_power_pos hk (Nat.succ_pos m) hr ha hD
      (mem_iUnion.mpr ⟨i, t, Ico_subset_Icc_self ht, rfl⟩)

variable (hj : P.Joins τ d κ)
include hj

theorem later_end_power_pos (hl : 1 ≤ l) (hD : D ∈ P.disks) :
    0 < (periodDisk τ hk.pos l D).power (normal (endAngle N)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hr := P.next_incoming hk.pos hj.short_end hj.long_end
  have ha : -N.H ≤ P.U.a := by
    linarith only [N.hH_bounds.1, (P.anchored.shape_U P.start).2]
  rw [periodDisk_add, ← P.short_start, ← P.periodMap_next_site hk.pos hj.fixed,
    periodDisk_power_pos_iff]
  exact h.forward_disk_power_pos_before_end hk hr ha m hD .short ⟨le_rfl, P.U.ordered⟩

theorem later_arc_power_pos (hl : 1 ≤ l) (hD : D ∈ P.disks) (hX : X ∈ arc N) :
    0 < (periodDisk τ hk.pos l D).power X := by
  have hp := h.later_end_power_pos hk hj hl hD
  rcases eq_or_ne X (normal (endAngle N)) with rfl | hne
  · exact hp
  · exact hp.trans (h.later_arc_power_lt hk hj.fixed hl hD hX hne)

theorem later_fan_power_pos (hl : 1 ≤ l) (hD : D ∈ P.disks)
    (hX : X ∈ insert (apex N) (arc N)) : 0 < (periodDisk τ hk.pos l D).power X := by
  rcases hX with rfl | hX
  · exact h.later_apex_power_pos hk hl hD
  · exact h.later_arc_power_pos hk hj hl hD hX

theorem later_fan_disjoint (hl : 1 ≤ l) (hD : D ∈ P.disks) :
    Disjoint (periodDisk τ hk.pos l D).closedDisk (insert (apex N) (arc N)) :=
  Set.disjoint_left.mpr fun _ hd hX =>
    (h.later_fan_power_pos hk hj hl hD hX).not_ge ((Disk.power_nonpos_iff ..).mpr hd)

theorem later_incoming_fan_disjoint {R : PositiveRun} (hr : R.Incoming N) (ha : -N.H ≤ R.a)
    (hl : 1 ≤ l) (hD : D ∈ P.disks) :
    Disjoint (periodDisk τ hk.pos l D).closedDisk (R.sites ∪ insert (apex N) (arc N)) :=
  Set.disjoint_union_right.mpr
    ⟨h.later_incoming_disjoint hk hl hr ha hD, h.later_fan_disjoint hk hj hl hD⟩

theorem earlier_fan_disjoint {i : ℕ} (hi : i < l) (hD : D ∈ P.disks) :
    Disjoint (periodDisk τ hk.pos l D).closedDisk
      (periodMap τ κ i '' insert (apex N) (arc N)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [Nat.add_assoc, periodDisk_add]
  refine Set.disjoint_left.mpr ?_
  rintro _ hd ⟨X, hX, rfl⟩
  exact Set.disjoint_left.mp (h.later_fan_disjoint hk hj (Nat.succ_pos m) hD)
    ((mem_periodDisk_closedDisk_iff ..).mp hd) hX

end Tests
end DelaunayChains.LabelExtension.UnitPeriod
