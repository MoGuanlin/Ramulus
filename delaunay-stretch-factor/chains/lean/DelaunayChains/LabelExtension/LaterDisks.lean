import DelaunayChains.LabelExtension.OutgoingClearance
import DelaunayChains.LabelExtension.PeriodDisk

noncomputable section

namespace DelaunayChains.LabelExtension

open Set Switch

variable {N : LimitFigureBounds} {R : PositiveRun} {τ X : Pt} {D : Disk}
  {κ s t : ℝ} {l : ℕ}

theorem PositiveRun.Incoming.short_y_ge (hr : R.Incoming N) (ha : -N.H ≤ R.a)
    (ht : t ∈ Icc R.a R.g) : y (apex N) ≤ y (R.site .short t) := by
  rw [← hr.short_end]
  exact ((hr.toAnchored.shape ha).short_y_strictAntiOn.antitoneOn.mapsTo_Icc ht).1

private theorem y_le_disk_top (hX : X ∈ D.closedDisk) :
    y X ≤ y D.center + D.radius := by
  have hd : dist (y X) (y D.center) ≤ D.radius :=
    (PiLp.dist_apply_le X D.center 1).trans ((D.mem_closedDisk X).mp hX)
  rw [Real.dist_eq] at hd
  exact sub_le_iff_le_add'.mp (le_of_abs_le hd)

theorem PeriodTipBounds.switch_top_lt (ht : PeriodTipBounds τ) (hk : PeriodScaleBounds κ)
    (hl : 1 ≤ l) :
    y (periodMap τ κ l 0) + κ ^ l < 3644 / 10000 + 371 / 10000 * (1 + 3644 / 10000) := by
  have he : |y (periodMap τ κ l 0) - y τ| = κ ^ l * y τ := by
    rw [periodMap_zero_y_sub, abs_mul, abs_mul, abs_neg, abs_neg_one_pow,
      abs_of_pos (pow_pos hk.pos _), abs_of_pos ht.y_pos, one_mul]
  calc
    _ ≤ y τ + κ ^ l * (1 + y τ) := by linarith only [(le_abs_self _).trans_eq he]
    _ < _ := add_lt_add ht.ordinate.2 (mul_lt_mul_of_pos (hk.pow_lt hl)
      (add_lt_add_right ht.ordinate.2 1) (pow_pos hk.pos _) (by norm_num))

namespace UnitPeriod

variable (P : UnitPeriod N)

def disks : Set Disk :=
  insert unitDisk ((fun s => conjDisk (P.U.disk s)) '' Icc P.U.a P.U.g)

theorem unitDisk_mem_disks : unitDisk ∈ P.disks := mem_insert ..

theorem runDisk_mem_disks (hs : s ∈ Icc P.U.a P.U.g) : conjDisk (P.U.disk s) ∈ P.disks :=
  mem_insert_of_mem _ ⟨s, hs, rfl⟩

namespace Tests

variable {P} (h : P.Tests τ)
include h

theorem disk_bounds (hD : D ∈ P.disks) :
    dist D.center τ < 10025 / 10000 ∧ D.radius ≤ 1 := by
  rcases hD with rfl | ⟨s, hs, rfl⟩
  · exact ⟨by simpa only [unitDisk, dist_zero_left] using h.tip.norm_bounds.2, le_rfl⟩
  · have hb := h.run_bounds hs
    exact ⟨hb.center_dist.trans (by norm_num), hb.radius.le.trans (by norm_num)⟩

variable (hk : PeriodScaleBounds κ) (hl : 1 ≤ l)
include hk hl

theorem later_disk_x_gt (hD : D ∈ P.disks) (hX : X ∈ (periodDisk τ hk.pos l D).closedDisk) :
    9337 / 10000 - 38 / 1000 * (10025 / 10000 + 1) < x X := by
  obtain ⟨hc, hr⟩ := h.disk_bounds hD
  have hk' : κ ^ l < 38 / 1000 := (hk.pow_lt hl).trans (by norm_num)
  have hd := (dist_tip_le_of_mem_periodDisk hX).trans_lt
    (mul_lt_mul_of_pos hk' (add_lt_add_of_lt_of_le hc hr) (pow_pos hk.pos _) (by norm_num))
  have hx : dist (x X) (x τ) < 38 / 1000 * (10025 / 10000 + 1) :=
    (PiLp.dist_apply_le X τ 0).trans_lt hd
  rw [Real.dist_eq] at hx
  linarith only [(abs_lt.mp hx).1, h.tip.abscissa.1]

theorem later_run_top_lt (hs : s ∈ Icc P.U.a P.U.g) :
    y (periodMap τ κ l (conjPt (P.U.disk s).center)) + κ ^ l * (P.U.disk s).radius <
      3644 / 10000 + 38 / 1000 * (5 / 100 + 47 / 1000) := by
  have hb := h.run_bounds hs
  have hk' : κ ^ l < 38 / 1000 := (hk.pow_lt hl).trans (by norm_num)
  let o := conjPt (P.U.disk s).center
  have hy : dist (y (periodMap τ κ l o)) (y τ) ≤ dist (periodMap τ κ l o) τ :=
    PiLp.dist_apply_le _ _ 1
  rw [Real.dist_eq, dist_periodMap_tip hk.pos.le] at hy
  have hd := mul_lt_mul_of_pos hk' (add_lt_add hb.center_dist hb.radius)
    (pow_pos hk.pos _) (by norm_num)
  linarith only [h.tip.ordinate.2, (le_abs_self _).trans hy, hd]

theorem later_disk_bounds (hD : D ∈ P.disks) (hX : X ∈ (periodDisk τ hk.pos l D).closedDisk) :
    544 / 1000 < x X ∧ y X < 4153 / 10000 := by
  refine ⟨lt_trans (by norm_num) (h.later_disk_x_gt hk hl hD hX),
    (y_le_disk_top hX).trans_lt ?_⟩
  rcases hD with rfl | ⟨s, hs, rfl⟩
  · change y (periodMap τ κ l 0) + κ ^ l * 1 < _
    rw [mul_one]
    exact (h.tip.switch_top_lt hk hl).trans (by norm_num)
  · exact (h.later_run_top_lt hk hl hs).trans (by norm_num)

theorem later_apex_power_pos (hD : D ∈ P.disks) :
    0 < (periodDisk τ hk.pos l D).power (apex N) := by
  refine lt_of_not_ge fun hn => ?_
  have hy := (h.later_disk_bounds hk hl hD ((Disk.power_nonpos_iff ..).mp hn)).2
  exact hy.not_ge h.fan.apex_y.1.le

variable (hr : R.Incoming N) (ha : -N.H ≤ R.a)
include hr ha

theorem later_incoming_power_pos (hD : D ∈ P.disks) (hX : X ∈ R.sites) :
    0 < (periodDisk τ hk.pos l D).power X := by
  refine lt_of_not_ge fun hn => ?_
  obtain ⟨hx, hy⟩ := h.later_disk_bounds hk hl hD ((Disk.power_nonpos_iff ..).mp hn)
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hX
  cases i with
  | long => exact hx.not_ge (hr.long_x_lt ha ht).le
  | short => exact hy.not_ge (h.fan.apex_y.1.le.trans (hr.short_y_ge ha ht))

theorem later_incoming_disjoint (hD : D ∈ P.disks) :
    Disjoint (periodDisk τ hk.pos l D).closedDisk R.sites :=
  Set.disjoint_left.mpr fun _ hd hX =>
    (h.later_incoming_power_pos hk hl hr ha hD hX).not_ge ((Disk.power_nonpos_iff ..).mpr hd)

end Tests
end UnitPeriod
end DelaunayChains.LabelExtension
