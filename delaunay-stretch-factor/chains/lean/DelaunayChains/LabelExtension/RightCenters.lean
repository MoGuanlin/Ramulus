import DelaunayChains.LabelExtension.MainRun
import DelaunayChains.LabelExtension.LaterDisks

noncomputable section

namespace DelaunayChains.LabelExtension.MainRun

open Set

variable {N : LimitFigureBounds} (M : MainRun N) {κ s : ℝ} {τ : Pt} {l : ℕ}
  {P : UnitPeriod N} {D : Disk}

theorem x_place (z : Pt) : x (M.place z) = x M.origin + M.scale * x z := rfl

theorem y_place (z : Pt) : y (M.place z) = y M.origin + M.scale * y z := rfl

theorem dist_place (z w : Pt) : dist (M.place z) (M.place w) = M.scale * dist z w := by
  rw [dist_eq_norm, place, place, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg M.scale_pos.le, dist_eq_norm]

theorem place_inFrame_site (i : RunSite) (t : ℝ) :
    M.place ((M.run.inFrame M.origin M.scale_pos).site i t) = M.run.site i t := by
  change M.origin + M.scale • (M.scale⁻¹ • (M.run.site i t - M.origin)) = _
  rw [smul_inv_smul₀ M.scale_pos.ne', add_comm, sub_add_cancel]

theorem place_inFrame_sites :
    M.place '' (M.run.inFrame M.origin M.scale_pos).sites = M.run.sites := by
  simp only [PositiveRun.sites, image_iUnion, image_image, M.place_inFrame_site]
  rfl

def placeDisk (D : Disk) : Disk :=
  ⟨M.place D.center, M.scale * D.radius, mul_pos M.scale_pos D.radius_pos⟩

theorem placeDisk_power (D : Disk) (z : Pt) :
    (M.placeDisk D).power (M.place z) = M.scale ^ 2 * D.power z := by
  simp only [Disk.power, placeDisk, dist_place, mul_pow, mul_sub]

theorem placeDisk_power_pos_iff (D : Disk) (z : Pt) :
    0 < (M.placeDisk D).power (M.place z) ↔ 0 < D.power z := by
  rw [placeDisk_power, mul_pos_iff_of_pos_left (pow_pos M.scale_pos _)]

theorem mem_placeDisk_closedDisk_iff (D : Disk) (z : Pt) :
    M.place z ∈ (M.placeDisk D).closedDisk ↔ z ∈ D.closedDisk := by
  rw [← Disk.power_nonpos_iff, ← Disk.power_nonpos_iff, ← not_lt, ← not_lt,
    placeDisk_power_pos_iff]

def rightDisks (P : UnitPeriod N) (τ : Pt) (hk : 0 < κ) : Set Disk :=
  M.run.disk '' Icc M.run.a M.run.g ∪
    ⋃ l : ℕ, (fun D => M.placeDisk (periodDisk τ hk l D)) '' P.disks

theorem main_mem_rightDisks (P : UnitPeriod N) (τ : Pt) (hk : 0 < κ)
    (hs : s ∈ Icc M.run.a M.run.g) : M.run.disk s ∈ M.rightDisks P τ hk :=
  Or.inl ⟨s, hs, rfl⟩

theorem period_mem_rightDisks (τ : Pt) (hk : 0 < κ) (l : ℕ) (hD : D ∈ P.disks) :
    M.placeDisk (periodDisk τ hk l D) ∈ M.rightDisks P τ hk :=
  Or.inr (mem_iUnion.mpr ⟨l, D, hD, rfl⟩)

theorem main_center_signs (hs : s ∈ Icc M.run.a M.run.g) :
    0 < x (M.run.disk s).center ∧ y (M.run.disk s).center < 0 :=
  M.anchored.main_center_signs M.start M.long_start M.start_radius hs

variable (h : P.Tests τ) (hk : PeriodScaleBounds κ)

include h hk in
theorem later_center_dist_lt (hl : 1 ≤ l) (hD : D ∈ P.disks) :
    dist (M.placeDisk (periodDisk τ hk.pos l D)).center (M.place τ) <
      M.scale * κ * (10025 / 10000) := by
  have hd := hk.dist_lt hl (h.disk_bounds hD).1
  rw [pow_one] at hd
  change dist (M.place (periodMap τ κ l D.center)) (M.place τ) < _
  rw [M.dist_place, mul_assoc]
  exact mul_lt_mul_of_pos_left hd M.scale_pos

variable (ho : PlacementBounds M.origin M.scale)
include ho

theorem tip_bounds (ht : PeriodTipBounds τ) :
    509 / 1000 < x (M.place τ) ∧ y (M.place τ) < -105 / 1000 := by
  rw [x_place, y_place]
  exact ⟨ho.origin_x_lo.trans (lt_add_of_pos_right _ (mul_pos M.scale_pos ht.x_pos)),
    (add_lt_add ho.origin_y_hi
      (mul_lt_mul_of_pos ho.scale_hi ht.ordinate.2 M.scale_pos (by norm_num))).trans
        (by norm_num)⟩

include h

theorem first_center_signs (hD : D ∈ P.disks) :
    0 < x (M.placeDisk D).center ∧ y (M.placeDisk D).center < 0 := by
  have hx : 0 < x M.origin := lt_trans (by norm_num) ho.origin_x_lo
  change 0 < x (M.place D.center) ∧ y (M.place D.center) < 0
  rcases hD with rfl | ⟨s, hs, rfl⟩
  · rw [show unitDisk.center = 0 from rfl, place, smul_zero, add_zero]
    exact ⟨hx, ho.origin_y_hi.trans (by norm_num)⟩
  · have hb := h.run_bounds hs
    rw [x_place, y_place]
    exact ⟨add_pos hx (mul_pos M.scale_pos (lt_trans (by norm_num) hb.center_x.1)),
      (add_lt_add ho.origin_y_hi
        (mul_lt_mul_of_pos ho.scale_hi hb.center_y.2 M.scale_pos (by norm_num))).trans
          (by norm_num)⟩

include hk

theorem later_center_signs (hl : 1 ≤ l) (hD : D ∈ P.disks) :
    0 < x (M.placeDisk (periodDisk τ hk.pos l D)).center ∧
      y (M.placeDisk (periodDisk τ hk.pos l D)).center < 0 := by
  let z := (M.placeDisk (periodDisk τ hk.pos l D)).center
  have hd : dist z (M.place τ) < 23 / 1000 := by
    refine (M.later_center_dist_lt h hk hl hD).trans ?_
    linarith only [mul_lt_mul_of_pos ho.scale_hi hk.upper M.scale_pos (by norm_num)]
  have hx : dist (x z) (x (M.place τ)) < 23 / 1000 :=
    (PiLp.dist_apply_le _ _ 0).trans_lt hd
  have hy : dist (y z) (y (M.place τ)) < 23 / 1000 :=
    (PiLp.dist_apply_le _ _ 1).trans_lt hd
  rw [Real.dist_eq] at hx hy
  obtain ⟨htx, hty⟩ := M.tip_bounds ho h.tip
  change 0 < x z ∧ y z < 0
  exact ⟨by linarith only [(abs_lt.mp hx).1, htx], by linarith only [(abs_lt.mp hy).2, hty]⟩

theorem period_center_signs (l : ℕ) (hD : D ∈ P.disks) :
    0 < x (M.placeDisk (periodDisk τ hk.pos l D)).center ∧
      y (M.placeDisk (periodDisk τ hk.pos l D)).center < 0 := by
  cases l with
  | zero => rw [periodDisk_zero]; exact M.first_center_signs h ho hD
  | succ l => exact M.later_center_signs h hk ho (Nat.succ_pos l) hD

theorem right_center_signs (hD : D ∈ M.rightDisks P τ hk.pos) :
    0 < x D.center ∧ y D.center < 0 := by
  rcases hD with ⟨s, hs, rfl⟩ | hl
  · exact M.main_center_signs hs
  obtain ⟨l, B, hB, rfl⟩ := mem_iUnion.mp hl
  exact M.period_center_signs h hk ho l hB

end DelaunayChains.LabelExtension.MainRun
