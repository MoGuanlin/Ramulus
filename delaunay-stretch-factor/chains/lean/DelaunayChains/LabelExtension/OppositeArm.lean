import DelaunayChains.LabelExtension.RightCenters
import DelaunayChains.LabelExtension.CentralDisk

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

def starDisk (D : Disk) : Disk := ⟨starPt D.center, D.radius, D.radius_pos⟩

@[simp] theorem starDisk_power (D : Disk) (X : Pt) :
    (starDisk D).power (starPt X) = D.power X := by
  simp only [Disk.power, starDisk, starPt.dist_map]

theorem power_starPt_sub (D : Disk) (X : Pt) :
    D.power (starPt X) - D.power X = 4 * x X * x D.center := by
  rw [Disk.power, Disk.power, dist_sq_coordinates, dist_sq_coordinates, x_starPt, y_starPt]
  ring

theorem power_lt_starPt {D : Disk} {X : Pt} (hc : 0 < x D.center) (hx : 0 < x X) :
    D.power X < D.power (starPt X) := by
  rw [← sub_pos, power_starPt_sub]
  exact mul_pos (mul_pos (by norm_num) hx) hc

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) {X z τ : Pt} {κ : ℝ} {P : UnitPeriod N}

theorem apex_mem_arm (P : UnitPeriod N) (τ : Pt) (κ : ℝ) :
    Central.apex ∈ M.arm P τ κ :=
  Or.inl (mem_iUnion.mpr ⟨.long, _, left_mem_Icc.mpr M.run.ordered.le, M.long_start⟩)

theorem main_x_pos (hX : X ∈ M.run.sites) (hne : X ≠ Central.apex) : 0 < x X := by
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hX
  have hm := (M.anchored.shape M.start.ge).site_x_strictMonoOn i
  have ha := left_mem_Icc.mpr M.run.ordered.le
  cases i with
  | short =>
    refine lt_of_lt_of_le ?_ (hm.monotoneOn ha hs hs.1)
    rw [M.short_start, Central.endpoint, Central.x_point]
    exact sin_pos_of_pos_of_lt_pi (mul_pos zero_lt_two N.hH_root.1)
      ((Central.angle_lt N).trans (half_lt_self pi_pos))
  | long =>
    have hlt := hs.1.lt_of_ne fun he => hne (he ▸ M.long_start)
    simpa only [M.long_start, show x Central.apex = 0 from rfl] using hm ha hs hlt

theorem star_mem_sites (hX : X ∈ M.sites P τ κ) : starPt X ∈ M.sites P τ κ := by
  rcases hX with (hc | ha) | ⟨Y, hy, rfl⟩
  · exact Or.inl (Or.inl (Central.star_mem N hc))
  · exact Or.inr (mem_image_of_mem _ ha)
  · rw [starPt_starPt]
    exact Or.inl (Or.inr hy)

theorem star_sites (P : UnitPeriod N) (τ : Pt) (κ : ℝ) :
    starPt '' M.sites P τ κ = M.sites P τ κ :=
  Subset.antisymm (image_subset_iff.mpr fun _ hX => M.star_mem_sites hX)
    fun X hX => ⟨_, M.star_mem_sites hX, starPt_starPt X⟩

variable (h : P.Tests τ) (hk : PeriodScaleBounds κ) (ho : PlacementBounds M.origin M.scale)

include ho in
theorem tips_ne (ht : PeriodTipBounds τ) : starPt (M.place τ) ≠ M.place τ := by
  intro he
  have hx := congrArg x he
  rw [x_starPt] at hx
  linarith only [hx, (M.tip_bounds ho ht).1]

include h hk ho

theorem forward_x_pos (hz : z ∈ P.forwardSites τ κ) : 0 < x (M.place z) := by
  have ht := (M.tip_bounds ho h.tip).1
  rcases hz with rfl | hz
  · exact lt_trans (by norm_num) ht
  obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.mp hz
  obtain ⟨hx, _, _, hd⟩ := h.site_bounds hw
  cases l with
  | zero =>
    rw [periodMap_zero, M.x_place]
    exact add_pos (lt_trans (by norm_num) ho.origin_x_lo)
      (mul_pos M.scale_pos (lt_trans (by norm_num) hx.1))
  | succ l =>
    have hb := hk.dist_lt (Nat.succ_pos l) hd
    rw [pow_one] at hb
    have herr : dist (x (M.place (periodMap τ κ (l + 1) w))) (x (M.place τ)) < 3 / 100 := by
      refine (PiLp.dist_apply_le _ _ 0).trans_lt ?_
      rw [M.dist_place]
      refine (mul_lt_mul_of_pos_left hb M.scale_pos).trans ?_
      rw [← mul_assoc]
      linarith only [mul_lt_mul_of_pos ho.scale_hi hk.upper M.scale_pos (by norm_num)]
    rw [Real.dist_eq] at herr
    linarith only [(abs_lt.mp herr).1, ht]

theorem arm_x_pos (hX : X ∈ M.arm P τ κ) (hne : X ≠ Central.apex) : 0 < x X := by
  rcases hX with hX | ⟨z, hz, rfl⟩
  · exact M.main_x_pos hX hne
  · exact M.forward_x_pos h hk ho hz

theorem arm_inter_star : M.arm P τ κ ∩ starPt '' M.arm P τ κ = {Central.apex} := by
  have ha := M.apex_mem_arm P τ κ
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨ha, _, ha, Central.star_apex⟩)
  rintro _ ⟨hx, Y, hy, rfl⟩
  by_cases he : Y = Central.apex
  · rw [he, Central.star_apex]
    exact mem_singleton _
  have hp := M.arm_x_pos h hk ho hx (by simpa using starPt.injective.ne he)
  rw [x_starPt] at hp
  exact ((neg_pos.mp hp).asymm (M.arm_x_pos h hk ho hy he)).elim

end MainRun
end DelaunayChains.LabelExtension
