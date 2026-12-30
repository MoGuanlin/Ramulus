import DelaunayChains.LabelExtension.PeriodPlacement

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set Switch

def PositiveRun.restrictFrom (R : PositiveRun) {b : ℝ} (hb : b ∈ Ioo R.a R.g) : PositiveRun :=
  let sub : Icc b R.g ⊆ Icc R.a R.g := Icc_subset_Icc_left hb.1.le
  { a := b
    g := R.g
    ordered := hb.2
    span := (sub_le_sub_left hb.1.le R.g).trans R.span
    t := R.t
    strip s hs := R.strip s (sub hs)
    disk := R.disk
    site := R.site
    rate := R.rate
    rate_pos s hs := R.rate_pos s (sub hs)
    radial i s hs := R.radial i s (sub hs)
    site_deriv i s hs := (R.site_deriv i s (sub hs)).mono sub
    center_deriv s hs := (R.center_deriv s (sub hs)).mono sub
    radius_deriv s hs := (R.radius_deriv s (sub hs)).mono sub }

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) {s : ℝ}

local notation "j" => j_arg N.wfun N.g_star N.q_star
local notation "w" => N.wfun N.q_star

theorem j_mem : j ∈ Ioo M.run.a M.run.g := by
  have hu : 3989 / 10000 < N.g_star + N.q_star - w ∧
      N.g_star + N.q_star - w < 399 / 1000 := N.hstrip_u _ N.hrootA.2.1
  have hg : |N.g_star - g0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1.1
  rw [abs_le, g0_center] at hg
  rw [M.start, M.anchored.finish, j_arg]
  exact ⟨by linarith only [hu.2, N.hH_bounds.1], by linarith only [hu.1, hg.1]⟩

def lambda₀ : ℝ := sin w / M.run.height j

theorem lambda₀_pos : 0 < M.lambda₀ := by
  have hw : 0 < sin w := (div_pos_iff_of_pos_right (sin_q_pos N)).mp
    (N.hstrip_rho _ N.hrootA.2.1).1
  exact div_pos hw (M.run.height_pos (Ioo_subset_Icc_self M.j_mem))

theorem outgoingScale_eq (P : UnitPeriod N) : M.outgoingScale P = M.lambda₀ := by
  rw [outgoingScale, P.start, lambda₀]

def outgoingRun : PositiveRun :=
  (M.run.restrictFrom M.j_mem).inFrame
    (M.run.site .short j - M.lambda₀⁻¹ • conjPt (normal (endAngle N)))
    (inv_pos.mpr M.lambda₀_pos)

theorem outgoingRun_start_height : M.outgoingRun.height j = sin w := by
  change (M.lambda₀⁻¹)⁻¹ * (M.run.disk j).radius * M.run.t j = _
  rw [inv_inv, mul_assoc, lambda₀]
  exact div_mul_cancel₀ _ (M.run.height_pos (Ioo_subset_Icc_self M.j_mem)).ne'

theorem outgoingRun_short_start :
    conjPt (M.outgoingRun.site .short j) = normal (endAngle N) := by
  change conjPt ((M.lambda₀⁻¹)⁻¹ • (M.run.site .short j -
    (M.run.site .short j - M.lambda₀⁻¹ • conjPt (normal (endAngle N))))) = _
  rw [inv_inv, sub_sub_cancel, smul_inv_smul₀ M.lambda₀_pos.ne', conjPt_conjPt]

def outgoingPeriod : UnitPeriod N :=
  UnitPeriod.ofRun M.outgoingRun
    ⟨M.anchored.finish, M.anchored.profile.mono (Icc_subset_Icc_left M.j_mem.1.le)⟩
    rfl M.outgoingRun_start_height M.outgoingRun_short_start

variable (F : M.run.ShortLabel (2 * N.H))

def outgoingLabel : M.outgoingPeriod.U.ShortLabel (2 * sin w) where
  value t := 2 * sin w + M.lambda₀ * (F.value t - F.value j)
  start := by
    change 2 * sin w + M.lambda₀ * (F.value j - F.value j) = _
    rw [sub_self, mul_zero, add_zero]
  deriv t ht := by
    have sub := M.outgoing_subset M.outgoingPeriod
    have hd := (F.deriv t (sub ht)).mono sub
    refine (((hd.sub_const (F.value j)).const_mul M.lambda₀).const_add _).congr_deriv ?_
    rw [M.outgoing_radius M.outgoingPeriod ht, M.outgoing_profile M.outgoingPeriod ht,
      M.outgoingScale_eq, mul_assoc]

theorem outgoingPeriod_height (hs : s ∈ Icc j M.run.g) :
    M.outgoingPeriod.U.height s = M.lambda₀ * M.run.height s :=
  M.outgoing_height M.outgoingPeriod hs

theorem outgoingPeriod_site (i : RunSite) (hs : s ∈ Icc j M.run.g) :
    conjPt (M.outgoingPeriod.U.site i s) =
      normal (endAngle N) + M.lambda₀ • conjPt (M.run.site i s - M.run.site .short j) :=
  M.outgoing_site M.outgoingPeriod i hs

theorem outgoingLabel_along (i : RunSite) (hs : s ∈ Icc j M.run.g) :
    (M.outgoingLabel F).along i s =
      2 * sin w + M.lambda₀ * (F.along i s - F.value j) :=
  M.outgoing_along M.outgoingPeriod F (M.outgoingLabel F) i hs

theorem outgoingPeriod_disk (hs : s ∈ Icc j M.run.g) :
    (M.outgoingPeriod.U.disk s).radius = M.lambda₀ * (M.run.disk s).radius ∧
    conjPt (M.outgoingPeriod.U.disk s).center =
      normal (endAngle N) + M.lambda₀ • conjPt ((M.run.disk s).center - M.run.site .short j) := by
  refine ⟨M.outgoing_radius M.outgoingPeriod hs, ?_⟩
  change conjPt ((M.lambda₀⁻¹)⁻¹ • ((M.run.disk s).center -
    (M.run.site .short j - M.lambda₀⁻¹ • conjPt (normal (endAngle N))))) = _
  rw [inv_inv, ← sub_add, smul_add, smul_inv_smul₀ M.lambda₀_pos.ne', map_add,
    conjPt_conjPt, map_smul, add_comm]

theorem outgoingPeriod_scale : M.outgoingPeriod.scale = M.lambda₀ * M.scale := by
  change M.outgoingPeriod.U.height M.run.g / sin N.q_star = _
  rw [M.outgoingPeriod_height (right_mem_Icc.mpr M.j_mem.2.le), mul_div_assoc]
  rfl

theorem outgoingPeriod_joins :
    M.outgoingPeriod.Joins M.outgoingPeriod.tip M.outgoingPeriod.origin (M.lambda₀ * M.scale) := by
  rw [← M.outgoingPeriod_scale]
  exact M.outgoingPeriod.joins

variable (P : UnitPeriod N)

theorem outgoingPeriod_interval : Icc P.U.a P.U.g = Icc j M.run.g := by
  rw [P.start, P.anchored.finish, M.anchored.finish]

theorem outgoingPeriod_site_eqOn (i : RunSite) :
    EqOn (P.U.site i) (M.outgoingPeriod.U.site i) (Icc P.U.a P.U.g) := by
  intro t ht
  have hm : t ∈ Icc j M.run.g := M.outgoingPeriod_interval P ▸ ht
  apply conjPt.injective
  rw [M.outgoing_site P i ht, M.outgoingScale_eq, P.start, M.outgoingPeriod_site i hm]

theorem outgoingLabel_eqOn (G : P.U.ShortLabel (2 * sin w)) (i : RunSite) :
    EqOn (G.along i) ((M.outgoingLabel F).along i) (Icc P.U.a P.U.g) := by
  intro t ht
  have hm : t ∈ Icc j M.run.g := M.outgoingPeriod_interval P ▸ ht
  rw [M.outgoing_along P F G i ht, M.outgoingScale_eq, P.start, M.outgoingLabel_along F i hm]

theorem outgoingPeriod_disk_eqOn :
    EqOn P.U.disk M.outgoingPeriod.U.disk (Icc P.U.a P.U.g) := by
  intro t ht
  have hm : t ∈ Icc j M.run.g := M.outgoingPeriod_interval P ▸ ht
  have hr : (P.U.disk t).radius = (M.outgoingPeriod.U.disk t).radius := by
    rw [M.outgoing_radius P ht, M.outgoingScale_eq, (M.outgoingPeriod_disk hm).1]
  have hd := P.U.radial .short t ht
  rw [M.outgoingPeriod_site_eqOn P .short ht, M.outgoing_profile P ht, hr] at hd
  have hc := sub_right_inj.mp (hd.trans (M.outgoingPeriod.U.radial .short t hm).symm)
  exact (Disk.mk.injEq _ _ (P.U.disk t).radius_pos _ _
    (M.outgoingPeriod.U.disk t).radius_pos).mpr ⟨hc, hr⟩

theorem outgoingPeriod_placement :
    P.tip = M.outgoingPeriod.tip ∧ P.origin = M.outgoingPeriod.origin ∧
      P.scale = M.lambda₀ * M.scale := by
  rw [← M.outgoingPeriod_scale, ← M.outgoingPeriod.joins_iff]
  have he (i : RunSite) : M.outgoingPeriod.U.site i M.outgoingPeriod.U.g = P.U.site i P.U.g := by
    rw [M.outgoingPeriod.anchored.finish, ← P.anchored.finish]
    exact (M.outgoingPeriod_site_eqOn P i (right_mem_Icc.mpr P.U.ordered.le)).symm
  exact ⟨P.fixed, by rw [he, P.short_end], by rw [he, P.long_end]⟩

end MainRun
end DelaunayChains.LabelExtension
