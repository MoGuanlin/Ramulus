import DelaunayChains.LimitFigure.FigureSites
import DelaunayChains.LimitFigure.FutureIncoming

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped InnerProductSpace

noncomputable section

variable {fig : LimitFigureBounds} {a b : ℂ × ℝ}

@[simp] theorem siteStar_Qf : siteStar (Qf, 0) = (Qf, 0) := by simp [siteStar]

theorem dist_sq_pointStar_sub (z : ℂ) (c : Pt) :
    dist (toPt (pointStar z)) c ^ 2 - dist (toPt z) c ^ 2 = 4 * z.re * x c := by
  simp only [dist_sq_coordinates, x_toPt, y_toPt, pointStar_re, pointStar_im]
  ring

namespace RunTemplates

variable (p : RunTemplates fig)

theorem Qf_mem_armSites : (Qf, 0) ∈ p.armSites := by
  refine .inl (.inr ⟨-fig.H, left_mem_Icc.mpr (p.order.1.trans p.order.2).le, ?_⟩)
  exact Prod.ext p.M_long_initial.1 p.M_long_initial.2

theorem MSites_abscissa (hb : b ∈ p.MSites) : b = (Qf, 0) ∨ 0 < b.1.re := by
  have h₀ := left_mem_Icc.mpr (p.order.1.trans p.order.2).le
  obtain ⟨hA, hY⟩ := p.isRun_M.strictMonoOn_abscissae fig p.M_subset_anchor p.hC
    (fun _ _ => rfl)
  rcases hb with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · refine .inr (lt_of_lt_of_le ?_ (hA.monotoneOn h₀ hx hx.1))
    rw [p.M_initial.2.1, P_re]
    exact mul_pos (mul_pos two_pos fig.hH_root.1)
      (sin_pos_of_pos_of_lt_pi fig.hH_root.1
        (by linarith only [fig.hH_root.2.1, one_le_pi_div_two]))
  · rcases hx.1.eq_or_lt with rfl | h
    · exact .inl (Prod.ext p.M_long_initial.1 p.M_long_initial.2)
    · have hy : (p.M.Y (-fig.H)).re < (p.M.Y x).re := hY h₀ hx h
      rw [p.M_long_initial.1, Qf, Complex.neg_re, Complex.I_re, neg_zero] at hy
      exact .inr hy

theorem M_center_re_strictMonoOn :
    StrictMonoOn (fun x => (p.M.center x).re) (Icc (-fig.H) p.g) := by
  let l := fun x => p.M.centerSpeed x (odeRHS p.C x (p.M.t x))
  have motion (x) (hx : x ∈ Icc (-fig.H) p.g) :=
    p.isRun_M.matched_motion fig p.hC p.M_subset_anchor (fun _ _ => rfl) hx
  have hd (x) (hx : x ∈ Icc (-fig.H) p.g) :
      HasDerivWithinAt p.M.center (l x * unitDir x) (Icc (-fig.H) p.g) x :=
    (motion x hx).2.2.1
  have hv (x) (hx : x ∈ Icc (-fig.H) p.g) : 0 < ⟪l x * unitDir x, unitDir 0⟫_ℝ := by
    rw [← Complex.real_smul, real_inner_smul_left, inner_unitDir_unitDir, sub_zero]
    exact mul_pos (motion x hx).1 (anchor_angle_signs fig (p.M_subset_anchor hx)).1
  simpa only [inner_unitDir_coords, cos_zero, sin_zero, mul_one, mul_zero, add_zero] using
    strictMonoOn_projection hd hv

variable (fig : LimitFigureBounds)

theorem M_center_re_pos {x : ℝ} (hx : x ∈ Icc (-fig.H) (stationary fig).g) :
    0 < ((stationary fig).M.center x).re := by
  let p := stationary fig
  have h₀ := left_mem_Icc.mpr (p.order.1.trans p.order.2).le
  obtain ⟨k, hk, ho⟩ := M_center_initial_pos fig
  refine lt_of_lt_of_le ?_ (p.M_center_re_strictMonoOn.monotoneOn h₀ hx hx.1)
  rw [ho, Complex.real_smul, Complex.re_ofReal_mul, unitDir_re]
  exact mul_pos hk (anchor_angle_signs fig (p.M_subset_anchor h₀)).1

theorem O_re_pos : 0 < (stationary fig).O.re := by
  let p := stationary fig
  have hg := right_mem_Icc.mpr (p.order.1.trans p.order.2).le
  refine (M_center_re_pos fig hg).trans (sub_neg.mp ?_)
  rw [← Complex.sub_re, p.M_center_end, Complex.real_smul, Complex.re_ofReal_mul, unitDir_re]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.R_pos (incomingCoeff_neg fig))
    (anchor_angle_signs fig (p.M_subset_anchor hg)).1

end RunTemplates

theorem PeriodEndpointChecks.periodsWithTip_re_pos {p : RunTemplates fig}
    (B : PeriodEndpointChecks p) (hO : 0 < p.O.re) (hb : b ∈ p.periodsWithTip) :
    0 < b.1.re := by
  have hτ : 0 < p.τ.re := lt_trans (by norm_num) B.τ_re.1
  rcases hb with rfl | hl
  · change 0 < p.T.re
    rw [RunTemplates.T, Complex.add_re, Complex.re_ofReal_mul]
    exact add_pos hO (mul_pos p.R_pos hτ)
  obtain ⟨l, c, hc, rfl⟩ := mem_iUnion.mp hl
  have hc' : 0 < c.1.re := lt_trans (by norm_num) (B.periodSites_bounds hc).1.1
  change 0 < (p.place l c.1).re
  rw [RunTemplates.place, Complex.add_re, Complex.re_ofReal_mul, p.S_eq, Complex.add_re,
    Complex.re_ofReal_mul, J_re, Complex.sub_re]
  refine add_pos hO (mul_pos p.R_pos ?_)
  rw [show p.τ.re + p.κ ^ l * (c.1.re - p.τ.re) =
    (1 - p.κ ^ l) * p.τ.re + p.κ ^ l * c.1.re by ring]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ p.κ_pos.le p.κ_lt_one.le)) hτ.le)
    (mul_pos (pow_pos p.κ_pos l) hc')

namespace PeriodEndpointChecks

open RunTemplates

variable (B : PeriodEndpointChecks (stationary fig))
include B

theorem M_projection_periodsWithTip (hb : b ∈ (stationary fig).periodsWithTip)
    {s : ℝ} (hs : s ∈ Ico (-fig.H) (stationary fig).g) :
    0 < ⟪b.1 - (stationary fig).M.A s, unitDir s⟫_ℝ := by
  let p := stationary fig
  rw [← p.forwardSites_zero, forwardSites, levelSites, ← image_union] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have h : c.1.im ≤ p.E.im ∧ 0 ≤ ⟪c.1 - p.E, unitDir p.g⟫_ℝ := by
    rcases hc with hc | hc
    · exact p.periodSites_projection hc
    · obtain ⟨_, hy, hp⟩ := B.futureSites_bounds hc
      exact ⟨hy.le, hp.le⟩
  exact p.isRun_M.incoming_projection_pos fig p.M_subset_anchor p.R_pos p.M_end.1
    h.1 h.2 (Ico_subset_Icc_self hs) hs.2

theorem central_power_periodsWithTip (hb : b ∈ (stationary fig).periodsWithTip) :
    0 < fanDisk.power (toPt b.1) := by
  let p := stationary fig
  have h := p.order.1.trans p.order.2
  have h₀ := left_mem_Icc.mpr h.le
  have hm : 0 ≤ p.M.power b.1 (-fig.H) := by
    rw [← p.isRun_M.power_disk toPt h₀, ← not_lt, Disk.power_neg_iff]
    rw [← p.forwardSites_zero] at hb
    exact B.incomingDisk_misses_forward 0 h₀ (.inr hb)
  obtain ⟨k, hk, ho⟩ := M_center_initial_pos fig
  have he : fanDisk.power (toPt b.1) - p.M.power b.1 (-fig.H) =
      2 * (k * ⟪b.1 - p.M.A (-fig.H), unitDir (-fig.H)⟫_ℝ) :=
    p.isRun_M.fan_power_sub (LinearIsometryEquiv.refl ℝ ℂ) h₀ p.M_start_spoke.left_mem ho b.1
  refine hm.trans_lt (sub_pos.mp ?_)
  rw [he]
  exact mul_pos two_pos (mul_pos hk (B.M_projection_periodsWithTip hb ⟨le_rfl, h⟩))

theorem central_contacts_armSites_iff (hb : b ∈ (stationary fig).armSites) :
    toPt b.1 ∈ fanDisk.closedDisk ↔ b = (P fig.H, 2 * fig.H) ∨ b = (Qf, 0) := by
  constructor
  · intro hd
    have hm := Or.resolve_right hb fun ht =>
      (B.central_power_periodsWithTip ht).not_ge ((fanDisk.power_nonpos_iff _).mpr hd)
    exact (central_contacts_MSites_iff fig hm).mp hd
  · obtain ⟨hq, hp⟩ := (centralFan fig).contacts (2 * fig.H)
    rintro (rfl | rfl)
    · exact Metric.sphere_subset_closedBall hp
    · exact Metric.sphere_subset_closedBall hq

theorem central_contacts_reflected_armSites_iff
    (hb : b ∈ siteStar '' (stationary fig).armSites) :
    toPt b.1 ∈ fanDisk.closedDisk ↔
      b = (pointStar (P fig.H), -(2 * fig.H)) ∨ b = (Qf, 0) := by
  obtain ⟨c, hc, rfl⟩ := hb
  have hd := mem_diskStar_closedDisk fanDisk c.1
  rw [diskStar_fanDisk] at hd
  have hq : siteStar c = siteStar (Qf, 0) ↔ c = (Qf, 0) := isometry_siteStar.injective.eq_iff
  rw [siteStar_Qf] at hq
  refine hd.trans ((B.central_contacts_armSites_iff hc).trans ?_)
  exact (or_congr (isometry_siteStar.injective.eq_iff (b := (P fig.H, 2 * fig.H))) hq).symm

theorem central_contacts_figureSites_iff (hb : b ∈ (stationary fig).figureSites) :
    toPt b.1 ∈ fanDisk.closedDisk ↔ b ∈ (centralFan fig).sites := by
  refine ⟨fun hd => ?_, fun hc => Metric.sphere_subset_closedBall
    ((centralFan fig).site_mem_circle hc)⟩
  obtain ⟨hq, hp⟩ := (centralFan fig).spoke_sites (right_mem_Icc.mpr (centralFan fig).span.le)
  rcases hb with hf | hr | hl
  · exact hf
  · rcases (B.central_contacts_armSites_iff hr).mp hd with rfl | rfl
    · exact hp
    · exact hq
  · rcases (B.central_contacts_reflected_armSites_iff hl).mp hd with rfl | rfl
    · rw [← central_reflection]
      exact mem_image_of_mem siteStar hp
    · exact hq

theorem central_contacts_Sigma :
    fanDisk.closedDisk ∩ (stationary fig).Sigma =
      (toPt ∘ Prod.fst) '' (centralFan fig).sites := by
  apply Subset.antisymm
  · rintro _ ⟨hd, b, hb, rfl⟩
    exact ⟨b, (B.central_contacts_figureSites_iff hb).mp hd, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨Metric.sphere_subset_closedBall ((centralFan fig).site_mem_circle hb),
      b, .inl hb, rfl⟩

theorem central_misses_Sigma : Disjoint fanDisk.openDisk (stationary fig).Sigma := by
  apply disjoint_left.mpr
  rintro _ hd ⟨b, hb, rfl⟩
  have hc := (B.central_contacts_figureSites_iff hb).mp (Metric.ball_subset_closedBall hd)
  exact disjoint_left.mp Metric.sphere_disjoint_ball ((centralFan fig).site_mem_circle hc) hd

theorem armSites_abscissa (hb : b ∈ (stationary fig).armSites) :
    0 ≤ b.1.re ∧ (b.1.re = 0 ↔ b = (Qf, 0)) := by
  have h : b = (Qf, 0) ∨ 0 < b.1.re := by
    rcases hb with hm | ht
    · exact (stationary fig).MSites_abscissa hm
    · exact .inr (B.periodsWithTip_re_pos (O_re_pos fig) ht)
  rcases h with rfl | hp
  · simp [Qf]
  · refine ⟨hp.le, iff_of_false hp.ne' ?_⟩
    rintro rfl
    simp [Qf] at hp

theorem arm_power_lt_reflection (hb : b ∈ (stationary fig).armSites) (hne : b ≠ (Qf, 0))
    {D : Disk} (hc : 0 < x D.center) :
    D.power (toPt b.1) < D.power (toPt (pointStar b.1)) := by
  obtain ⟨hx, he⟩ := B.armSites_abscissa hb
  rw [Disk.power, Disk.power, sub_lt_sub_iff_right, ← sub_pos, dist_sq_pointStar_sub]
  exact mul_pos (mul_pos (by norm_num) (hx.lt_of_ne (Ne.symm (mt he.mp hne)))) hc

theorem arm_fst_eq_star_iff (ha : a ∈ (stationary fig).armSites)
    (hb : b ∈ (stationary fig).armSites) :
    a.1 = pointStar b.1 ↔ a = (Qf, 0) ∧ b = (Qf, 0) := by
  constructor
  · intro he
    obtain ⟨ha₀, ha'⟩ := B.armSites_abscissa ha
    obtain ⟨hb₀, hb'⟩ := B.armSites_abscissa hb
    have hr := congrArg Complex.re he
    rw [pointStar_re] at hr
    exact ⟨ha'.mp (le_antisymm (hr.trans_le (neg_nonpos.mpr hb₀)) ha₀),
      hb'.mp (le_antisymm (neg_nonneg.mp (hr ▸ ha₀)) hb₀)⟩
  · rintro ⟨rfl, rfl⟩
    exact pointStar_Qf.symm

theorem armSites_inter_reflection :
    let p := stationary fig
    p.armSites ∩ siteStar '' p.armSites = {(Qf, 0)} := by
  intro p
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨p.Qf_mem_armSites, _, p.Qf_mem_armSites, siteStar_Qf⟩)
  rintro _ ⟨ha, b, hb, rfl⟩
  exact ((B.arm_fst_eq_star_iff ha hb).mp rfl).1

theorem injOn_fst_arms :
    let p := stationary fig
    InjOn Prod.fst (p.armSites ∪ siteStar '' p.armSites) := by
  intro p
  have join {a b : ℂ × ℝ} (ha : a ∈ p.armSites) (hb : b ∈ p.armSites)
      (he : a.1 = pointStar b.1) : a = siteStar b := by
    obtain ⟨rfl, rfl⟩ := (B.arm_fst_eq_star_iff ha hb).mp he
    exact siteStar_Qf.symm
  rintro a (ha | ⟨a, ha, rfl⟩) b (hb | ⟨b, hb, rfl⟩) he
  · exact B.injOn_fst_armSites ha hb he
  · exact join ha hb he
  · exact (join hb ha he.symm).symm
  · have h : a.1 = b.1 := by
      simpa only [siteStar, pointStar_pointStar] using congrArg pointStar he
    exact congrArg siteStar (B.injOn_fst_armSites ha hb h)

theorem arm_positions_inter_reflection :
    let p := stationary fig
    (toPt ∘ Prod.fst) '' p.armSites ∩ (toPt ∘ Prod.fst) '' (siteStar '' p.armSites) =
      {toPt Qf} := by
  intro p
  have hinj := toPt.injective.comp_injOn B.injOn_fst_arms
  rw [← hinj.image_inter subset_union_left subset_union_right, B.armSites_inter_reflection,
    image_singleton]
  rfl

theorem injOn_fst_figureSites : InjOn Prod.fst (stationary fig).figureSites :=
  (centralFan fig).injOn_fst_union B.injOn_fst_arms (fun _ hb =>
    B.central_contacts_figureSites_iff hb)

end PeriodEndpointChecks

end

end DelaunayChains.LimitFigure
