import DelaunayChains.LimitFigure.PeriodProjection
import DelaunayChains.LimitFigure.FinalDiskBounds
import DelaunayChains.LimitFigure.RunEndpointBounds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped InnerProductSpace

noncomputable section

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_disk_motion :
    StrictMonoOn (fun x => (p.oU x).re) (Icc p.j p.g) ∧
    StrictMonoOn (fun x => (p.oU x).im) (Icc p.j p.g) ∧
    StrictAntiOn p.U.radius (Icc p.j p.g) := by
  let l := fun x => p.U.centerSpeed x (odeRHS p.C x (p.U.t x))
  have hI := p.U_subset_M.trans p.M_subset_anchor
  have motion (x) (hx : x ∈ Icc p.j p.g) :=
    p.isRun_U.matched_motion fig p.hC hI (fun _ _ => rfl) hx
  have hd (x) (hx : x ∈ Icc p.j p.g) :
      HasDerivWithinAt p.oU (l x * unitDir (-x)) (Icc p.j p.g) x :=
    (motion x hx).2.2.2
  have hr (x) (hx : x ∈ Icc p.j p.g) : 0 < ⟪l x * unitDir (-x), unitDir 0⟫_ℝ := by
    rw [← Complex.real_smul, real_inner_smul_left, inner_unitDir_unitDir, sub_zero, cos_neg]
    exact mul_pos (motion x hx).1 (anchor_angle_signs fig (hI hx)).1
  have hi (x) (hx : x ∈ Icc p.j p.g) : 0 < ⟪l x * unitDir (-x), unitDir (π / 2)⟫_ℝ := by
    rw [inner_unitDir_coords, cos_pi_div_two, sin_pi_div_two, mul_zero, zero_add, mul_one,
      Complex.im_ofReal_mul, unitDir_im, sin_neg]
    exact mul_pos (motion x hx).1 (neg_pos.mpr (anchor_angle_signs fig (hI hx)).2)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [inner_unitDir_coords, cos_zero, sin_zero, mul_one, mul_zero, add_zero] using
      strictMonoOn_projection hd hr
  · simpa only [inner_unitDir_coords, cos_pi_div_two, sin_pi_div_two, mul_zero, zero_add,
      mul_one] using strictMonoOn_projection hd hi
  · refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => -l x * ell (p.U.t x))
      (convex_Icc _ _) (fun x hx => (motion x hx).2.1.continuousWithinAt)
      (fun x hx => (motion x (interior_subset hx)).2.1.mono interior_subset) ?_
    intro x hx
    have hx' := interior_subset hx
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (motion x hx').1)
      (ell_pos (p.isRun_U.control_mem hx'))

theorem oU_re_lo {x : ℝ} (hx : x ∈ Icc p.j p.g) : 888 / 1000 < (p.oU x).re :=
  p.oU_initial_re_lo.trans_le (p.U_disk_motion.1.monotoneOn.mapsTo_Icc hx).1

theorem oU_re_lt_tip (hτ : 0 < p.τ.re) {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    (p.oU x).re < p.τ.re := by
  refine (p.U_disk_motion.1.monotoneOn.mapsTo_Icc hx).2.trans_lt ?_
  rw [p.oU_final_re]
  have hn := mul_neg_of_neg_of_pos (p.incomingCoeff_lt.trans (by norm_num))
    (lt_trans (by norm_num) p.cos_g_gt)
  exact sub_lt_self _ (mul_pos p.κ_pos (sub_pos.mpr (hn.trans hτ)))

theorem oU_im_lo {x : ℝ} (hx : x ∈ Icc p.j p.g) : 374 / 1000 < (p.oU x).im :=
  p.oU_initial_im_lo.trans_le (p.U_disk_motion.2.1.monotoneOn.mapsTo_Icc hx).1

theorem oU_im_hi (hτ : p.τ.im < 3644 / 10000) {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    (p.oU x).im < 376 / 1000 :=
  (p.U_disk_motion.2.1.monotoneOn.mapsTo_Icc hx).2.trans_lt (p.oU_final_im_hi hτ)

theorem U_radius_bounds {x : ℝ} (hx : x ∈ Icc p.j p.g) :
    p.U.radius x ∈ Ioo (0 : ℝ) (47 / 1000) :=
  ⟨p.isRun_U.radius_pos hx, (p.U_disk_motion.2.2.antitoneOn.mapsTo_Icc hx).2.trans_lt
    p.U_radius_initial_bounds.2⟩

theorem switch_arc_coordinates {θ : ℝ} (hθ : θ ∈ Icc (p.g - p.q) (p.u - p.w)) :
    (unitDir θ).re ∈ Icc p.Bf.re 1 ∧ (unitDir θ).im ∈ Icc p.Bf.im p.Df.im := by
  have hg : p.g < 0 := (g_mem_anchor fig p.hB).2.trans_lt (by norm_num [g0_center])
  have hπ : -(p.g - p.q) ≤ π := by linarith only [p.switch_arc_angles.1.1, two_le_pi]
  have hθ' : |θ| ≤ -(p.g - p.q) := abs_le.mpr
    ⟨by rw [neg_neg]; exact hθ.1, by linarith only [hθ.2, p.switch_arc_order.2, hg]⟩
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ hθ'
  rw [cos_neg, cos_abs] at hc
  have hm := p.switch_im_strictMonoOn.mono (Icc_subset_Icc le_rfl p.switch_arc_order.2.le)
  exact ⟨by simpa only [Bf, unitDir_re, mem_Icc] using And.intro hc (cos_le_one θ),
    hm.monotoneOn.mapsTo_Icc hθ⟩

theorem switch_arc_bounds {θ : ℝ} (hθ : θ ∈ Icc (p.g - p.q) (p.u - p.w)) :
    (unitDir θ).re ∈ Ioc (543 / 1000) 1 ∧
    (unitDir θ).im ∈ Ioo (-840 / 1000) (362 / 1000) := by
  obtain ⟨hr, hi⟩ := p.switch_arc_coordinates hθ
  obtain ⟨hBr, hBi⟩ := p.Bf_bounds
  exact ⟨Icc_subset_Ioc_left hBr.1 hr, Icc_subset_Ioo hBi.1 p.Df_bounds.2.2 hi⟩

end RunTemplates

private theorem norm_sub_lt_of_coords {z w : ℂ} {a b r : ℝ}
    (hx : |z.re - w.re| < a) (hy : |z.im - w.im| < b)
    (hr : 0 < r) (hs : a ^ 2 + b ^ 2 < r ^ 2) : ‖z - w‖ < r := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, sqrt_lt' hr, Complex.sub_re, Complex.sub_im]
  exact (add_lt_add (sq_lt_sq.mpr (hx.trans_le (le_abs_self a)))
    (sq_lt_sq.mpr (hy.trans_le (le_abs_self b)))).trans hs

structure PeriodEndpointChecks {fig : LimitFigureBounds} (p : RunTemplates fig) : Prop where
  τ_re : p.τ.re ∈ Ioo (9337 / 10000) (9338 / 10000)
  τ_im : p.τ.im ∈ Ioo (3643 / 10000) (3644 / 10000)

namespace PeriodEndpointChecks

variable {fig : LimitFigureBounds} {p : RunTemplates fig} (B : PeriodEndpointChecks p)
  {x : ℝ} {b : ℂ × ℝ}

include B

theorem AU_bounds (hx : x ∈ Icc p.j p.g) :
    (p.AU x).re ∈ Ioo (932 / 1000) (933 / 1000) ∧
    (p.AU x).im ∈ Ioo (361 / 1000) (363 / 1000) := by
  have hr := p.U_abscissae.1.monotoneOn.mapsTo_Icc hx
  have hi := p.U_ordinates.1.monotoneOn.mapsTo_Icc hx
  rw [p.U_initial.2.1] at hr hi
  obtain ⟨hDr, hDi⟩ := p.Df_bounds
  exact ⟨Icc_subset_Ioo hDr.1 (p.AU_re_hi B.τ_re) hr,
    Icc_subset_Ioo hDi.1 (p.AU_im_hi B.τ_im) hi⟩

theorem YU_bounds (hx : x ∈ Icc p.j p.g) :
    (p.YU x).re ∈ Ioo (909 / 1000) (920 / 1000) ∧
    (p.YU x).im ∈ Ioc (408 / 1000) p.E.im := by
  have hr := p.U_abscissae.2.monotoneOn.mapsTo_Icc hx
  have hi := p.U_ordinates.2.antitoneOn.mapsTo_Icc hx
  rw [p.U_long_initial.1] at hr hi
  exact ⟨Icc_subset_Ioo p.E_bounds.1.1 (p.YU_re_hi B.τ_re) hr,
    Icc_subset_Ioc_left (p.YU_im_lo B.τ_im) hi⟩

theorem oU_coordinates_of_final (hfinal : (p.oU p.g).re < 892 / 1000) (hx : x ∈ Icc p.j p.g) :
    (p.oU x).re ∈ Ioo (888 / 1000) (892 / 1000) ∧
    (p.oU x).im ∈ Ioo (374 / 1000) (376 / 1000) := by
  exact ⟨⟨p.oU_re_lo hx, (p.U_disk_motion.1.monotoneOn.mapsTo_Icc hx).2.trans_lt hfinal⟩,
    ⟨p.oU_im_lo hx, p.oU_im_hi B.τ_im.2 hx⟩⟩

theorem U_disk_bounds (hx : x ∈ Icc p.j p.g) :
    ‖p.oU x - p.τ‖ < 5 / 100 ∧ p.U.radius x < 47 / 1000 := by
  have hr := p.oU_re_lt_tip (lt_trans (by norm_num) B.τ_re.1) hx
  refine ⟨norm_sub_lt_of_coords (a := 458 / 10000) (b := 117 / 10000) ?_ ?_
    (by norm_num) (by norm_num), (p.U_radius_bounds hx).2⟩
  · rw [abs_of_neg (sub_neg.mpr hr)]
    linarith only [p.oU_re_lo hx, B.τ_re.2]
  · exact abs_lt.mpr ⟨by linarith only [p.oU_im_lo hx, B.τ_im.2],
      by linarith only [p.oU_im_hi B.τ_im.2 hx, B.τ_im.1]⟩

theorem periodSites_ranges (hb : b ∈ p.periodSites) :
    b.1.re ∈ Ioc (54 / 100) 1 ∧
    (b.1.im ∈ Ioo (-84 / 100) (363 / 1000) ∨ b.1.im ∈ Ioc (408 / 1000) p.E.im) := by
  rcases hb with (rfl | ⟨θ, hθ, rfl⟩) | (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · obtain ⟨hr, hi⟩ := p.E_bounds
    exact ⟨⟨lt_trans (by norm_num) hr.1, hr.2.le.trans (by norm_num)⟩,
      .inr ⟨lt_trans (by norm_num) hi.1, le_rfl⟩⟩
  · obtain ⟨hr, hi⟩ := p.switch_arc_bounds hθ
    exact ⟨⟨lt_trans (by norm_num) hr.1, hr.2⟩,
      .inl ⟨lt_of_le_of_lt (by norm_num) hi.1, hi.2.trans (by norm_num)⟩⟩
  · obtain ⟨hr, hi⟩ := B.AU_bounds hx
    exact ⟨⟨lt_trans (by norm_num) hr.1, hr.2.le.trans (by norm_num)⟩,
      .inl ⟨lt_trans (by norm_num) hi.1, hi.2⟩⟩
  · obtain ⟨hr, hi⟩ := B.YU_bounds hx
    exact ⟨⟨lt_trans (by norm_num) hr.1, hr.2.le.trans (by norm_num)⟩, .inr hi⟩

theorem periodSites_coordinates (hb : b ∈ p.periodSites) :
    b.1.re ∈ Ioc (54 / 100) 1 ∧ b.1.im ∈ Ioc (-84 / 100) p.E.im := by
  obtain ⟨hr, hi⟩ := B.periodSites_ranges hb
  refine ⟨hr, ?_, (p.periodSites_projection hb).1⟩
  exact hi.elim (fun h => h.1) (fun h => lt_trans (by norm_num) h.1)

theorem periodSites_offsets (hb : b ∈ p.periodSites) :
    |b.1.re - p.τ.re| < 394 / 1000 ∧ |b.1.im - p.τ.im| < 1205 / 1000 := by
  obtain ⟨hr, hi⟩ := B.periodSites_coordinates hb
  constructor
  · exact abs_lt.mpr ⟨by linarith only [hr.1, B.τ_re.2], by linarith only [hr.2, B.τ_re.1]⟩
  · exact abs_lt.mpr ⟨by linarith only [hi.1, B.τ_im.2],
      by linarith only [hi.2, p.E_bounds.2.2, B.τ_im.1]⟩

theorem periodSites_bounds (hb : b ∈ p.periodSites) :
    b.1.re ∈ Ioc (54 / 100) 1 ∧ b.1.im ∈ Ioc (-84 / 100) p.E.im ∧
    p.E.im < 416 / 1000 ∧ ‖b.1 - p.τ‖ < 13 / 10 := by
  obtain ⟨hr, hi⟩ := B.periodSites_coordinates hb
  obtain ⟨hdx, hdy⟩ := B.periodSites_offsets hb
  exact ⟨hr, hi, p.E_bounds.2.2.trans (by norm_num),
    norm_sub_lt_of_coords hdx hdy (by norm_num) (by norm_num)⟩

theorem periodSites_ne_τ (hb : b ∈ p.periodSites) : b.1 ≠ p.τ := by
  intro he
  have hi := (B.periodSites_ranges hb).2
  rw [he] at hi
  rcases hi with hl | hu
  · linarith only [hl.2, B.τ_im.1]
  · linarith only [hu.1, B.τ_im.2]

theorem levelSites_ne_T {l : ℕ} (hb : b ∈ p.levelSites l) : b.1 ≠ p.T := by
  obtain ⟨a, ha, rfl⟩ := hb
  have hτ : p.place l p.τ = p.T := congrArg Prod.fst (p.placeSite_tip l)
  change p.place l a.1 ≠ p.T
  rw [← hτ, ← dist_pos, p.dist_place]
  exact mul_pos (p.scale_pos l) (dist_pos.mpr (B.periodSites_ne_τ ha))

end PeriodEndpointChecks

structure FuturePeriodChecks {fig : LimitFigureBounds} (p : RunTemplates fig) : Prop
    extends PeriodEndpointChecks p where
  κ_hi : p.κ < 371 / 10000

theorem FuturePeriodChecks.d_bounds {fig : LimitFigureBounds} {p : RunTemplates fig}
    (B : FuturePeriodChecks p) :
    p.d.re ∈ Ioo (899 / 1000) (900 / 1000) ∧ p.d.im ∈ Ioo (377 / 1000) (378 / 1000) :=
  p.d_bounds B.κ_hi B.τ_re B.τ_im

end

end DelaunayChains.LimitFigure
