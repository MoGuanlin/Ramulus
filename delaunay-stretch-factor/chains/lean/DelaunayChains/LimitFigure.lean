import DelaunayChains.Interfaces
import DelaunayChains.LimitFigure.CentralArm
import DelaunayChains.LimitFigure.FigureLabel
import DelaunayChains.LimitFigure.OrdinateComparison
import DelaunayChains.LimitFigure.PeriodicSpeed
import DelaunayChains.LimitFigure.ProfileSecondDerivative
import DelaunayChains.LimitFigure.RunScaling
import DelaunayChains.LimitFigure.StationaryLocalization
import DelaunayChains.LimitFigure.TipSensitivity

namespace DelaunayChains.LimitFigure

open RunTemplates
open scoped InnerProductSpace

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem U_alpha_bounds_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0)
    {x : ℝ} (hx : x ∈ Set.Icc p.j p.g) :
    p.U.alpha x ∈ Set.Ioo (286 / 1000) (315 / 1000) :=
  p.U_alpha_bounds hx (p.U_control_affine hD hx).1 (p.U_control_upper_of_D_g hD hx)

theorem AU_re_gain_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    (p.AU p.g).re - p.Df.re ∈ Set.Ioo (354 / 1000000) (421 / 1000000) :=
  p.AU_re_gain (fun _ hx => p.U_sin_alpha_bounds (p.U_alpha_bounds_of_D_g hD hx))
    (p.U_label_gain_of_D_g hD)

theorem AU_im_gain_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    (p.AU p.g).im - p.Df.im ∈ Set.Ioo (1194 / 1000000) (1301 / 1000000) :=
  p.AU_im_gain (fun _ hx => p.U_cos_alpha_bounds (p.U_alpha_bounds_of_D_g hD hx))
    (p.U_label_gain_of_D_g hD)

theorem AU_im_gain_upper_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    (p.AU p.g).im - p.Df.im < 1235 / 1000000 := by
  have hv (x) (hx : x ∈ Set.Icc p.j p.g) :
      p.U.v x / p.U.h x * Real.cos (p.U.alpha x) ≤
        ordinateMajorant (x - p.j) / p.U.t x - ordinateMajorant.slope (x - p.j) := by
    have ht := p.isRun_U.control_mem hx
    rw [PlanarRun.v, runSpeed_div_height_eq (p.isRun_U.positive x hx) ht]
    exact ordinateMajorant.velocity_le (Set.mem_Icc_of_Ico (p.U_elapsed hx))
      ⟨by linarith only [p.neg_j, p.u_bounds.1], by linarith only [p.neg_j, p.u_bounds.2]⟩
      ht (p.U_control_affine hD hx).2.le
  have hg := Set.right_mem_Icc.mpr p.order.2.le
  have hn := mul_nonneg (p.isRun_U.positive p.g hg).le
    (ordinateMajorant.nonneg (Set.mem_Icc_of_Ico (p.U_elapsed hg)))
  exact (p.AU_im_gain_le_of_velocity hv hg).trans_lt (by linarith only [hn, p.sin_w_bounds_tight.2])

theorem τ_re_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    p.τ.re ∈ Set.Ioo (9337 / 10000) (9338 / 10000) :=
  p.τ_re_bounds ⟨p.κ_lower_of_ode, p.κ_upper_of_D_g hD⟩ (p.AU_re_gain_of_D_g hD)

theorem τ_im_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0) :
    p.τ.im ∈ Set.Ioo (3643 / 10000) (3644 / 10000) := by
  have hκ : p.κ ∈ Set.Ioo (37 / 1000) (371 / 10000) :=
    ⟨p.κ_lower_of_ode, p.κ_upper_of_D_g hD⟩
  exact ⟨(p.τ_im_bounds_of_gain hκ (p.AU_im_gain_of_D_g hD)).1,
    p.τ_im_lt_of_gain hκ (p.AU_im_gain_upper_of_D_g hD) (by norm_num) (by norm_num)⟩

theorem oU_re_bounds_of_D_g (hD : D_g fig p.C (p.g, p.q) = 0)
    {x : ℝ} (hx : x ∈ Set.Icc p.j p.g) :
    (p.oU x).re ∈ Set.Ioo (888 / 1000) (892 / 1000) :=
  ⟨p.oU_re_lo hx, (p.U_disk_motion.1.monotoneOn.mapsTo_Icc hx).2.trans_lt
    (p.oU_final_re_hi hD (p.τ_re_of_D_g hD).2)⟩

theorem stationary_τ_re (fig : LimitFigureBounds) :
    (stationary fig).τ.re ∈ Set.Ioo (9337 / 10000) (9338 / 10000) :=
  (stationary fig).τ_re_of_D_g (angularGradient_star fig).1

theorem stationary_τ_im_bounds (fig : LimitFigureBounds) :
    (stationary fig).τ.im ∈ Set.Ioo (3643 / 10000) (36447 / 100000) :=
  (stationary fig).τ_im_bounds_of_gain (stationary_κ_bounds fig)
    ((stationary fig).AU_im_gain_of_D_g (angularGradient_star fig).1)

theorem stationary_tip_determinant (fig : LimitFigureBounds) :
    let p := stationary fig
    23 / 10000 < ⟪Complex.I * p.Df, p.τ⟫_ℝ :=
  (stationary fig).tip_determinant (stationary_τ_re fig).2 (stationary_τ_im_bounds fig).1

theorem stationary_τ_im (fig : LimitFigureBounds) :
    (stationary fig).τ.im ∈ Set.Ioo (3643 / 10000) (3644 / 10000) :=
  (stationary fig).τ_im_of_D_g (angularGradient_star fig).1

theorem stationary_periodEndpointChecks (fig : LimitFigureBounds) :
    PeriodEndpointChecks (stationary fig) :=
  ⟨stationary_τ_re fig, stationary_τ_im fig⟩

theorem stationary_periodEndpointChecks_iff (fig : LimitFigureBounds) :
    PeriodEndpointChecks (stationary fig) ↔
      (stationary fig).τ.im ∈ Set.Ioo (3643 / 10000) (3644 / 10000) :=
  ⟨fun B => B.τ_im, fun hi => ⟨stationary_τ_re fig, hi⟩⟩

end RunTemplates

theorem RunTemplates.F_tip_ratio_eq_N {fig : LimitFigureBounds} (p : RunTemplates fig)
    (hinj : Set.InjOn Prod.fst p.figureSites) :
    (p.F (toPt p.T) - p.F (toPt (pointStar p.T))) / dist (toPt (pointStar p.T)) (toPt p.T) =
      N fig p.C (p.g, p.q) := by
  rw [p.F_tip hinj, p.F_tipStar hinj]
  exact p.tip_pair_ratio_eq_N

noncomputable def figureContractOfChecks (fig : LimitFigureBounds)
    (B : PeriodEndpointChecks (stationary fig)) : Interfaces.FigureContract fig where
  Sigma := (stationary fig).Sigma
  F_label := (stationary fig).F
  T_tip := toPt (stationary fig).T
  T_tip_star := toPt (pointStar (stationary fig).T)
  T_x := (stationary fig).T.re
  L_tip := (stationary fig).L
  hTx_pos := (stationary fig).T_re_pos
  hL_eq := stationary_calibration fig
  hT_mem := (stationary fig).tip_mem_Sigma
  hTstar_mem := (stationary fig).tipStar_mem_Sigma
  hdist_tips := (stationary fig).dist_tips_eq
  hlabel_tips := (stationary fig).F_sub_tips B.injOn_fst_figureSites
  hSigma_compact := (stationary fig).isCompact_Sigma
  hF_cont := (stationary fig).continuousOn_F B.injOn_fst_figureSites

noncomputable def figureContractOfTipOrdinate (fig : LimitFigureBounds)
    (hi : (stationary fig).τ.im ∈ Set.Ioo (3643 / 10000) (3644 / 10000)) :
    Interfaces.FigureContract fig :=
  figureContractOfChecks fig ((stationary_periodEndpointChecks_iff fig).mpr hi)

noncomputable def figureContract (fig : LimitFigureBounds) : Interfaces.FigureContract fig :=
  figureContractOfChecks fig (stationary_periodEndpointChecks fig)

namespace PeriodEndpointChecks

variable {fig : LimitFigureBounds} (B : PeriodEndpointChecks (stationary fig))

include B in
theorem futurePeriodChecks : FuturePeriodChecks (stationary fig) :=
  ⟨B, (stationary_κ_bounds fig).2⟩

include B in
theorem d_bounds :
    let p := stationary fig
    p.d.re ∈ Set.Ioo (899 / 1000) (900 / 1000) ∧ p.d.im ∈ Set.Ioo (377 / 1000) (378 / 1000) :=
  B.futurePeriodChecks.d_bounds

include B in
theorem oU_re_hi :
    let p := stationary fig
    (p.oU p.g).re < 892 / 1000 :=
  (stationary fig).oU_final_re_hi (angularGradient_star fig).1 B.τ_re.2

include B in
theorem oU_coordinates {x : ℝ} (hx : x ∈ Set.Icc (stationary fig).j (stationary fig).g) :
    let p := stationary fig
    (p.oU x).re ∈ Set.Ioo (888 / 1000) (892 / 1000) ∧
    (p.oU x).im ∈ Set.Ioo (374 / 1000) (376 / 1000) :=
  B.oU_coordinates_of_final B.oU_re_hi hx

theorem F_label_site {z : ℂ} {b : ℝ} (hs : (z, b) ∈ (stationary fig).figureSites) :
    (figureContractOfChecks fig B).F_label (toPt z) = b :=
  (stationary fig).F_site B.injOn_fst_figureSites hs

theorem F_label_reflection (a : Pt) :
    let P := figureContractOfChecks fig B
    P.F_label (mapPt pointStar a) = -P.F_label a :=
  (stationary fig).F_reflection B.injOn_fst_figureSites a

theorem F_label_chord {D : Disk} {a b : Pt} (h : (stationary fig).GeneratingChord D a b) :
    let P := figureContractOfChecks fig B
    |P.F_label a - P.F_label b| ≤ dist a b :=
  h.F_le B.injOn_fst_figureSites

end PeriodEndpointChecks

end DelaunayChains.LimitFigure
