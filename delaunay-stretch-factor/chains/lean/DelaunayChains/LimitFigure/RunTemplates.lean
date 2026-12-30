import DelaunayChains.LimitFigure.AnchoredAngles
import DelaunayChains.LimitFigure.PlanarRun

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open Complex (I)
open scoped ComplexConjugate

noncomputable section

def Qf : ℂ := -I
def Zf (s : ℝ) : ℂ := I * unitDir (-s)
def P (H : ℝ) : ℂ := Zf (2 * H)

theorem Zf_sub_Qf (s : ℝ) :
    Zf s - Qf = 2 * I * cos (s / 2) * unitDir (-(s / 2)) := by
  have hi : unitDir (π / 2) = I := by apply Complex.ext <;> simp
  have h := unitDir_chord (-(s / 2)) (π / 2 - s / 2)
  rw [show -(s / 2) + (π / 2 - s / 2) = π / 2 + -s by ring, unitDir_add, hi,
    show -(s / 2) - (π / 2 - s / 2) = -(π / 2) by ring, ← conj_unitDir (π / 2), hi,
    Complex.conj_I, sin_pi_div_two_sub] at h
  exact h

theorem P_sub_Qf (fig : LimitFigureBounds) :
    P fig.H - Qf = 2 * I * fig.H * unitDir (-fig.H) := by
  rw [P, Zf_sub_Qf, mul_div_cancel_left₀ _ two_ne_zero, fig.hH_root.2.2]

theorem P_re (fig : LimitFigureBounds) : (P fig.H).re = 2 * fig.H * sin fig.H := by
  simpa [Qf] using congrArg Complex.re (P_sub_Qf fig)

theorem anchor_angle_signs (fig : LimitFigureBounds) {x : ℝ} (hx : x ∈ J_anchor fig.H) :
    0 < cos x ∧ sin x < 0 := by
  have hl : -(π / 2) < x :=
    lt_of_lt_of_le (neg_lt_neg (fig.hH_root.2.1.trans_le one_le_pi_div_two)) hx.1
  have hr : x < 0 := hx.2.trans_lt (by norm_num [g0_center])
  exact ⟨cos_pos_of_mem_Ioo ⟨hl, hr.trans pi_div_two_pos⟩,
    sin_neg_of_neg_of_neg_pi_lt hr (by linarith only [hl, pi_pos])⟩

structure RunTemplates (fig : LimitFigureBounds) where
  C : ℝ
  g : ℝ
  q : ℝ
  hC : C ∈ boxI
  hB : (g, q) ∈ boxB

namespace RunTemplates

def stationary (fig : LimitFigureBounds) : RunTemplates fig :=
  ⟨fig.C_star, fig.g_star, fig.q_star, fig.hrootA.1, fig.hrootA.2.1⟩

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

def w : ℝ := fig.wfun p.q
def u : ℝ := p.g + p.q - p.w
def j : ℝ := j_arg fig.wfun p.g p.q

theorem neg_j : -p.j = p.u := by unfold j j_arg u w; ring

theorem order : -fig.H < p.j ∧ p.j < p.g := switch_order fig p.hB p.hB

theorem U_span_bounds : p.g - p.j ∈ Ioo (1149 / 10000) (1151 / 10000) := by
  have hg := abs_le.mp p.hB.1
  unfold g0_center at hg
  have hu : 3989 / 10000 < p.u ∧ p.u < 399 / 1000 := fig.hstrip_u _ p.hB
  constructor <;> linarith only [hg, p.neg_j, hu]

theorem U_span_lt : p.g - p.j < 1151 / 10000 := p.U_span_bounds.2

theorem q_mem : p.q ∈ Ioo (0 : ℝ) π := by
  have hq := q_mem_quadrant p.hB
  exact ⟨hq.1, hq.2.trans (half_lt_self pi_pos)⟩

theorem switchAngle : IsSwitchAngle p.q p.w := fig.hwfun_spec _ p.q_mem.1 p.q_mem.2

theorem sin_q_pos : 0 < sin p.q := sin_pos_of_pos_of_lt_pi p.q_mem.1 p.q_mem.2

theorem sin_w_pos : 0 < sin p.w :=
  sin_pos_of_pos_of_lt_pi p.switchAngle.1 (p.switchAngle.2.1.trans p.q_mem.2)

def E : ℂ := unitDir (p.g + p.q)
def Bf : ℂ := unitDir (p.g - p.q)
def Df : ℂ := unitDir (p.u - p.w)

theorem E_sub_Bf : p.E - p.Bf = 2 * I * sin p.q * unitDir p.g := unitDir_chord p.g p.q

theorem E_sub_Df : p.E - p.Df = 2 * I * sin p.w * unitDir p.u := by
  rw [E, Df, show p.g + p.q = p.u + p.w from (sub_add_cancel _ _).symm, unitDir_chord]

theorem Df_re_sub_E_re : p.Df.re - p.E.re = 2 * sin p.w * sin p.u := by
  have h := congrArg Complex.re p.E_sub_Df
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, unitDir_im] at h
  linarith only [h]

def switchLabel (θ : ℝ) : ℝ := θ - (p.g - p.q) - 2 * sin p.q

theorem switch_span : p.u - p.w - (p.g - p.q) = 2 * (p.q - p.w) := by unfold u; ring

theorem switchLabel_start : p.switchLabel (p.g - p.q) = -(2 * sin p.q) := by
  rw [switchLabel, sub_self, zero_sub]

theorem switchLabel_end : p.switchLabel (p.u - p.w) = 2 * sin p.w := by
  rw [switchLabel, p.switch_span]
  linarith only [p.switchAngle.2.2]

def M : PlanarRun := planarFlow (-fig.H) (fig.tFam p.C) fig.H (P fig.H) (2 * fig.H)

def U : PlanarRun := planarFlow p.j (fig.tFam p.C) (sin p.w) (conj p.Df) (2 * sin p.w)

def AU (x : ℝ) : ℂ := conj (p.U.A x)
def YU (x : ℝ) : ℂ := conj (p.U.Y x)
def oU (x : ℝ) : ℂ := conj (p.U.center x)

theorem YU_eq (x : ℝ) : p.YU x = p.AU x + 2 * I * p.U.h x * unitDir (-x) :=
  p.U.conj_Y x

theorem oU_eq (x : ℝ) : p.oU x = p.AU x - p.U.radius x * unitDir (-p.U.alpha x) :=
  p.U.conj_center x

theorem M_subset_anchor : Icc (-fig.H) p.g ⊆ J_anchor fig.H :=
  Icc_subset_Icc le_rfl (g_mem_anchor fig p.hB).2

theorem U_subset_M : Icc p.j p.g ⊆ Icc (-fig.H) p.g := Icc_subset_Icc p.order.1.le le_rfl

theorem isRun_M : IsPlanarRun p.C (-fig.H) p.g p.M :=
  matched_planarFlow fig p.hC p.M_subset_anchor fig.hH_root.1 _ _

theorem isRun_U : IsPlanarRun p.C p.j p.g p.U :=
  matched_planarFlow fig p.hC (p.U_subset_M.trans p.M_subset_anchor) p.sin_w_pos _ _

theorem M_initial :
    p.M.h (-fig.H) = fig.H ∧ p.M.A (-fig.H) = P fig.H ∧ p.M.FA (-fig.H) = 2 * fig.H :=
  planarFlow_initial _ _ _ _ _

theorem U_initial :
    p.U.h p.j = sin p.w ∧ p.AU p.j = p.Df ∧ p.U.FA p.j = 2 * sin p.w := by
  have h := planarFlow_initial p.j (fig.tFam p.C) (sin p.w) (conj p.Df) (2 * sin p.w)
  exact ⟨h.1, by simp only [AU, U, h.2.1, starRingEnd_self_apply], h.2.2⟩

theorem M_long_initial : p.M.Y (-fig.H) = Qf ∧ p.M.FY (-fig.H) = 0 := by
  obtain ⟨hh, hA, hF⟩ := p.M_initial
  simp only [PlanarRun.Y, PlanarRun.FY, hh, hA, hF, ← P_sub_Qf fig, sub_sub_cancel, sub_self,
    and_self]

theorem U_long_initial : p.YU p.j = p.E ∧ p.U.FY p.j = 0 := by
  obtain ⟨hh, hA, hF⟩ := p.U_initial
  constructor
  · rw [p.YU_eq, hA, hh, p.neg_j, ← p.E_sub_Df]
    ring
  · rw [PlanarRun.FY, hh, hF, sub_self]

theorem M_center_initial :
    p.M.center (-fig.H) =
      (sin fig.H - fig.H * ell (p.M.t (-fig.H)) / p.M.t (-fig.H)) • unitDir (-fig.H) := by
  have hA : p.M.A (-fig.H) - 0 =
      (sin fig.H + p.M.h (-fig.H) * I) * unitDir (-fig.H) := by
    rw [sub_zero, p.M_initial.2.1, p.M_initial.1, P, Zf,
      show -(2 * fig.H) = -fig.H + -fig.H by ring, unitDir_add, ← mul_assoc]
    congr 1
    apply Complex.ext <;> simp [fig.hH_root.2.2, -Complex.ofReal_sin]
  simpa only [sub_zero, p.M_initial.1] using
    p.isRun_M.center_sub_eq (left_mem_Icc.mpr (p.order.1.trans p.order.2).le) hA

theorem U_center_initial :
    p.oU p.j = (cos p.w - sin p.w * ell (p.U.t p.j) / p.U.t p.j) • unitDir p.u := by
  have hA : p.U.A p.j - 0 = (cos p.w + p.U.h p.j * I) * unitDir p.j := by
    rw [sub_zero, p.U_initial.1, ← Complex.exp_ofReal_mul_I, ← unitDir, mul_comm,
      ← unitDir_add]
    apply Complex.conjLIE.injective
    rw [Complex.conjLIE_apply, ← AU, p.U_initial.2.1, Complex.conjLIE_apply, conj_unitDir,
      neg_add, p.neg_j, Df, sub_eq_add_neg]
  have h := p.isRun_U.center_sub_eq (left_mem_Icc.mpr p.order.2.le) hA
  rw [sub_zero, p.U_initial.1] at h
  change Complex.conjLIE (p.U.center p.j) = _
  rw [h, map_smul, Complex.conjLIE_apply, conj_unitDir, p.neg_j]

def lambda0 : ℝ := sin p.w / p.M.h p.j

theorem hM_j_pos : 0 < p.M.h p.j := p.isRun_M.positive p.j ⟨p.order.1.le, p.order.2.le⟩

theorem lambda0_pos : 0 < p.lambda0 := div_pos p.sin_w_pos p.hM_j_pos

end RunTemplates

end

end DelaunayChains.LimitFigure
