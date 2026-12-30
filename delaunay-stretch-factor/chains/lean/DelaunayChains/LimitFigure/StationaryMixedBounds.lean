import DelaunayChains.LimitFigure.AngularSensitivity
import DelaunayChains.LimitFigure.RunBounds
import DelaunayChains.LimitFigure.StationaryBounds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig) {x : ℝ}

theorem M_abscissa_strictMonoOn :
    StrictMonoOn (fun u => (p.M.A u).re) (Icc (-fig.H) p.g) := by
  have hd (u) (hu : u ∈ Icc (-fig.H) p.g) := (p.isRun_M.scalar.flow u hu).horizontal
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := fun u => p.M.v u * sin (p.M.alpha u)) (HasDerivWithinAt.continuousOn hd)
    (fun u hu => (hd u (interior_subset hu)).mono interior_subset) ?_
  intro u hu
  have hi := interior_subset hu
  exact mul_pos (p.isRun_M.speeds hi).1
    (lt_trans (by norm_num) (fig.hstrip_angles p.C p.hC u (p.M_subset_anchor hi)).1)

theorem dotZ_pos (hx : x ∈ Icc (-fig.H) p.g) : 0 < dotZ fig p.C x := by
  have ha := left_mem_Icc.mpr (hx.1.trans hx.2)
  have h := p.M_abscissa_strictMonoOn.monotoneOn ha hx hx.1
  rw [p.M_initial.2.1] at h
  rw [← mul_pos_iff_of_pos_left (p.isRun_M.positive x hx), p.M_mul_dotZ hx]
  exact lt_of_lt_of_le (lt_trans (by norm_num) (P_bounds fig).1.1) h

theorem strictMonoOn_dotZ : StrictMonoOn (dotZ fig p.C) (Icc (-fig.H) p.g) := by
  intro u hu v hv huv
  have ha := left_mem_Icc.mpr (hu.1.trans hu.2)
  have hh := p.isRun_M.scalar.height_strictAntiOn (p.isRun_M.positive _ ha) hu hv huv
  rw [← mul_lt_mul_iff_right₀ (p.isRun_M.positive v hv), p.M_mul_dotZ hv]
  exact (mul_lt_mul_of_pos_right hh (p.dotZ_pos hu)).trans
    ((p.M_mul_dotZ hu).trans_lt (p.M_abscissa_strictMonoOn hu hv huv))

theorem dotZ_g_lt : dotZ fig p.C p.g < 316 / 100 := by
  have hj : p.j ∈ Icc (-fig.H) p.g := ⟨p.order.1.le, p.order.2.le⟩
  have hg := right_mem_Icc.mpr (hj.1.trans hj.2)
  have hw : dotW fig p.C p.j < dotZ fig p.C p.g := by
    rw [dotW_eq fig p.hC (p.M_subset_anchor hj)]
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg two_pos
      (anchor_angle_signs fig (p.M_subset_anchor hj)).2)).trans
        (p.strictMonoOn_dotZ hj hg p.order.2)
  obtain ⟨hr, hr'⟩ := fig.hstrip_rho _ p.hB
  have hsub := mul_lt_mul_of_pos hr' hw hr (p.dotZ_pos hg)
  have hd : D_C fig p.C (p.g, p.q) < 3 := (fig.hD_C_bounds _ p.hC _ p.hB).2
  rw [D_C_eq fig p.hC p.hB] at hd
  change dotZ fig p.C p.g - rho_ratio fig.wfun p.q * dotW fig p.C p.j < 3 at hd
  linarith only [hd, hsub]

theorem dotZ_bounds (hx : x ∈ Icc (-fig.H) p.g) :
    dotZ fig p.C x ∈ Ioo (0 : ℝ) (316 / 100) :=
  ⟨p.dotZ_pos hx, (p.strictMonoOn_dotZ.monotoneOn hx (right_mem_Icc.mpr
    (hx.1.trans hx.2)) hx.2).trans_lt p.dotZ_g_lt⟩

theorem abs_dotW_lt (hx : x ∈ Icc (-fig.H) p.g) :
    |dotW fig p.C x| < 316 / 100 := by
  obtain ⟨hl, hu⟩ := p.dotZ_bounds hx
  rw [dotW_eq fig p.hC (p.M_subset_anchor hx), abs_lt]
  exact ⟨by linarith only [hl, neg_one_le_sin x],
    by linarith only [hu, (anchor_angle_signs fig (p.M_subset_anchor hx)).2]⟩

theorem neg_k_C_bounds (hx : x ∈ Icc (-fig.H) p.g) :
    -k_C x (fig.tFam p.C x) ∈ Ioo (0 : ℝ) (4 / 10) := by
  have hi := p.M_subset_anchor hx
  have ht := (matched_control fig p.hC hi).mem_Ioo
  have hs := fig.hstrip_angles p.C p.hC x hi
  have he : 47 / 100 < ell (fig.tFam p.C x) := by
    apply lt_sqrt_of_sq_lt
    linarith only [pow_le_pow_left₀ ht.1.le (fig.hstrip_t _ p.hC _ hi).2.1.le 2]
  have hl : 0 < 1 / ell (fig.tFam p.C x) - 1 := by
    rw [sub_pos, lt_div_iff₀ (ell_pos ht), one_mul]
    exact (sqrt_lt' one_pos).mpr (by linarith only [sq_pos_of_pos ht.1])
  have hu : 1 / ell (fig.tFam p.C x) - 1 < 23 / 20 := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (ell_pos ht)]
    linarith only [he]
  rw [k_C, neg_mul, neg_neg]
  exact ⟨mul_pos hl (lt_trans (by norm_num) hs.1),
    (mul_lt_mul_of_pos hu hs.2.1 hl (by norm_num)).trans (by norm_num)⟩

theorem dotZVelocity_bounds (hx : x ∈ Icc (-fig.H) p.g) :
    dotZVelocity fig p.C x ∈ Ioo (0 : ℝ) (64 / 10) := by
  obtain ⟨hl, hu⟩ := p.dotZ_bounds hx
  obtain ⟨hk, hk'⟩ := p.neg_k_C_bounds hx
  have ht := (fig.hstrip_t _ p.hC _ (p.M_subset_anchor hx)).1
  have hp : 0 < fig.tFam p.C x := lt_trans (by norm_num) ht
  rw [dotZVelocity, sub_eq_add_neg]
  exact ⟨div_pos (add_pos hl hk) hp, (div_lt_iff₀ hp).mpr (by linarith only [hu, hk', ht])⟩

theorem dotWVelocity_bounds (hx : x ∈ Icc (-fig.H) p.g) :
    dotWVelocity fig p.C x ∈ Ioo (0 : ℝ) (84 / 10) := by
  obtain ⟨hl, hu⟩ := p.dotZVelocity_bounds hx
  exact ⟨add_pos hl (mul_pos two_pos (anchor_angle_signs fig (p.M_subset_anchor hx)).1),
    by unfold dotWVelocity; linarith only [hu, cos_le_one x]⟩

theorem abs_rho_mul_dotWVelocity_lt :
    |rho_ratio fig.wfun p.q * dotWVelocity fig p.C p.j| < 42 / 100 := by
  obtain ⟨hr, hr'⟩ := fig.hstrip_rho _ p.hB
  obtain ⟨hl, hu⟩ := p.dotWVelocity_bounds ⟨p.order.1.le, p.order.2.le⟩
  rw [abs_of_pos (mul_pos hr hl)]
  exact (mul_lt_mul_of_pos hr' hu hr (by norm_num)).trans_eq (by norm_num)

theorem abs_D_Cg_lt : |D_Cg fig p.C (p.g, p.q)| < 7 := by
  obtain ⟨hl, hu⟩ := p.dotZVelocity_bounds (right_mem_Icc.mpr (p.order.1.trans p.order.2).le)
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_of_pos hl]
  exact (add_lt_add hu p.abs_rho_mul_dotWVelocity_lt).trans (by norm_num)

theorem abs_D_Cq_lt : |D_Cq fig p.C (p.g, p.q)| < 4 := by
  have hw := p.abs_dotW_lt ⟨p.order.1.le, p.order.2.le⟩
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_neg, abs_mul _ (j_q fig p.q)]
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) p.abs_rho_q_lt.le).trans_lt hw
  have h₂ := (mul_le_of_le_one_right (abs_nonneg _) p.abs_j_q_le).trans_lt
    p.abs_rho_mul_dotWVelocity_lt
  exact (add_lt_add h₁ h₂).trans (by norm_num)

end RunTemplates

def mixedFromRun (fig : LimitFigureBounds) (C : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  let M := anchorRun fig C
  let zd := fun x => (M.A x).re / M.h x
  let z1d := fun x =>
    let t := fig.tFam C x
    (zd x + (1 / ell t - 1) * (sin x * ell t + cos x * t)) / t
  let j := j_arg fig.wfun y.1 y.2
  let r := rho_ratio fig.wfun y.2
  let wd := zd j + 2 * sin j
  let w1d := z1d j + 2 * cos j
  (z1d y.1 + r * w1d, -rho_q fig y.2 * wd - r * w1d * j_q fig y.2)

variable (fig : LimitFigureBounds) {C C' : ℝ} {y : ℝ × ℝ}

theorem mixedFromRun_eq (hC : C ∈ boxI) (hy : y ∈ boxB) :
    mixedFromRun fig C y = (D_Cg fig C y, D_Cq fig C y) := by
  have hj := j_mem_anchor fig hy
  simp only [D_Cg, D_Cq, dotWVelocity, dotW_eq fig hC hj, dotZ_eq_anchorRun_re_div fig hC hj,
    dotZVelocity_eq_anchorRun fig hC (g_mem_anchor fig hy), dotZVelocity_eq_anchorRun fig hC hj]
  rfl

theorem mixed_sq_lt (hC : C ∈ boxI) (hy : y ∈ boxB) :
    D_Cg fig C y ^ 2 + D_Cq fig C y ^ 2 < 100 := by
  let p : RunTemplates fig := ⟨C, y.1, y.2, hC, hy⟩
  have hg := sq_lt_sq.mpr (p.abs_D_Cg_lt.trans_le (le_abs_self _))
  have hq := sq_lt_sq.mpr (p.abs_D_Cq_lt.trans_le (le_abs_self _))
  exact (add_lt_add hg hq).trans (by norm_num)

theorem mixedFromRun_sq_lt (hC : C ∈ boxI) (hy : y ∈ boxB) :
    (mixedFromRun fig C y).1 ^ 2 + (mixedFromRun fig C y).2 ^ 2 < 100 := by
  rw [mixedFromRun_eq fig hC hy]
  exact mixed_sq_lt fig hC hy

def angularGradient (C : ℝ) (y : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (D_g fig C y, D_q fig C y)

def mixedGradient (C : ℝ) (y : ℝ × ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (D_Cg fig C y, D_Cq fig C y)

theorem norm_angularGradient (C : ℝ) (y : ℝ × ℝ) :
    ‖angularGradient fig C y‖ = √(D_g fig C y ^ 2 + D_q fig C y ^ 2) :=
  Complex.norm_eq_sqrt_sq_add_sq _

theorem norm_mixedGradient (C : ℝ) (y : ℝ × ℝ) :
    ‖mixedGradient fig C y‖ = √(D_Cg fig C y ^ 2 + D_Cq fig C y ^ 2) :=
  Complex.norm_eq_sqrt_sq_add_sq _

theorem hasDerivWithinAt_angularGradient (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun c => angularGradient fig c y) (mixedGradient fig C y) boxI C :=
  Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivWithinAt C
    (hasDerivWithinAt_angularGradient_level fig hC hy)

theorem norm_mixedGradient_lt (hC : C ∈ boxI) (hy : y ∈ boxB) :
    ‖mixedGradient fig C y‖ < 10 := by
  rw [norm_mixedGradient, sqrt_lt' (by norm_num)]
  exact (mixed_sq_lt fig hC hy).trans_eq (by norm_num)

theorem norm_angularGradient_sub_le (hC : C ∈ boxI) (hC' : C' ∈ boxI) (hy : y ∈ boxB) :
    ‖angularGradient fig C' y - angularGradient fig C y‖ ≤ 10 * |C' - C| := by
  rw [← Real.norm_eq_abs]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun c => angularGradient fig c y) (f' := fun c => mixedGradient fig c y)
    (fun _ hc => hasDerivWithinAt_angularGradient fig hc hy)
    (fun _ hc => (norm_mixedGradient_lt fig hc hy).le) hC hC'

theorem norm_angularGradient_near_of_center
    (hc : ‖angularGradient fig c0_center centerAngles‖ < 1 / 10 ^ 12)
    (h : |C - c0_center| ≤ 1 / 10 ^ 13) :
    ‖angularGradient fig C centerAngles‖ < 2 / 10 ^ 12 := by
  have hd := norm_angularGradient_sub_le fig c0_center_mem_boxI (mem_boxI_of_near h)
    centerAngles_mem_boxB
  calc
    _ ≤ _ := norm_le_norm_sub_add _ (angularGradient fig c0_center centerAngles)
    _ < 10 * (1 / 10 ^ 13) + 1 / 10 ^ 12 :=
      add_lt_add_of_le_of_lt (hd.trans (mul_le_mul_of_nonneg_left h (by norm_num))) hc
    _ = _ := by norm_num

end

end DelaunayChains.LimitFigure
