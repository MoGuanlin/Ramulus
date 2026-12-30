import DelaunayChains.LimitFigure.StationaryFirstMinor
import DelaunayChains.LimitFigure.StationaryMixedBounds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped InnerProductSpace

noncomputable section

section FirstMinor

variable (fig : LimitFigureBounds) {C x : ℝ} {y : ℝ × ℝ}

theorem anchorZAcceleration_eq_V0pp (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    anchorZAcceleration fig C x = V0pp_fun C x (fig.tFam C x) + B_coef C x := by
  rw [anchorZAcceleration, V0pp_fun_eq _ _ (matched_control fig hC hx).mem_Ioo]
  ring

theorem anchorWAcceleration_eq_V0pp (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    anchorWAcceleration fig C x = V0pp_fun C x (fig.tFam C x) - B_coef C x := by
  rw [anchorWAcceleration, anchorZAcceleration_eq_V0pp fig hC hx, B_coef]
  ring

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem anchorZAcceleration_g_gt : 23 / 100 < anchorZAcceleration fig p.C p.g := by
  rw [anchorZAcceleration_eq_V0pp fig p.hC (g_mem_anchor fig p.hB)]
  exact lt_of_eq_of_lt (by norm_num) (add_lt_add p.V0pp_g_gt p.B_coef_g_gt)

theorem anchorWAcceleration_j_lt : anchorWAcceleration fig p.C p.j < 4 := by
  have hj : p.j ∈ J_anchor fig.H := j_mem_anchor fig p.hB
  rw [anchorWAcceleration_eq_V0pp fig p.hC hj, sub_eq_add_neg]
  exact (add_lt_add p.V0pp_j_lt (p.neg_B_coef_lt p.j)).trans (by norm_num)

end RunTemplates

theorem D_gg_gt (hC : C ∈ boxI) (hy : y ∈ boxB) :
    3 / 100 < D_gg fig C y := by
  let p : RunTemplates fig := ⟨C, y.1, y.2, hC, hy⟩
  obtain ⟨hr, hr'⟩ := fig.hstrip_rho _ hy
  have hw := mul_lt_mul_of_pos hr' p.anchorWAcceleration_j_lt hr (by norm_num)
  exact lt_of_eq_of_lt (by norm_num) (sub_lt_sub p.anchorZAcceleration_g_gt hw)

theorem first_minor_pos (hC : C ∈ boxI) (hy : y ∈ boxB) :
    0 < D_gg fig C y - 3 / 1000 :=
  sub_pos.mpr (lt_trans (by norm_num) (D_gg_gt fig hC hy))

end FirstMinor

variable (fig : LimitFigureBounds) {C t : ℝ} {p y : ℝ × ℝ}

def angularSlope (C : ℝ) (p v : ℝ × ℝ) : ℝ :=
  D_g fig C p * v.1 + D_q fig C p * v.2

theorem abs_angularSlope_le (C : ℝ) (p v : ℝ × ℝ) :
    |angularSlope fig C p v| ≤ ‖angularGradient fig C p‖ * angularLength v := by
  let z := Complex.equivRealProdCLM.symm v
  have he : angularSlope fig C p v = ⟪angularGradient fig C p, z⟫_ℝ := by
    rw [real_inner_comm, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add]
    rfl
  rw [he, show angularLength v = ‖z‖ from (Complex.norm_eq_sqrt_sq_add_sq z).symm]
  exact abs_real_inner_le_norm _ _

theorem differentiableOn_D_partials (hC : C ∈ boxI) :
    DifferentiableOn ℝ (D_g fig C) boxB ∧ DifferentiableOn ℝ (D_q fig C) boxB := by
  have hz : DifferentiableOn ℝ (anchorZVelocity fig C) (J_anchor fig.H) :=
    fun _ hx => (hasDerivWithinAt_anchorZVelocity_time fig hC hx).differentiableWithinAt
  have hw : DifferentiableOn ℝ (anchorW fig C) (J_anchor fig.H) :=
    fun _ hx => (hasDerivWithinAt_anchorW_time fig hC hx).differentiableWithinAt
  have hv : DifferentiableOn ℝ (anchorWVelocity fig C) (J_anchor fig.H) :=
    fun _ hx => (hasDerivWithinAt_anchorWVelocity_time fig hC hx).differentiableWithinAt
  let j := fun z : ℝ × ℝ => j_arg fig.wfun z.1 z.2
  have hj : DifferentiableOn ℝ j boxB := fun _ h =>
    ((contDiffAt_switch fig h).2.2.differentiableAt (by simp)).differentiableWithinAt
  have hmap : MapsTo j boxB (J_anchor fig.H) := fun _ h => j_mem_anchor fig h
  have hr : DifferentiableOn ℝ (fun z : ℝ × ℝ => rho_ratio fig.wfun z.2) boxB :=
    fun z h => ((hasDerivAt_rho_ratio fig (q_mem_quadrant h)).differentiableAt.comp z
      differentiableAt_snd).differentiableWithinAt
  have hrq : DifferentiableOn ℝ (fun z : ℝ × ℝ => rho_q fig z.2) boxB :=
    fun z h => ((hasDerivAt_rho_q fig (q_mem_quadrant h)).differentiableAt.comp z
      differentiableAt_snd).differentiableWithinAt
  have hjq : DifferentiableOn ℝ (fun z : ℝ × ℝ => j_q fig z.2) boxB :=
    fun z h => ((hasDerivAt_j_q fig (q_mem_quadrant h)).differentiableAt.comp z
      differentiableAt_snd).differentiableWithinAt
  have hg : MapsTo Prod.fst boxB (J_anchor fig.H) := fun _ h => g_mem_anchor fig h
  have hrw := hr.mul (hv.comp hj hmap)
  exact ⟨(hz.comp differentiableOn_fst hg).add hrw,
    (hrq.neg.mul (hw.comp hj hmap)).sub (hrw.mul hjq)⟩

private theorem hasDerivWithinAt_angle_segment {f fg fq : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f boxB)
    (hg : ∀ z ∈ boxB, HasDerivWithinAt (fun a => f (a, z.2)) (fg z) gInterval z.1)
    (hq : ∀ z ∈ boxB, HasDerivAt (fun b => f (z.1, b)) (fq z) z.2)
    (hp : p ∈ boxB) (hy : y ∈ boxB) (ht : t ∈ Icc (0 : ℝ) 1) :
    let v := y - p
    let z := p + t • v
    HasDerivWithinAt (fun u : ℝ => f (p + u • v)) (fg z * v.1 + fq z * v.2) (Icc 0 1) t := by
  intro v z
  have hz : z ∈ boxB := convex_boxB.add_smul_sub_mem hp hy ht
  obtain ⟨hz₁, hz₂⟩ := mem_boxB_iff.mp hz
  have hd := (hf z hz).hasFDerivWithinAt
  let L := fderivWithin ℝ f boxB z
  have h₁ : L (1, 0) = fg z := (uniqueDiffOn_gInterval _ hz₁).eq_deriv _
    (hd.comp_hasDerivWithinAt_of_eq z.1
      ((hasDerivWithinAt_id _ _).prodMk (hasDerivWithinAt_const _ _ z.2))
      (fun _ ha => mem_boxB_iff.mpr ⟨ha, hz₂⟩) rfl) (hg z hz)
  have h₂ : L (0, 1) = fq z := (uniqueDiffOn_qInterval _ hz₂).eq_deriv _
    (hd.comp_hasDerivWithinAt_of_eq z.2
      ((hasDerivWithinAt_const _ _ z.1).prodMk (hasDerivWithinAt_id _ _))
      (fun _ hb => mem_boxB_iff.mpr ⟨hz₁, hb⟩) rfl) (hq z hz).hasDerivWithinAt
  have hpath := ((hasDerivWithinAt_id t (Icc 0 1)).smul_const v).const_add p
  rw [one_smul] at hpath
  refine (hd.comp_hasDerivWithinAt_of_eq t hpath
    (fun _ hu => convex_boxB.add_smul_sub_mem hp hy hu) rfl).congr_deriv ?_
  calc
    L v = L (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ)) := by
      congr 1
      ext <;> simp
    _ = _ := by
      rw [map_add, map_smul, map_smul, h₁, h₂, smul_eq_mul, smul_eq_mul,
        mul_comm (fg z), mul_comm (fq z)]

theorem hasDerivWithinAt_D_segment (hC : C ∈ boxI) (hp : p ∈ boxB) (hy : y ∈ boxB)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let v := y - p
    HasDerivWithinAt (fun u : ℝ => D fig C (p + u • v))
      (angularSlope fig C (p + t • v) v) (Icc 0 1) t :=
  hasDerivWithinAt_angle_segment (differentiableOn_D fig hC)
    (fun _ h => hasDerivWithinAt_D_g fig hC h) (fun _ h => hasDerivAt_D_q fig hC h) hp hy ht

theorem hasDerivWithinAt_angularSlope_segment (hC : C ∈ boxI) (hp : p ∈ boxB) (hy : y ∈ boxB)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let v := y - p
    let z := p + t • v
    HasDerivWithinAt (fun u : ℝ => angularSlope fig C (p + u • v) v)
      (D_gg fig C z * v.1 ^ 2 + 2 * D_gq fig C z * v.1 * v.2 + D_qq fig C z * v.2 ^ 2)
      (Icc 0 1) t := by
  intro v z
  obtain ⟨hg, hq⟩ := differentiableOn_D_partials fig hC
  have h₁ := hasDerivWithinAt_angle_segment hg (fun _ h => hasDerivWithinAt_D_gg fig hC h)
    (fun _ h => hasDerivAt_D_gq fig hC h) hp hy ht
  have h₂ := hasDerivWithinAt_angle_segment hq
    (fun _ h => (hasDerivAt_D_qg fig hC h).hasDerivWithinAt) (fun _ h => hasDerivAt_D_qq fig hC h)
    hp hy ht
  refine ((h₁.mul_const v.1).add (h₂.mul_const v.2)).congr_deriv ?_
  ring

def StationaryChecks (fig : LimitFigureBounds) : Prop :=
  StationaryCenterChecks (D fig c0_center centerAngles)
    (D_g fig c0_center centerAngles) (D_q fig c0_center centerAngles) ∧
  ∀ C ∈ boxI, ∀ y ∈ boxB,
    StationaryBoxChecks (D_gg fig C y) (D_gq fig C y) (D_qq fig C y)

namespace StationaryChecks

variable {fig : LimitFigureBounds} (B : StationaryChecks fig)
include B

theorem box_checks (hC : C ∈ boxI) (hy : y ∈ boxB) :
    StationaryBoxChecks (D_gg fig C y) (D_gq fig C y) (D_qq fig C y) :=
  B.2 C hC y hy

theorem angular_hessian_gt (hC : C ∈ boxI) (hy : y ∈ boxB) {v : ℝ × ℝ} (hv : v ≠ 0) :
    3 / 1000 * (v.1 ^ 2 + v.2 ^ 2) <
      D_gg fig C y * v.1 ^ 2 + 2 * D_gq fig C y * v.1 * v.2 + D_qq fig C y * v.2 ^ 2 :=
  (B.box_checks hC hy).quadratic_gt (first_minor_pos fig hC hy) hv

theorem angular_hessian_ge (hC : C ∈ boxI) (hy : y ∈ boxB) (v : ℝ × ℝ) :
    3 / 1000 * (v.1 ^ 2 + v.2 ^ 2) ≤
      D_gg fig C y * v.1 ^ 2 + 2 * D_gq fig C y * v.1 * v.2 + D_qq fig C y * v.2 ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  exact (B.angular_hessian_gt hC hy hv).le

theorem center_bounds :
    |D fig c0_center centerAngles| < 1 / 10 ^ 13 ∧
      ‖angularGradient fig c0_center centerAngles‖ < 1 / 10 ^ 12 := by
  refine ⟨B.1.residual, ?_⟩
  rw [norm_angularGradient, sqrt_lt' (by norm_num)]
  exact B.1.gradient_sq.trans_eq (by norm_num)

theorem norm_angularGradient_near (h : |C - c0_center| ≤ 1 / 10 ^ 13) :
    ‖angularGradient fig C centerAngles‖ < 2 / 10 ^ 12 :=
  norm_angularGradient_near_of_center fig B.center_bounds.2 h

theorem angularSlope_segment_ge (hC : C ∈ boxI) (hp : p ∈ boxB) (hy : y ∈ boxB)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let v := y - p
    angularSlope fig C p v + 3 / 1000 * angularLength v ^ 2 * t ≤
      angularSlope fig C (p + t • v) v := by
  intro v
  have hd := fun u hu => hasDerivWithinAt_angularSlope_segment fig hC hp hy (t := u) hu
  have ha (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :=
    B.angular_hessian_ge hC (convex_boxB.add_smul_sub_mem hp hy hu) v
  rw [angularLength_sq]
  simpa only [zero_smul, add_zero] using segment_growth hd ha ht

theorem angularSlope_sub_ge (hC : C ∈ boxI) (hp : p ∈ boxB) (hy : y ∈ boxB) :
    let v := y - p
    3 / 1000 * angularLength v ^ 2 ≤ angularSlope fig C y v - angularSlope fig C p v := by
  simpa only [one_smul, add_sub_cancel, mul_one, le_sub_iff_add_le'] using
    B.angularSlope_segment_ge hC hp hy (right_mem_Icc.mpr zero_le_one)

theorem D_quadratic_lower (hC : C ∈ boxI) (hp : p ∈ boxB) (hy : y ∈ boxB) :
    let v := y - p
    D fig C p + angularSlope fig C p v + 3 / 2000 * angularLength v ^ 2 ≤ D fig C y := by
  intro v
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun w : ℝ => D fig C (p + w • v) - 3 / 2000 * angularLength v ^ 2 * w ^ 2)
        (angularSlope fig C (p + u • v) v - 3 / 1000 * angularLength v ^ 2 * u) (Icc 0 1) u := by
    have hq := (hasDerivAt_pow 2 u).const_mul (3 / 2000 * angularLength v ^ 2)
    refine ((hasDerivWithinAt_D_segment fig hC hp hy hu).fun_sub hq.hasDerivWithinAt).congr_deriv ?_
    ring
  have ha (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :=
    le_sub_iff_add_le.mpr (B.angularSlope_segment_ge hC hp hy hu)
  have h := segment_growth hd ha (right_mem_Icc.mpr zero_le_one)
  simpa [v] using le_sub_iff_add_le.mp h

theorem D_quadratic_near (h : |C - c0_center| ≤ 1 / 10 ^ 13) (hy : y ∈ boxB) :
    let s := √((y.1 - g0_center) ^ 2 + (y.2 - q0_center) ^ 2)
    D fig C centerAngles - 2 / 10 ^ 12 * s + 3 / 2000 * s ^ 2 ≤ D fig C y := by
  let v := y - centerAngles
  have hs := (abs_angularSlope_le fig C centerAngles v).trans
    (mul_le_mul_of_nonneg_right (B.norm_angularGradient_near h).le (angularLength_nonneg v))
  dsimp only
  rw [sub_eq_add_neg (D fig C centerAngles)]
  exact (add_le_add (add_le_add le_rfl (neg_le_of_abs_le hs)) le_rfl).trans
    (B.D_quadratic_lower (mem_boxI_of_near h) centerAngles_mem_boxB hy)

end StationaryChecks

end

end DelaunayChains.LimitFigure
