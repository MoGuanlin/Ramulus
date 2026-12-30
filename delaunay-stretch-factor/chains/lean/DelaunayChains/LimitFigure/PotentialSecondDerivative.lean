import DelaunayChains.LimitFigure.PotentialSensitivity
import DelaunayChains.LimitFigure.RunBounds
import DelaunayChains.LimitFigure.RunRegularity

namespace DelaunayChains.LimitFigure

open ODEModel Set

noncomputable section

def B₀_ss (x s C : ℝ) : ℝ := -Q_poly C x s / (s * ell s ^ 5)

def B₀_sz (s : ℝ) : ℝ := -1 / s ^ 2

def B₀_sC (x s : ℝ) : ℝ := (k_C x s / s - (k_s x s 1 - k_s x s 0)) / s

theorem k_s_sub_level (x s c C : ℝ) :
    k_s x s c - k_s x s C = (c - C) * (k_s x s 1 - k_s x s 0) := by
  unfold k_s A_coef B_coef
  ring

theorem B₀_s_affine (x s z Z c C : ℝ) :
    B₀_s x s z c = B₀_s x s Z C + B₀_sz s * (z - Z) + B₀_sC x s * (c - C) := by
  unfold B₀_s B₀ B₀_sz B₀_sC
  rw [sub_eq_iff_eq_add.mp (k_sub_level x s c C), sub_eq_iff_eq_add.mp (k_s_sub_level x s c C)]
  ring

theorem B₀_s_partials (x s z C : ℝ) :
    HasDerivAt (fun u => B₀_s x s u C) (B₀_sz s) z ∧
    HasDerivAt (fun c => B₀_s x s z c) (B₀_sC x s) C := by
  constructor
  · have hd := (((hasDerivAt_id' z).sub_const z).const_mul (B₀_sz s)).const_add (B₀_s x s z C)
    rw [mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards with u
    simpa only [sub_self, mul_zero, add_zero] using B₀_s_affine x s u z C C
  · have hd := (((hasDerivAt_id' C).sub_const C).const_mul (B₀_sC x s)).const_add (B₀_s x s z C)
    rw [mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards with c
    simpa only [sub_self, mul_zero, add_zero] using B₀_s_affine x s z z c C

variable {x C : ℝ} {J : Set ℝ} {t : ℝ → ℝ}

theorem hasDerivWithinAt_B₀_s_level {Z : ℝ → ℝ} {dt dZ : ℝ} (x : ℝ)
    (ht : HasDerivWithinAt t dt J C) (hZ : HasDerivWithinAt Z dZ J C)
    (hs : t C ∈ Ioo (0 : ℝ) 1) (hz : Z C = k x (t C) C - t C * k_s x (t C) C) :
    HasDerivWithinAt (fun c => B₀_s x (t c) (Z c) c)
      (B₀_ss x (t C) C * dt + B₀_sz (t C) * dZ + B₀_sC x (t C)) J C := by
  have hb := (hasDerivAt_B₀_s_contact hs hz).comp_hasDerivWithinAt C ht
  have hsq := hasDerivAt_pow 2 (t C)
  have hn := pow_ne_zero 2 hs.1.ne'
  have hsz := (hasDerivAt_const (t C) (-1 : ℝ)).fun_div hsq hn
  have hk := (hasDerivAt_k_s hs x 1).fun_sub (hasDerivAt_k_s hs x 0)
  have hkc := (hasDerivAt_k_C hs x).fun_div (hasDerivAt_id' _) hs.1.ne'
  have hsc := (hkc.fun_sub hk).fun_div (hasDerivAt_id' _) hs.1.ne'
  have hdZ := (hsz.comp_hasDerivWithinAt C ht).mul (hZ.sub_const (Z C))
  have hdC := (hsc.comp_hasDerivWithinAt C ht).mul ((hasDerivAt_id' C).sub_const C).hasDerivWithinAt
  refine (((hb.add hdZ).add hdC).congr_deriv ?_).congr
    (fun c _ => B₀_s_affine x (t c) (Z c) (Z C) c C) (B₀_s_affine x (t C) (Z C) (Z C) C C)
  simp only [Function.comp_apply, sub_self, mul_zero, zero_add, mul_one, B₀_ss, B₀_sz, B₀_sC]

theorem hasDerivWithinAt_B₀_mixed {dZ : ℝ → ℝ} {dt ddZ : ℝ} (x : ℝ)
    (ht : HasDerivWithinAt t dt J C) (hdZ : HasDerivWithinAt dZ ddZ J C)
    (hs : t C ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun c => (dZ c - k_C x (t c)) / t c)
      (ddZ / t C + (B₀_sz (t C) * dZ C + B₀_sC x (t C)) * dt) J C := by
  have hk := (hasDerivAt_k_C hs x).comp_hasDerivWithinAt C ht
  refine ((hdZ.fun_sub hk).fun_div ht hs.1.ne').congr_deriv ?_
  simp only [Function.comp_apply, B₀_sz, B₀_sC]
  field_simp [hs.1.ne']
  ring

variable (fig : LimitFigureBounds)

theorem B₀_ss_pos (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    0 < B₀_ss x (fig.tFam C x) C :=
  (B₀_contact (fig.htFam_anchor C hC).1 hx).2.2.2

theorem B₀_mixed_contact (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    B₀_sz (fig.tFam C x) * dotZ fig C x + B₀_sC x (fig.tFam C x) =
      -B₀_ss x (fig.tFam C x) C * dotT fig C x := by
  have hd := hasDerivWithinAt_B₀_s_level x (hasDerivWithinAt_tFam_level fig hC hx)
    ((hasContinuousLevelDeriv_anchorZ fig).deriv C hC x hx)
    (matched_control fig hC hx).mem_Ioo (Z_contact (fig.htFam_anchor C hC).1 hx)
  have h₀ : HasDerivWithinAt (fun c => B₀_s x (fig.tFam c x) (anchorZ fig c x) c) 0 boxI C :=
    (hasDerivWithinAt_const C boxI 0).congr_of_mem (fun c hc =>
      B₀_s_eq_zero (matched_control fig hc hx).mem_Ioo (Z_contact (fig.htFam_anchor c hc).1 hx)) hC
  have he := (uniqueDiffOn_boxI C hC).eq_deriv _ hd h₀
  rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm, ← add_assoc]
  exact he

theorem hasContinuousLevelDeriv_dotZ :
    HasContinuousLevelDeriv (dotZ fig) (ddotZ fig) (J_anchor fig.H) :=
  (LevelRegular.succ_iff_levelDeriv.mp (levelRegular_dotZ fig 1)).1

theorem levelRegular_dotZVelocity (n : ℕ) :
    LevelRegular n (dotZVelocity fig) (J_anchor fig.H) := by
  have hr := (LevelRegular.succ_iff_levelDeriv.mp (levelRegular_anchorZVelocity fig (n + 1))).2
  exact hr.congr fun c hc _ hu =>
    ((hasDerivWithinAt_anchorZVelocity_level fig hc hu).derivWithin (uniqueDiffOn_boxI c hc)).symm

theorem hasDerivWithinAt_dotZVelocity_level (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (fun c => dotZVelocity fig c x)
      (ddotZ fig C x / fig.tFam C x - B₀_ss x (fig.tFam C x) C * dotT fig C x ^ 2) boxI C := by
  refine (hasDerivWithinAt_B₀_mixed x (hasDerivWithinAt_tFam_level fig hC hx)
    ((hasContinuousLevelDeriv_dotZ fig).deriv C hC x hx)
    (matched_control fig hC hx).mem_Ioo).congr_deriv ?_
  rw [B₀_mixed_contact fig hC hx]
  ring

theorem hasDerivWithinAt_ddotZ_time (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (ddotZ fig C)
      (ddotZ fig C x / fig.tFam C x - B₀_ss x (fig.tFam C x) C * dotT fig C x ^ 2)
      (J_anchor fig.H) x := by
  have hd := (levelRegular_dotZ fig 1).hasDerivWithinAt_iteratedDerivWithin_time
    (levelRegular_dotZVelocity fig 1) (fun _ hc _ hu => hasDerivWithinAt_dotZ_time fig hc hu)
    hC hx
  simp only [iteratedDerivWithin_one] at hd
  exact hd.congr_deriv
    ((hasDerivWithinAt_dotZVelocity_level fig hC hx).derivWithin (uniqueDiffOn_boxI C hC))

theorem hasDerivWithinAt_mul_ddotZ {h : ℝ → ℝ} (hC : C ∈ boxI)
    (hJ : J ⊆ J_anchor fig.H) (hx : x ∈ J)
    (hh : HasDerivWithinAt h (-(h x / fig.tFam C x)) J x) :
    HasDerivWithinAt (fun u => h u * ddotZ fig C u)
      (-(h x * B₀_ss x (fig.tFam C x) C * dotT fig C x ^ 2)) J x := by
  refine (hh.mul ((hasDerivWithinAt_ddotZ_time fig hC (hJ hx)).mono hJ)).congr_deriv ?_
  ring

def ddotZLoss (C x : ℝ) : ℝ :=
  (anchorRun fig C).h x * B₀_ss x (fig.tFam C x) C * dotT fig C x ^ 2

theorem continuousOn_ddotZLoss (hC : C ∈ boxI) :
    ContinuousOn (ddotZLoss fig C) (J_anchor fig.H) := by
  have ht : ContinuousOn (fig.tFam C) (J_anchor fig.H) :=
    (levelRegular_tFam fig 0).continuousOn.uncurry_left C hC
  have he : ContinuousOn (fun u => ell (fig.tFam C u)) (J_anchor fig.H) :=
    (continuousOn_const.sub (ht.pow 2)).sqrt
  have hQ : ContinuousOn (fun u => Q_poly C u (fig.tFam C u)) (J_anchor fig.H) := by
    unfold Q_poly A_coef B_coef
    fun_prop
  have hh := (levelRegular_anchorRun_h fig 0).continuousOn.uncurry_left C hC
  refine (hh.mul (hQ.neg.div (ht.mul (he.pow 5)) ?_)).mul ((continuousOn_dotT_time fig hC).pow 2)
  intro u hu
  have hs := (matched_control fig hC hu).mem_Ioo
  exact (mul_pos hs.1 (pow_pos (ell_pos hs) _)).ne'

theorem ddotZLoss_nonneg (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    0 ≤ ddotZLoss fig C x :=
  mul_nonneg (mul_pos ((isPlanarRun_anchorRun fig hC).positive x hx)
    (B₀_ss_pos fig hC hx)).le (sq_nonneg _)

theorem ddotZLoss_anchor_pos (hC : C ∈ boxI) : 0 < ddotZLoss fig C (-fig.H) := by
  have ha : -fig.H ∈ J_anchor fig.H := left_mem_Icc.mpr (anchor_time_lt fig).le
  exact mul_pos (mul_pos ((isPlanarRun_anchorRun fig hC).positive _ ha)
    (B₀_ss_pos fig hC ha)) (sq_pos_of_ne_zero (dotT_anchor_neg fig hC).ne)

theorem integral_ddotZLoss {y : ℝ} (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H)
    (hy : y ∈ J_anchor fig.H) (hxy : x ≤ y) :
    (∫ u in x..y, ddotZLoss fig C u) =
      (anchorRun fig C).h x * ddotZ fig C x - (anchorRun fig C).h y * ddotZ fig C y := by
  have hI : Icc x y ⊆ J_anchor fig.H := Icc_subset_Icc hx.1 hy.2
  have hd (u) (hu : u ∈ Icc x y) :
      HasDerivWithinAt (fun v => (anchorRun fig C).h v * ddotZ fig C v)
        (-ddotZLoss fig C u) (Icc x y) u :=
    hasDerivWithinAt_mul_ddotZ fig hC hI hu
      (((isPlanarRun_anchorRun fig hC).height (hI hu)).mono hI)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun u => -ddotZLoss fig C u) hxy (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (mem_Icc_of_Ioo hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    (((continuousOn_ddotZLoss fig hC).mono hI).neg.intervalIntegrable_of_Icc hxy)
  rwa [intervalIntegral.integral_neg, neg_eq_iff_eq_neg, neg_sub] at he

theorem antitoneOn_anchorRun_mul_ddotZ (hC : C ∈ boxI) :
    AntitoneOn (fun u => (anchorRun fig C).h u * ddotZ fig C u) (J_anchor fig.H) := by
  intro x hx y hy hxy
  have hI : Icc x y ⊆ J_anchor fig.H := Icc_subset_Icc hx.1 hy.2
  rw [← sub_nonneg, ← integral_ddotZLoss fig hC hx hy hxy]
  exact intervalIntegral.integral_nonneg hxy fun _ hu => ddotZLoss_nonneg fig hC (hI hu)

theorem ddotZ_neg (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) (hlt : -fig.H < x) :
    ddotZ fig C x < 0 := by
  have hI : Icc (-fig.H) x ⊆ J_anchor fig.H := Icc_subset_Icc le_rfl hx.2
  have ha := left_mem_Icc.mpr hlt.le
  have hp := intervalIntegral.integral_pos hlt ((continuousOn_ddotZLoss fig hC).mono hI)
    (fun _ hu => ddotZLoss_nonneg fig hC (hI (Ioc_subset_Icc_self hu)))
    ⟨_, ha, ddotZLoss_anchor_pos fig hC⟩
  rw [integral_ddotZLoss fig hC (hI ha) hx hlt.le, ddotZ_anchor fig hC, mul_zero,
    zero_sub, neg_pos] at hp
  exact neg_of_mul_neg_right hp ((isPlanarRun_anchorRun fig hC).positive x hx).le

theorem ddotZ_compare {y : ℝ} (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H)
    (hy : y ∈ J_anchor fig.H) (hlt : -fig.H < x) (hxy : x < y) :
    let h := (anchorRun fig C).h
    ddotZ fig C y ≤ h x / h y * ddotZ fig C x ∧
      h x / h y * ddotZ fig C x < ddotZ fig C x := by
  have S := isPlanarRun_anchorRun fig hC
  have hp := S.positive y hy
  have ha := S.positive _ (left_mem_Icc.mpr (anchor_time_lt fig).le)
  have hh := S.scalar.height_strictAntiOn ha hx hy hxy
  refine ⟨?_, mul_lt_of_one_lt_left (ddotZ_neg fig hC hx hlt) ((one_lt_div hp).mpr hh)⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm (ddotZ fig C y)]
  exact antitoneOn_anchorRun_mul_ddotZ fig hC hx hy hxy.le

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem ddotZ_j_neg : ddotZ fig p.C p.j < 0 :=
  ddotZ_neg fig p.hC (j_mem_anchor fig p.hB) p.order.1

theorem ddotZ_g_bounds :
    ddotZ fig p.C p.g ≤ p.M.h p.j / p.M.h p.g * ddotZ fig p.C p.j ∧
      p.M.h p.j / p.M.h p.g * ddotZ fig p.C p.j < ddotZ fig p.C p.j :=
  ddotZ_compare fig p.hC (j_mem_anchor fig p.hB) (g_mem_anchor fig p.hB) p.order.1 p.order.2

end RunTemplates

end

end DelaunayChains.LimitFigure
