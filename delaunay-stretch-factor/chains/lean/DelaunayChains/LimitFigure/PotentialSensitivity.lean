import DelaunayChains.LimitFigure.AnchoredOpt
import DelaunayChains.LimitFigure.AnchorRun
import DelaunayChains.LimitFigure.MatchedProfile
import DelaunayChains.LimitFigure.ProfileRegularity

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open scoped ContDiff Topology

noncomputable section

def k_C (x s : ℝ) : ℝ := -(1 / ell s - 1) * sin (x + arcsin s)

theorem k_sub_level (x s c C : ℝ) : k x s c - k x s C = (c - C) * k_C x s := by
  unfold k k_C
  ring

theorem hasDerivAt_k_level (x s C : ℝ) :
    HasDerivAt (fun c => k x s c) (k_C x s) C := by
  have hd := (((hasDerivAt_id' C).sub_const C).mul_const (k_C x s)).add_const (k x s C)
  rw [one_mul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with c using sub_eq_iff_eq_add.mp (k_sub_level x s c C)

def B₀ (x s z C : ℝ) : ℝ := (z - k x s C) / s

def B₀_s (x s z C : ℝ) : ℝ := (-k_s x s C - B₀ x s z C) / s

variable {x s z C : ℝ}

theorem hasDerivAt_k_C (hs : s ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    HasDerivAt (k_C x) (k_s x s 1 - k_s x s 0) s := by
  apply ((hasDerivAt_k hs x 1).sub (hasDerivAt_k hs x 0)).congr_of_eventuallyEq
  filter_upwards with u
  simp only [Pi.sub_apply, k_sub_level, sub_zero, one_mul]

theorem hasDerivAt_B₀_control (hs : s ∈ Ioo (0 : ℝ) 1) (x z C : ℝ) :
    HasDerivAt (fun u => B₀ x u z C) (B₀_s x s z C) s := by
  refine (((hasDerivAt_k hs x C).const_sub z).fun_div (hasDerivAt_id' s) hs.1.ne').congr_deriv ?_
  unfold B₀_s B₀
  field_simp [hs.1.ne']

theorem B₀_eq_neg_k_s (hs : s ∈ Ioo (0 : ℝ) 1) (hz : z = k x s C - s * k_s x s C) :
    B₀ x s z C = -k_s x s C := by
  rw [B₀, div_eq_iff hs.1.ne', hz]
  ring

theorem B₀_s_eq_zero (hs : s ∈ Ioo (0 : ℝ) 1) (hz : z = k x s C - s * k_s x s C) :
    B₀_s x s z C = 0 := by
  rw [B₀_s, B₀_eq_neg_k_s hs hz, sub_self, zero_div]

theorem hasDerivAt_B₀_s_contact (hs : s ∈ Ioo (0 : ℝ) 1) (hz : z = k x s C - s * k_s x s C) :
    HasDerivAt (fun u => B₀_s x u z C) (-Q_poly C x s / (s * ell s ^ 5)) s := by
  have hd := (hasDerivAt_k_s hs x C).neg.sub (hasDerivAt_B₀_control hs x z C)
  refine (hd.fun_div (hasDerivAt_id' s) hs.1.ne').congr_deriv ?_
  simp only [Pi.sub_apply, Pi.neg_apply, B₀_s_eq_zero hs hz, B₀_eq_neg_k_s hs hz,
    sub_self, zero_mul, sub_zero, k_ss]
  field_simp [hs.1.ne', (ell_pos hs).ne']

variable {J : Set ℝ} {t : ℝ → ℝ}

theorem Z_contact (ht : IsRegularProfile C J t) (hx : x ∈ J) :
    Z_of C t (fun _ => 0) x = k x (t x) C - t x * k_s x (t x) C := by
  obtain ⟨hl, hr, _⟩ := ht x hx
  rw [Z_of, V_of, add_zero, Z_eq_k_sub ⟨hl, hr⟩]

theorem B₀_contact (ht : IsRegularProfile C J t) (hx : x ∈ J) :
    let Z := Z_of C t (fun _ => 0)
    let f := fun u => B₀ x u (Z x) C
    let b := -Q_poly C x (t x) / (t x * ell (t x) ^ 5)
    HasDerivWithinAt Z (f (t x)) J x ∧ HasDerivAt f 0 (t x) ∧
      HasDerivAt (deriv f) b (t x) ∧ 0 < b := by
  obtain ⟨hl, hr, hQ, _⟩ := ht x hx
  have hs : t x ∈ Ioo (0 : ℝ) 1 := ⟨hl, hr⟩
  have hz := Z_contact ht hx
  refine ⟨(hasDerivWithinAt_Z ht hx).congr_deriv (B₀_eq_neg_k_s hs hz).symm,
    (hasDerivAt_B₀_control hs x _ C).congr_deriv (B₀_s_eq_zero hs hz),
    (hasDerivAt_B₀_s_contact hs hz).congr_of_eventuallyEq ?_,
    div_pos (neg_pos.mpr hQ) (mul_pos hl (pow_pos (ell_pos hs) _))⟩
  filter_upwards [Ioo_mem_nhds hl hr] with u hu using (hasDerivAt_B₀_control hu x _ C).deriv

theorem hasDerivWithinAt_B₀_level {Z : ℝ → ℝ} {dt dZ : ℝ} (x : ℝ)
    (ht : HasDerivWithinAt t dt J C) (hZ : HasDerivWithinAt Z dZ J C)
    (hs : t C ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun c => B₀ x (t c) (Z c) c)
      (B₀_s x (t C) (Z C) C * dt + (dZ - k_C x (t C)) / t C) J C := by
  have hb := (hasDerivAt_B₀_control hs x (Z C) C).comp_hasDerivWithinAt C ht
  have hk := ((hasDerivAt_id' C).sub_const C).hasDerivWithinAt.mul
    ((hasDerivAt_k_C hs x).comp_hasDerivWithinAt C ht)
  have hd := ((hZ.sub_const (Z C)).sub hk).fun_div ht hs.1.ne'
  have he (c : ℝ) : B₀ x (t c) (Z c) c =
      B₀ x (t c) (Z C) C + (Z c - Z C - (c - C) * k_C x (t c)) / t c := by
    rw [← k_sub_level, B₀, B₀, ← add_div]
    ring
  refine ((hb.add hd).congr_deriv ?_).congr (fun c _ => he c) (he C)
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, sub_self, one_mul, zero_mul,
    add_zero, sub_zero]
  congr 1
  field_simp [hs.1.ne']

variable (fig : LimitFigureBounds)

abbrev anchorZ (C : ℝ) : ℝ → ℝ := Z_of C (fig.tFam C) (fun _ => 0)

def anchorZVelocity (C x : ℝ) : ℝ := B₀ x (fig.tFam C x) (anchorZ fig C x) C

theorem hasDerivWithinAt_anchorZ_time (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (anchorZ fig C) (anchorZVelocity fig C x) (J_anchor fig.H) x :=
  (B₀_contact (fig.htFam_anchor C hC).1 hx).1

private theorem contDiffAt_profileEll {H : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ profileStrip H) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => ell y.2.2) p :=
  (contDiffAt_const.sub (contDiffAt_snd.snd.pow 2)).sqrt
    (one_sub_sq_pos (profileStrip_control hp)).ne'

theorem levelRegular_anchorZ (n : ℕ) : LevelRegular n (anchorZ fig) (J_anchor fig.H) := by
  apply levelRegular_profileEval fig n
    (f := fun p => Z_of p.1 (fun _ => p.2.2) (fun _ => 0) p.2.1)
  intro p hp
  have he := contDiffAt_profileEll hp
  have hn := (ell_pos (profileStrip_control hp)).ne'
  have hn₃ := pow_ne_zero 3 hn
  unfold Z_of V_of V0_fun A_coef B_coef
  fun_prop (disch := assumption)

theorem levelRegular_anchorZVelocity (n : ℕ) :
    LevelRegular n (anchorZVelocity fig) (J_anchor fig.H) := by
  refine (levelRegular_profileEval fig n (f := fun p => -k_s p.2.1 p.2.2 p.1) ?_).congr ?_
  · intro p hp
    have he := contDiffAt_profileEll hp
    have hn := (ell_pos (profileStrip_control hp)).ne'
    have hn₃ := pow_ne_zero 3 hn
    unfold k_s A_coef B_coef
    fun_prop (disch := assumption)
  · intro c hc u hu
    exact B₀_eq_neg_k_s (matched_control fig hc hu).mem_Ioo
      (Z_contact (fig.htFam_anchor c hc).1 hu)

theorem hasContinuousLevelDeriv_anchorZ :
    HasContinuousLevelDeriv (anchorZ fig) (dotZ fig) (J_anchor fig.H) :=
  (LevelRegular.succ_iff_levelDeriv.mp (levelRegular_anchorZ fig 1)).1

theorem levelRegular_dotZ (n : ℕ) : LevelRegular n (dotZ fig) (J_anchor fig.H) :=
  (LevelRegular.succ_iff_levelDeriv.mp (levelRegular_anchorZ fig (n + 1))).2

theorem hasDerivWithinAt_anchorZVelocity_level (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (fun c => anchorZVelocity fig c x)
      ((dotZ fig C x - k_C x (fig.tFam C x)) / fig.tFam C x) boxI C := by
  have hs := (matched_control fig hC hx).mem_Ioo
  refine (hasDerivWithinAt_B₀_level x (hasDerivWithinAt_tFam_level fig hC hx)
    ((hasContinuousLevelDeriv_anchorZ fig).deriv C hC x hx) hs).congr_deriv ?_
  rw [B₀_s_eq_zero hs (Z_contact (fig.htFam_anchor C hC).1 hx), zero_mul, zero_add]

theorem hasDerivWithinAt_dotZ_time (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (dotZ fig C)
      ((dotZ fig C x - k_C x (fig.tFam C x)) / fig.tFam C x) (J_anchor fig.H) x := by
  have hd := (levelRegular_anchorZ fig 1).hasDerivWithinAt_iteratedDerivWithin_time
    (levelRegular_anchorZVelocity fig 1) (fun _ hc _ hu => hasDerivWithinAt_anchorZ_time fig hc hu)
    hC hx
  simp only [iteratedDerivWithin_one] at hd
  exact hd.congr_deriv
    ((hasDerivWithinAt_anchorZVelocity_level fig hC hx).derivWithin (uniqueDiffOn_boxI C hC))

theorem hasDerivWithinAt_mul_dotZ {h : ℝ → ℝ} (hC : C ∈ boxI)
    (hJ : J ⊆ J_anchor fig.H) (hx : x ∈ J)
    (hh : HasDerivWithinAt h (-(h x / fig.tFam C x)) J x) :
    HasDerivWithinAt (fun u => h u * dotZ fig C u)
      (runSpeed (h x) (fig.tFam C x) * sin (x + arcsin (fig.tFam C x))) J x := by
  refine (hh.mul ((hasDerivWithinAt_dotZ_time fig hC (hJ hx)).mono hJ)).congr_deriv ?_
  unfold k_C runSpeed
  ring

theorem IsRun.matched_dotZ {a g : ℝ} {h X F : ℝ → ℝ} (S : IsRun C a g t h X F)
    (hC : C ∈ boxI) (hJ : Icc a g ⊆ J_anchor fig.H) (ht : EqOn t (fig.tFam C) (Icc a g))
    (hx : x ∈ Icc a g) :
    h x * dotZ fig C x - X x = h a * dotZ fig C a - X a := by
  have hd (u) (hu : u ∈ Icc a g) :
      HasDerivWithinAt (fun y => h y * dotZ fig C y - X y) 0 (Icc a g) u := by
    have hr := S.flow u hu
    rw [ht hu] at hr
    exact ((hasDerivWithinAt_mul_dotZ fig hC hJ hu hr.height).sub hr.horizontal).congr_deriv
      (sub_self _)
  exact constant_of_has_deriv_right_zero (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (mem_Icc_of_Ico hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu)) x hx

theorem anchorRun_mul_dotZ (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    (anchorRun fig C).h x * dotZ fig C x = ((anchorRun fig C).A x).re := by
  have hd := (isPlanarRun_anchorRun fig hC).scalar.matched_dotZ fig hC Subset.rfl
    (fun _ _ => rfl) hx
  obtain ⟨hh, hA, _⟩ := anchorRun_initial fig C
  rw [hh, hA, dotZ_anchor fig hC, P_re] at hd
  linarith only [hd]

theorem dotZ_eq_anchorRun_re_div (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    dotZ fig C x = ((anchorRun fig C).A x).re / (anchorRun fig C).h x := by
  rw [eq_div_iff ((isPlanarRun_anchorRun fig hC).positive x hx).ne', mul_comm]
  exact anchorRun_mul_dotZ fig hC hx

theorem RunTemplates.M_mul_dotZ {fig : LimitFigureBounds} (p : RunTemplates fig)
    (hx : x ∈ Icc (-fig.H) p.g) :
    p.M.h x * dotZ fig p.C x = (p.M.A x).re := by
  rw [p.M_eq_anchorRun]
  exact anchorRun_mul_dotZ fig p.hC (p.M_subset_anchor hx)

end

noncomputable section

variable (fig : LimitFigureBounds) {C x : ℝ}

def dotZVelocity (C x : ℝ) : ℝ :=
  (dotZ fig C x - k_C x (fig.tFam C x)) / fig.tFam C x

abbrev anchorW (C : ℝ) : ℝ → ℝ := W_of C (fig.tFam C) (fun _ => 0)

def dotW := levelDeriv (anchorW fig)

theorem anchorW_eq (C x : ℝ) :
    anchorW fig C x = anchorZ fig C x + 2 + 2 * C * sin x := by
  unfold anchorW anchorZ W_of Z_of B_coef
  ring

theorem levelRegular_anchorW (n : ℕ) :
    LevelRegular n (anchorW fig) (J_anchor fig.H) := by
  have hr := levelRegular_profileEval fig n
    (f := fun p => 2 + 2 * p.1 * sin p.2.1) (by intros; fun_prop)
  refine ((levelRegular_anchorZ fig n).add hr).congr ?_
  intro c _ u _
  rw [anchorW_eq, add_assoc]

theorem hasContinuousLevelDeriv_anchorW :
    HasContinuousLevelDeriv (anchorW fig) (dotW fig) (J_anchor fig.H) :=
  (LevelRegular.succ_iff_levelDeriv.mp (levelRegular_anchorW fig 1)).1

theorem hasDerivWithinAt_anchorW_level (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (fun c => anchorW fig c x) (dotZ fig C x + 2 * sin x) boxI C := by
  have hz := (hasContinuousLevelDeriv_anchorZ fig).deriv C hC x hx
  have hb := ((hasDerivWithinAt_id C boxI).const_mul 2).mul_const (sin x)
  rw [mul_one] at hb
  exact ((hz.add_const 2).add hb).congr_of_mem (fun c _ => anchorW_eq fig c x) hC

theorem dotW_eq (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    dotW fig C x = dotZ fig C x + 2 * sin x :=
  (hasDerivWithinAt_anchorW_level fig hC hx).derivWithin (uniqueDiffOn_boxI C hC)

theorem hasDerivWithinAt_anchorW_time (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (anchorW fig C) (anchorZVelocity fig C x + 2 * C * cos x)
      (J_anchor fig.H) x := by
  have hz := hasDerivWithinAt_anchorZ_time fig hC hx
  exact ((hz.add_const 2).add ((hasDerivAt_sin x).const_mul (2 * C)).hasDerivWithinAt).congr_of_mem
    (fun u _ => anchorW_eq fig C u) hx

theorem hasDerivWithinAt_dotW_time (hC : C ∈ boxI) (hx : x ∈ J_anchor fig.H) :
    HasDerivWithinAt (dotW fig C) (dotZVelocity fig C x + 2 * cos x)
      (J_anchor fig.H) x := by
  have hz := hasDerivWithinAt_dotZ_time fig hC hx
  exact (hz.add ((hasDerivAt_sin x).const_mul 2).hasDerivWithinAt).congr_of_mem
    (fun _ hu => dotW_eq fig hC hu) hx

variable {y : ℝ × ℝ}

theorem hasDerivWithinAt_D_level (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivWithinAt (fun c => D fig c y)
      (dotZ fig C y.1 - rho_ratio fig.wfun y.2 * dotW fig C (j_arg fig.wfun y.1 y.2))
      boxI C :=
  ((hasContinuousLevelDeriv_anchorZ fig).deriv C hC _ (g_mem_anchor fig hy)).sub
    (((hasContinuousLevelDeriv_anchorW fig).deriv C hC _ (j_mem_anchor fig hy)).const_mul _)

theorem derivWithin_D_eq_D_C (hC : C ∈ boxI) (hy : y ∈ boxB) :
    derivWithin (fun c => D fig c y) boxI C = D_C fig C y :=
  (differentiableAt_D_level fig hC hy).derivWithin (uniqueDiffOn_boxI C hC)

theorem D_C_eq (hC : C ∈ boxI) (hy : y ∈ boxB) :
    D_C fig C y =
      dotZ fig C y.1 - rho_ratio fig.wfun y.2 * dotW fig C (j_arg fig.wfun y.1 y.2) := by
  rw [← derivWithin_D_eq_D_C fig hC hy]
  exact (hasDerivWithinAt_D_level fig hC hy).derivWithin (uniqueDiffOn_boxI C hC)

theorem hasDerivAt_D_level (hC : C ∈ boxI) (hy : y ∈ boxB) :
    HasDerivAt (fun c => D fig c y)
      (dotZ fig C y.1 - rho_ratio fig.wfun y.2 * dotW fig C (j_arg fig.wfun y.1 y.2)) C :=
  (differentiableAt_D_level fig hC hy).hasDerivAt.congr_deriv (D_C_eq fig hC hy)

theorem D_C_eq_anchorRun (hC : C ∈ boxI) (hy : y ∈ boxB) :
    let M := anchorRun fig C
    let j := j_arg fig.wfun y.1 y.2
    D_C fig C y = (M.A y.1).re / M.h y.1 -
      rho_ratio fig.wfun y.2 * ((M.A j).re / M.h j + 2 * sin j) := by
  rw [D_C_eq fig hC hy, dotW_eq fig hC (j_mem_anchor fig hy),
    dotZ_eq_anchorRun_re_div fig hC (g_mem_anchor fig hy),
    dotZ_eq_anchorRun_re_div fig hC (j_mem_anchor fig hy)]

end

end DelaunayChains.LimitFigure
