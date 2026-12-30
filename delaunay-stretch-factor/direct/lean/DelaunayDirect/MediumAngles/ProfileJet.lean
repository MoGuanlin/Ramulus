import DelaunayDirect.MediumAngles.ProfileDerivative
import DelaunayDirect.MediumAngles.ProfileOptimizer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

def profileCurvature (A B p f : ℝ) : ℝ :=
  (1 + p ^ 2) / (2 * p) * f + B * p / 2 + (A - 1) * p ^ 2 / (1 - p ^ 2)

def profileFpR (A B p f : ℝ) : ℝ :=
  -B / 2 - 2 * (A - 1) * p / (1 - p ^ 2) ^ 2 + (1 - p ^ 2) * f / (2 * p ^ 2)

def profileBetaSlope (A B w p f : ℝ) : ℝ :=
  2 * profileFpR A B p f / (profileNp B w p * (1 + p ^ 2))

section Path

variable {A B w p : ℝ → ℝ} {r f p' : ℝ}

private theorem change_mul_hasDerivAt {g k : ℝ → ℝ} {g' k' : ℝ}
    (hg : HasDerivAt g g' r) (hk : HasDerivAt k k' r) :
    HasDerivAt (fun y => (g y - g r) * k y) (g' * k r) r := by
  simpa only [sub_self, zero_mul, add_zero] using (hg.sub_const (g r)).fun_mul hk

theorem IsProfileRoot.value_hasDerivAt (h : IsProfileRoot (A r) (B r) (w r) (p r))
    (hA : HasDerivAt A (-(B r)) r) (hB : HasDerivAt B (A r - 1) r)
    (hw : HasDerivAt w f r) (hp : HasDerivAt p p' r) :
    HasDerivAt (fun y => -profileF (A y) (B y) (w y) (p y))
      (profileCurvature (A r) (B r) (p r) f) r := by
  have hF := ((profileF_hasDerivAt (A r) (B r) (w r) h.mem).comp r hp).fun_neg
  rw [h.zero, zero_mul, neg_zero] at hF
  have hs := hp.fun_pow 2
  have hv := (hs.const_add 1).fun_div (hp.const_mul 2) (mul_pos two_pos h.mem.1).ne'
  have hz := hs.fun_div (hs.const_sub 1) (profileZ_pos h.mem).ne'
  have hd := ((hF.fun_sub (change_mul_hasDerivAt hA (hp.div_const 2))).fun_add
    (change_mul_hasDerivAt hB hz)).fun_add (change_mul_hasDerivAt hw hv)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold profileCurvature
    ring
  · filter_upwards with y
    simp only [Function.comp_apply, profileF]
    ring

theorem profileFp_path_hasDerivAt (hm : p r ∈ Ioo (0 : ℝ) 1)
    (hA : HasDerivAt A (-(B r)) r) (hB : HasDerivAt B (A r - 1) r)
    (hw : HasDerivAt w f r) (hp : HasDerivAt p p' r) :
    HasDerivAt (fun y => profileFp (A y) (B y) (w y) (p y))
      (profileFpR (A r) (B r) (p r) f - profileNp (B r) (w r) (p r) * p') r := by
  have hF := (profileFp_hasDerivAt (A r) (B r) (w r) hm).comp r hp
  have hs := hp.fun_pow 2
  have hz := hs.const_sub 1
  have hb := (hp.const_mul 2).fun_div (hz.fun_pow 2) (pow_ne_zero 2 (profileZ_pos hm).ne')
  have hv := hz.fun_div (hs.const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm.1.ne'))
  have hd := ((hF.fun_add ((hA.sub_const (A r)).div_const 2)).fun_sub
    (change_mul_hasDerivAt hB hb)).fun_add (change_mul_hasDerivAt hw hv)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold profileFpR
    ring
  · filter_upwards with y
    simp only [Function.comp_apply, profileFp]
    ring

theorem profileRoot_hasDerivAt (h : ∀ᶠ y in 𝓝 r, IsProfileRoot (A y) (B y) (w y) (p y))
    (hA : HasDerivAt A (-(B r)) r) (hB : HasDerivAt B (A r - 1) r)
    (hw : HasDerivAt w f r) (hp : DifferentiableAt ℝ p r) :
    HasDerivAt p (profileFpR (A r) (B r) (p r) f / profileNp (B r) (w r) (p r)) r := by
  have hr := h.self_of_nhds
  have hn := profileNp_pos hr.one_lt hr.pos hr.mem
  have hd := profileFp_path_hasDerivAt hr.mem hA hB hw hp.hasDerivAt
  have hz : HasDerivAt (fun y => profileFp (A y) (B y) (w y) (p y)) 0 r :=
    (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (h.mono fun _ hy => hy.zero)
  refine hp.hasDerivAt.congr_deriv ((eq_div_iff hn.ne').mpr ?_)
  rw [mul_comm]
  exact (sub_eq_zero.mp (hd.unique hz)).symm

end Path

variable (M : MatchingRootBounds) {r : ℝ}

def profileHalfTan (r : ℝ) : ℝ := tan (beta M r / 2)

theorem Q₁_hasDerivAt (r : ℝ) : HasDerivAt (Q₁ M) (-(M.C_circ * sin r)) r :=
  (((hasDerivAt_cos r).const_mul M.C_circ).const_add 1).congr_deriv (mul_neg _ _)

theorem profileSine_hasDerivAt (r : ℝ) :
    HasDerivAt (fun y => M.C_circ * sin y) (Q₁ M r - 1) r := by
  simpa only [Q₁, add_sub_cancel_left] using (hasDerivAt_sin r).const_mul M.C_circ

private theorem beta_half_mem (hr : r ∈ domR) : beta M r / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
  have hj : beta M r ∈ Ioo 0 P_pi2 := M.hbeta_mem _ M.hmatch.1.1 r hr
  exact ⟨(neg_lt_zero.mpr pi_div_two_pos).trans (half_pos hj.1), (half_lt_self hj.1).trans hj.2⟩

theorem profileHalfTan_differentiable (hr : r ∈ domR) :
    DifferentiableAt ℝ (profileHalfTan M) r :=
  (differentiableAt_tan_of_mem_Ioo (beta_half_mem M hr)).comp r
    ((beta_differentiable M hr).div_const 2)

theorem beta_eq_two_arctan (hr : r ∈ domR) : beta M r = 2 * arctan (profileHalfTan M r) := by
  have h := beta_half_mem M hr
  rw [profileHalfTan, arctan_tan h.1 h.2, mul_div_cancel₀ _ two_ne_zero]

theorem V_fam_hasDerivAt (hr : r ∈ interior domR) :
    HasDerivAt (M.V_fam M.C_circ) (odeObj M.C_circ r (M.V_fam M.C_circ r) (beta M r)) r := by
  have hm := interior_subset hr
  have hd := ((M.hV_reg _ M.hmatch.1.1).2 r hm).2.hasDerivAt (mem_interior_iff_mem_nhds.mp hr)
  exact hd.congr_deriv (odeRHS_eq_of_min (M.hbeta_mem _ M.hmatch.1.1 r hm)
    (M.hbeta_min _ M.hmatch.1.1 r hm))

theorem V_fam_deriv_eq_neg_profileF (hr : r ∈ interior domR) :
    deriv (M.V_fam M.C_circ) r =
      -profileF (Q₁ M r) (M.C_circ * sin r) (M.V_fam M.C_circ r) (profileHalfTan M r) :=
  (V_fam_hasDerivAt M hr).deriv.trans
    (odeObj_eq_neg_profileF _ _ _ (M.hbeta_mem _ M.hmatch.1.1 r (interior_subset hr)))

theorem V_fam_deriv_hasDerivAt (hr : r ∈ interior domR) :
    HasDerivAt (deriv (M.V_fam M.C_circ))
      (profileCurvature (Q₁ M r) (M.C_circ * sin r) (profileHalfTan M r)
        (deriv (M.V_fam M.C_circ) r)) r := by
  have hm := interior_subset hr
  have hd := (beta_isProfileRoot M hm).value_hasDerivAt (Q₁_hasDerivAt M r)
    (profileSine_hasDerivAt M r) (V_fam_hasDerivAt M hr).differentiableAt.hasDerivAt
    (profileHalfTan_differentiable M hm).hasDerivAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds hr] with y hy
  exact V_fam_deriv_eq_neg_profileF M hy

theorem profileHalfTan_hasDerivAt (hr : r ∈ interior domR) :
    HasDerivAt (profileHalfTan M)
      (profileFpR (Q₁ M r) (M.C_circ * sin r) (profileHalfTan M r) (deriv (M.V_fam M.C_circ) r) /
        profileNp (M.C_circ * sin r) (M.V_fam M.C_circ r) (profileHalfTan M r)) r := by
  refine profileRoot_hasDerivAt (A := Q₁ M) (B := fun y => M.C_circ * sin y)
    (w := M.V_fam M.C_circ) (p := profileHalfTan M) ?_
    (Q₁_hasDerivAt M r) (profileSine_hasDerivAt M r)
    (V_fam_hasDerivAt M hr).differentiableAt.hasDerivAt
    (profileHalfTan_differentiable M (interior_subset hr))
  filter_upwards [mem_interior_iff_mem_nhds.mp hr] with y hy
  exact beta_isProfileRoot M hy

theorem beta_hasDerivAt (hr : r ∈ interior domR) :
    HasDerivAt (beta M)
      (profileBetaSlope (Q₁ M r) (M.C_circ * sin r) (M.V_fam M.C_circ r)
        (profileHalfTan M r) (deriv (M.V_fam M.C_circ) r)) r := by
  have hd := (profileHalfTan_hasDerivAt M hr).arctan.const_mul 2
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [profileBetaSlope, div_mul_eq_div_div]
    ring
  · filter_upwards [mem_interior_iff_mem_nhds.mp hr] with y hy
    exact beta_eq_two_arctan M hy

theorem initialProfile_mem_interior : Icc (T M) 1.05 ⊆ interior domR := by
  rw [domR, interior_Icc]
  exact Icc_subset_Ioo (by linarith [(T_bounds M).1]) (by norm_num)

theorem initialProfile_jet (hr : r ∈ Icc (T M) 1.05) :
    let A := Q₁ M r
    let B := M.C_circ * sin r
    let w := M.V_fam M.C_circ r
    let p := profileHalfTan M r
    let f := -profileF A B w p
    IsProfileRoot A B w p ∧ HasDerivAt (M.V_fam M.C_circ) f r ∧
      HasDerivAt (deriv (M.V_fam M.C_circ)) (profileCurvature A B p f) r ∧
      HasDerivAt (beta M) (profileBetaSlope A B w p f) r := by
  have hi := initialProfile_mem_interior M hr
  dsimp only
  rw [← V_fam_deriv_eq_neg_profileF M hi]
  exact ⟨beta_isProfileRoot M (interior_subset hi),
    (V_fam_hasDerivAt M hi).differentiableAt.hasDerivAt, V_fam_deriv_hasDerivAt M hi,
    beta_hasDerivAt M hi⟩

variable {M} (P : ProfileBounds M)

theorem initialProfile_ext_agree (hr : r ∈ Icc (T M) 1.05) :
    P.V_ext =ᶠ[𝓝 r] M.V_fam M.C_circ := by
  filter_upwards [mem_interior_iff_mem_nhds.mp (initialProfile_mem_interior M hr)] with y hy
  exact P.hV_ext_agree y hy

include P in
theorem initialProfile_deriv_bound (hr : r ∈ Icc (T M) 1.05) :
    |deriv (M.V_fam M.C_circ) r| < 22 / 100 := by
  rw [← (initialProfile_ext_agree P hr).deriv_eq]
  exact P.hV_ext_deriv_bound r ⟨hr.1, hr.2.trans (by norm_num)⟩

theorem initialProfile_ext_jet (hr : r ∈ Icc (T M) 1.05) :
    let A := Q₁ M r
    let B := M.C_circ * sin r
    let w := P.V_ext r
    let p := tan (P.beta_ext r / 2)
    let f := -profileF A B w p
    HasDerivAt P.V_ext f r ∧ HasDerivAt (deriv P.V_ext) (profileCurvature A B p f) r ∧
      HasDerivWithinAt P.beta_ext (profileBetaSlope A B w p f) (Icc (T M) 1.05) r := by
  have hb : EqOn P.beta_ext (beta M) (Icc (T M) 1.05) :=
    fun y hy => beta_ext_eq_beta P ⟨hy.1, hy.2.trans (by norm_num)⟩
      (interior_subset (initialProfile_mem_interior M hy))
  have he := initialProfile_ext_agree P hr
  obtain ⟨_, hv, hq, hd⟩ := initialProfile_jet M hr
  dsimp only
  rw [he.eq_of_nhds, hb hr]
  exact ⟨hv.congr_of_eventuallyEq he, hq.congr_of_eventuallyEq he.deriv,
    hd.hasDerivWithinAt.congr_of_mem (fun _ hy => hb hy) hr⟩

end

end DelaunayDirect.MediumAngles
