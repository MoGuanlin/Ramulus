import DelaunayDirect.DirectModel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

def profileH (v a b p : ℝ) :=
  v * (p + 1 / p) / 2 - p * (1 + a) / 2 + p ^ 2 * (b - p) / (1 - p ^ 2)

def profileHp (v a b p : ℝ) :=
  v * (1 - 1 / p ^ 2) / 2 - (1 + a) / 2 + p * (2 * b - 3 * p + p ^ 3) / (1 - p ^ 2) ^ 2

def profileHpp (v b p : ℝ) :=
  v / p ^ 3 + 2 * (b * (1 + 3 * p ^ 2) - 3 * p - p ^ 3) / (1 - p ^ 2) ^ 3

variable {v b j p : ℝ}

lemma tan_half_mem (hj : j ∈ Ioo 0 P_pi2) : tan (j / 2) ∈ Ioo (0 : ℝ) 1 := by
  change 0 < j ∧ j < π / 2 at hj
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_⟩
  rw [← tan_pi_div_four]
  exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)

lemma two_mul_arctan_mem (hp : p ∈ Ioo (0 : ℝ) 1) : 2 * arctan p ∈ Ioo 0 P_pi2 := by
  have hl := arctan_strictMono hp.1
  have hu := arctan_strictMono hp.2
  rw [arctan_zero] at hl
  rw [arctan_one] at hu
  unfold P_pi2
  constructor <;> linarith

lemma tan_half_bijOn : BijOn (fun j => tan (j / 2)) (Ioo 0 P_pi2) (Ioo 0 1) := by
  refine InvOn.bijOn (f' := fun p => 2 * arctan p) ⟨?_, ?_⟩
    (fun _ => tan_half_mem) (fun _ => two_mul_arctan_mem)
  · intro j hj
    change 0 < j ∧ j < π / 2 at hj
    change 2 * arctan (tan (j / 2)) = j
    rw [arctan_tan (x := j / 2) (by linarith) (by linarith)]
    ring
  · intro p _
    change tan (2 * arctan p / 2) = p
    rw [mul_div_cancel_left₀ _ two_ne_zero, tan_arctan]

lemma profile_denom_pos (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < 1 - p ^ 2 := by
  rw [sub_pos, sq]
  exact (mul_lt_of_lt_one_right hp.1 hp.2).trans hp.2

theorem odeObj_eq_profileH (c r v : ℝ) (hj : j ∈ Ioo 0 P_pi2) :
    odeObj c r v j = profileH v (c * cos r) (c * sin r) (tan (j / 2)) := by
  have hc : 0 < cos j := cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hj.1, hj.2⟩
  have hp := tan_half_mem hj
  have hp₀ := hp.1
  have hd := profile_denom_pos hp
  rw [odeObj, cos_add, sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,
    cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq j (by linarith), profileH]
  field_simp
  ring

lemma profileH_hasDerivAt (v a b : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (profileH v a b) (profileHp v a b p) p := by
  have dp := hasDerivAt_id' p
  have hp₀ := hp.1
  have hd := profile_denom_pos hp
  have dinv := (hasDerivAt_const p (1 : ℝ)).fun_div dp hp₀.ne'
  have d₁ := ((dp.fun_add dinv).const_mul v).div_const 2
  have d₂ := (dp.mul_const (1 + a)).div_const 2
  have d₃ := ((dp.fun_pow 2).fun_mul (dp.const_sub b)).fun_div
    ((dp.fun_pow 2).const_sub 1) hd.ne'
  refine ((d₁.fun_sub d₂).fun_add d₃).congr_deriv ?_
  unfold profileHp
  norm_num
  field_simp
  ring

lemma profileHp_hasDerivAt (v a b : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (profileHp v a b) (profileHpp v b p) p := by
  have dp := hasDerivAt_id' p
  have hp₀ := hp.1
  have hd := profile_denom_pos hp
  have dinv := (hasDerivAt_const p (1 : ℝ)).fun_div (dp.fun_pow 2) (pow_ne_zero 2 hp₀.ne')
  have d₁ := ((dinv.const_sub 1).const_mul v).div_const 2
  have dn := dp.fun_mul (((dp.const_mul 3).const_sub (2 * b)).fun_add (dp.fun_pow 3))
  have d₂ := dn.fun_div (((dp.fun_pow 2).const_sub 1).fun_pow 2) (pow_ne_zero 2 hd.ne')
  refine ((d₁.sub_const ((1 + a) / 2)).fun_add d₂).congr_deriv ?_
  unfold profileHpp
  norm_num
  field_simp
  ring

lemma profileHpp_pos (hv : 0 < v) (hb : 1 < b) (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < profileHpp v b p := by
  have hp₀ := hp.1
  have hd := profile_denom_pos hp
  have h₁ := sub_pos.mpr hp.2
  have h₂ := sub_pos.mpr hb
  unfold profileHpp
  rw [show b * (1 + 3 * p ^ 2) - 3 * p - p ^ 3 =
    (1 - p) ^ 3 + (b - 1) * (1 + 3 * p ^ 2) by ring]
  positivity

lemma profileHp_strictMonoOn (a : ℝ) (hv : 0 < v) (hb : 1 < b) :
    StrictMonoOn (profileHp v a b) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hp => (profileHp_hasDerivAt v a b hp).continuousAt.continuousWithinAt)
  intro p hp
  have hm := interior_subset hp
  rw [(profileHp_hasDerivAt v a b hm).deriv]
  exact profileHpp_pos hv hb hm

theorem profileH_strictConvexOn (a : ℝ) (hv : 0 < v) (hb : 1 < b) :
    StrictConvexOn ℝ (Ioo 0 1) (profileH v a b) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _)
    (fun _ hp => (profileH_hasDerivAt v a b hp).continuousAt.continuousWithinAt)
  exact ((profileHp_strictMonoOn a hv hb).mono interior_subset).congr
    (fun _ hp => (profileH_hasDerivAt v a b (interior_subset hp)).deriv.symm)

end DelaunayDirect.EndRegions
