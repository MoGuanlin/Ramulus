import DelaunayChains.Switches.SlideDual
import DelaunayChains.Switches.SlideTangent
import DelaunayChains.Switches.SwitchProjection

namespace DelaunayChains.Switches

open ODEModel Real Set

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S) {x z u : ℝ}

def BoSide (cubic : Bool) (z : ℝ) : Prop := if cubic then 0 ≤ z else z ≤ 0

def BoPiece (cubic : Bool) (x z : ℝ) : ℝ :=
  if cubic then -z - (1 - x ^ 3) * S.D_dual B.b_zero z else S.R_dual B.b_zero (-z)

def BoX (cubic : Bool) (x z : ℝ) : ℝ :=
  if cubic then 3 * x ^ 2 * S.D_dual B.b_zero z else 0

def BoZ (cubic : Bool) (x z : ℝ) : ℝ :=
  if cubic then -1 - (1 - x ^ 3) * deriv (S.D_dual B.b_zero) z
  else B_coef S.C (dualAngle B (-z))

theorem Bo_eq_piece {cubic : Bool} (hz : BoSide cubic z) (x : ℝ) :
    Bo B x z = BoPiece B cubic x z := by
  cases cubic
  · exact ite_eq_left (show z ≤ 0 from hz)
  · exact Bo_of_nonneg B x hz

theorem BoPiece_deriv (cubic : Bool) {X Z : ℝ → ℝ} {a dx dz : ℝ}
    (hx : HasDerivAt X dx a) (hz : HasDerivAt Z dz a) :
    HasDerivAt (fun s => BoPiece B cubic (X s) (Z s))
      (BoX B cubic (X a) (Z a) * dx + BoZ B cubic (X a) (Z a) * dz) a := by
  cases cubic
  · refine ((R_dual_deriv B (-Z a)).comp a hz.neg).congr_deriv ?_
    simp [BoX, BoZ]
  · have hd := (D_dual_deriv B (Z a)).differentiableAt.hasDerivAt.comp a hz
    refine (hz.neg.fun_sub (((hx.fun_pow 3).const_sub 1).fun_mul hd)).congr_deriv ?_
    simp only [BoX, BoZ, ite_true, Nat.cast_ofNat, Nat.reduceSub, Function.comp_apply]
    ring

theorem BoZ_cubic (x z : ℝ) : BoZ B true x z =
    x ^ 3 * (-1) + (1 - x ^ 3) * B_coef S.C (dualAngle B z) := by
  simp only [BoZ, ite_true, (D_dual_deriv B z).deriv]
  ring

theorem abs_BoZ_le (cubic : Bool) (hx : x ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    |BoZ B cubic x z| ≤ S.C := by
  have hB (g : ℝ) : |B_coef S.C g| ≤ S.C := by
    rw [B_coef, abs_mul, abs_of_pos (level_pos S)]
    exact mul_le_of_le_one_right (level_pos S).le (abs_sin_le_one g)
  cases cubic
  · exact hB _
  · have h1 : 1 ≤ S.C := le_trans (by norm_num [C_lo18]) S.hC_lo.le
    have hm : (-1 : ℝ) ∈ Icc (-S.C) S.C := ⟨neg_le_neg h1, by linarith only [h1]⟩
    rw [BoZ_cubic, abs_le]
    have hb : B_coef S.C (dualAngle B z) ∈ Icc (-S.C) S.C := abs_le.mp (hB _)
    exact convex_Icc (-S.C) S.C hm hb (pow_nonneg hx.1 3)
      (sub_nonneg.mpr (pow_le_one₀ (n := 3) hx.1 hx.2)) (by ring)

def slideGap (cubic : Bool) (x z : ℝ) : ℝ :=
  let bz := BoZ B cubic x z
  ell x * (1 + x * z) * √(S.C ^ 2 - bz ^ 2) - 1 + x * Bo B x z -
    x * (x + z) * bz - ell x ^ 2 * BoX B cubic x z

theorem sqrt_sub_B_sq (S : ShootingBounds) {g : ℝ} (hg : g ∈ J_shoot) :
    √(S.C ^ 2 - B_coef S.C g ^ 2) = A_coef S.C g := by
  have he : S.C ^ 2 - B_coef S.C g ^ 2 = A_coef S.C g ^ 2 := by
    unfold B_coef A_coef
    linear_combination -S.C ^ 2 * sin_sq_add_cos_sq g
  rw [he, Real.sqrt_sq (A_pos S hg).le]

theorem slideGap_at_neg (x : ℝ) (hu : 0 ≤ u) :
    let g := dualAngle B u
    slideGap B false x (-u) =
      ell x * (1 - x * u) * A_coef S.C g - 1 + x * V_of S.C S.T k_corr g - x ^ 2 * B_coef S.C g := by
  have hg := dual_domain B (dualAngle_mem B u)
  simp only [slideGap, BoX, BoZ, Bool.false_eq_true, ite_false, neg_neg, Bo,
    ite_eq_left (neg_nonpos.mpr hu), sqrt_sub_B_sq S hg, R_eq_objective, dualObjective]
  unfold B_coef
  ring

theorem slideGap_nonneg_at_neg (hx : x ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ slideGap B false x (-u) := by
  let g := dualAngle B u
  have hg : g ∈ J_shoot := dual_domain B (dualAngle_mem B u)
  rw [slideGap_at_neg B x hu.1]
  rcases hx.1.eq_or_lt with rfl | hx0
  · simpa [ell] using sub_nonneg.mpr (S.hshape_A_gt_one g hg).le
  have ht : ell x ∈ Ico (0 : ℝ) 1 := by
    refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' zero_lt_one).mpr ?_⟩
    linarith only [sq_pos_of_pos hx0]
  have he : ell (ell x) = x := by rw [ell, ell_sq hx, sub_sub_cancel, Real.sqrt_sq hx.1]
  have hP := dualAngle_mul_A_le_P0 B (hu.2.trans (one_lt_lastSlope S).le)
  have hV : V0_fun S.C g (S.T g) ≤ V_of S.C S.T k_corr g :=
    le_add_of_nonneg_right (div_nonneg (le_max_left _ _) (by norm_num))
  have hgap : 0 ≤ V_of S.C S.T k_corr g - ell x * u * A_coef S.C g - slideF S.C g (ell x) := by
    linarith only [hV, slideF_support S hg ht, mul_le_mul_of_nonneg_left hP ht.1]
  refine (mul_nonneg hx.1 hgap).trans_eq ?_
  rw [slideF, he]
  field_simp
  ring

theorem slideGap_cubic (hx : x ∈ Icc (0 : ℝ) 1) (hz : 0 ≤ z) :
    let t := ell x
    let D := S.D_dual B.b_zero z
    let p := deriv (S.D_dual B.b_zero) z
    slideGap B true x z = t * ((1 + x * z) * √(S.C ^ 2 - (1 + (1 - x ^ 3) * p) ^ 2) - t +
      t * ((1 + x + x ^ 2) / (1 + x)) * x * ((x + z) * p - D) - 3 * t * x ^ 2 * D) := by
  have he : 1 - x ^ 3 = ell x ^ 2 * ((1 + x + x ^ 2) / (1 + x)) := by
    have h : 0 < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx.1
    rw [ell_sq hx]
    field_simp
    ring
  let p := deriv (S.D_dual B.b_zero) z
  have hb : BoZ B true x z = -(1 + (1 - x ^ 3) * p) := by
    simp only [BoZ, ite_true, p]
    ring
  simp only [slideGap, hb, neg_sq, BoX, ite_true, Bo_of_nonneg B x hz]
  linear_combination ell_sq hx + x * ((x + z) * p - S.D_dual B.b_zero z) * he

theorem slideGap_nonneg_cubic (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 ≤ slideGap B true x z := by
  have hd := (D_dual_deriv B z).differentiableAt.hasDerivAt
  have h := B.cert_slide_pos_branch x hx z hz _ hd.hasDerivWithinAt
  rw [slideGap_cubic B hx hz.1]
  exact mul_nonneg (Real.sqrt_nonneg _) h.2.le

theorem slideGap_nonneg {cubic : Bool} (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1)
    (hs : BoSide cubic z) : 0 ≤ slideGap B cubic x z := by
  cases cubic
  · simpa only [neg_neg] using
      slideGap_nonneg_at_neg B hx (u := -z) ⟨neg_nonneg.mpr hs, neg_le.mpr hz.1⟩
  · exact slideGap_nonneg_cubic B hx ⟨hs, hz.2⟩

theorem slide_projection {v p : ℝ} (hv : |v| ≤ S.C) (hp : 0 < cos p) :
    √(S.C ^ 2 - v ^ 2) ≤ S.C / cos p - v * tan p := by
  let a := √(S.C ^ 2 - v ^ 2)
  have ha : a ^ 2 = S.C ^ 2 - v ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (hv.trans (le_abs_self _))))
  rw [tan_eq_sin_div_cos, ← mul_div_assoc, div_sub_div_same, le_div_iff₀ hp, le_sub_iff_add_le]
  refine le_of_sq_le_sq ?_ (level_pos S).le
  calc
    _ ≤ (a * cos p + v * sin p) ^ 2 + (a * sin p - v * cos p) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = a ^ 2 + v ^ 2 := by linear_combination (a ^ 2 + v ^ 2) * sin_sq_add_cos_sq p
    _ = S.C ^ 2 := by rw [ha, sub_add_cancel]

def slideRate (cubic : Bool) (x z p : ℝ) : ℝ :=
  let bz := BoZ B cubic x z
  ell x * (1 + x * z) * (S.C / cos p - bz * tan p) - 1 + x * Bo B x z -
    x * (x + z) * bz - ell x ^ 2 * BoX B cubic x z

theorem slideRate_nonneg {cubic : Bool} {p : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hs : BoSide cubic z) (hp : 0 < cos p) :
    0 ≤ slideRate B cubic x z p := by
  have h : 0 ≤ 1 + x * z := by
    linarith only [hx.2, mul_le_mul_of_nonneg_left hz.1 hx.1]
  have hm : 0 ≤ ell x * (1 + x * z) := mul_nonneg (Real.sqrt_nonneg _) h
  refine (slideGap_nonneg B hx hz hs).trans ?_
  dsimp only [slideGap, slideRate]
  linarith only [mul_le_mul_of_nonneg_left (slide_projection (abs_BoZ_le B cubic hx z) hp) hm]

end

end DelaunayChains.Switches
