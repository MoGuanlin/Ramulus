module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.LabelMixing
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

variable {b : ℕ} {V t k z y : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p : Center}

theorem B_f_contractedValue (hq : CoreValueSpec b V Q) (hb : 32 ≤ b) (p : Center) :
    B_f (contractedValue b Q) p =
      (B_f (smoothedValue b Q) (contractLabel b p) -
        (1 - κ b) * fderiv ℝ (smoothedValue b Q) (contractLabel b p) (0, 1, 0)) / κ b := by
  have hκ := κ_pos hb
  unfold B_f
  rw [fderiv_contractedValue_k hq hb]
  simp only [fderiv_contractedValue_apply hq, contractedValue, contractLabel, mul_zero]
  field_simp
  ring

theorem B_f_contractedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : V ≤ 2) (hp : p ∈ recoveryBox b) (hy : |y| ≤ Y b) :
    B_f (contractedValue b Q) p + y * fderiv ℝ (contractedValue b Q) p (0, 0, 1) ≤
      (V * √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2) + 10 ^ 4 * (η b / s b + p.2.2 / M b)) / κ b := by
  have hc := contractLabel_mapsTo hb hp
  have hk := (fderiv_smoothedValue_k_mem_Icc hq hb hc).1
  have hκ : 0 ≤ 1 - κ b := by unfold κ; linarith only [η_pos b]
  rw [B_f_contractedValue hq hb, fderiv_contractedValue_apply hq,
    show contractLabel b (0, 0, 1) = (0, 0, 1) by simp [contractLabel],
    ← mul_div_assoc, ← add_div, sub_add_eq_add_sub]
  exact div_le_div_of_nonneg_right ((sub_le_self _ (mul_nonneg hκ hk)).trans
    (B_f_smoothedValue_le hq hb hV hc hy)) (κ_pos hb).le

theorem B_f_label_mul_position (p : Center) :
    B_f (fun x => x.2.1 * x.2.2) p = p.2.2 * (1 - c₀ p.1 * p.2.1) := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) p).snd
  have hd := hi.fst.fun_mul hi.snd
  change HasFDerivAt (fun x : Center => x.2.1 * x.2.2) _ p at hd
  have hf (v : Center) : fderiv ℝ (fun x : Center => x.2.1 * x.2.2) p v =
      p.2.1 * v.2.2 + p.2.2 * v.2.1 := by rw [hd.fderiv]; rfl
  simp only [B_f, hf]
  ring

theorem B_f_label_mul_position_add_le (hp : p ∈ recoveryBox b) (y : ℝ) :
    B_f (fun x => x.2.1 * x.2.2) p + y * p.2.1 ≤
      √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2) + 2 * p.2.2 := by
  have hk : |p.2.1| ≤ 1 := abs_le.mpr hp.2.1
  have hy : |y * p.2.1| ≤ √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hk).trans
      (abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  rw [B_f_label_mul_position, add_comm, mul_comm p.2.2]
  exact add_le_add ((le_abs_self _).trans hy) (mul_le_mul_of_nonneg_right
    (one_sub_c₀_mul_mem_Icc _ hk).2 (recoveryBox_z_mem_Icc hp).1)

theorem B_f_mixedValue_add_mul_fderiv_z (hq : CoreValueSpec b V Q) (p : Center) (y : ℝ) :
    B_f (mixedValue b Q) p + y * fderiv ℝ (mixedValue b Q) p (0, 0, 1) =
      (1 - 20 * η b) * (B_f (contractedValue b Q) p +
        y * fderiv ℝ (contractedValue b Q) p (0, 0, 1)) +
      20 * η b * (B_f (fun x => x.2.1 * x.2.2) p + y * p.2.1) := by
  rw [B_f_label_mul_position]
  simp only [B_f, fderiv_mixedValue_apply hq, mixedValue]
  ring

private theorem mixed_weight_le_one (hb : 32 ≤ b) : (1 - 20 * η b) / κ b ≤ 1 :=
  (div_le_one (κ_pos hb)).mpr (by unfold κ; linarith only [η_pos b])

private theorem mixed_error_le (hb : 32 ≤ b) (hz : z ∈ Icc 0 1) :
    (1 - 20 * η b) * (10 ^ 4 * (η b / s b + z / M b)) / κ b + 40 * η b * z ≤
      10 ^ 5 * (η b / s b + z / M b) := by
  have hη := η_pos b
  have he := le_div_self hη.le (s_pos b) (s_le_one b)
  have hm := div_nonneg hz.1 (M_pos b).le
  have he' := hη.le.trans he
  rw [← div_mul_eq_mul_div]
  refine (add_le_add (mul_le_of_le_one_left (by positivity) (mixed_weight_le_one hb))
    (mul_le_of_le_one_right (by positivity) hz.2)).trans ?_
  linarith only [he, hm, he']

theorem B_f_mixedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ recoveryBox b) (hy : |y| ≤ Y b) :
    B_f (mixedValue b Q) p + y * fderiv ℝ (mixedValue b Q) p (0, 0, 1) ≤
      V * √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2) + 10 ^ 5 * (η b / s b + p.2.2 / M b) := by
  rw [B_f_mixedValue_add_mul_fderiv_z hq]
  refine (add_le_add (mul_le_mul_of_nonneg_left (B_f_contractedValue_le hq hb hV hp hy)
    (one_sub_twenty_mul_η_pos hb).le) (mul_le_mul_of_nonneg_left
      (B_f_label_mul_position_add_le hp y) (mul_nonneg (by norm_num) (η_pos b).le))).trans ?_
  calc
    _ = ((1 - 20 * η b) * V / κ b + 20 * η b) * √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2) +
        ((1 - 20 * η b) * (10 ^ 4 * (η b / s b + p.2.2 / M b)) / κ b +
          40 * η b * p.2.2) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (mixed_price_le hb hV₀) (sqrt_nonneg _))
      (mixed_error_le hb (recoveryBox_z_mem_Icc hp))

def reflectCenter (p : Center) : Center := (1 - p.1, -p.2.1, p.2.2)

def recoveredValue (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : Center) : ℝ :=
  (mixedValue b Q p - mixedValue b Q (reflectCenter p)) / 2

@[simp] theorem reflectCenter_reflectCenter (p : Center) :
    reflectCenter (reflectCenter p) = p := by simp [reflectCenter]

theorem reflectCenter_mapsTo (b : ℕ) :
    MapsTo reflectCenter (recoveryBox b) (recoveryBox b) := by
  rintro ⟨t, k, z⟩ ⟨⟨ht, ht'⟩, ⟨hk, hk'⟩, hz⟩
  have hd : 0 < 1 + s b := add_pos zero_lt_one (s_pos b)
  have hs : 1 - 1 / (1 + s b) = s b / (1 + s b) := by
    rw [one_sub_div hd.ne', add_sub_cancel_left]
  change (1 - t, -k, z) ∈ recoveryBox b
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hz⟩ <;> linarith

theorem reflect_mem_recoveryBox (hp : (t, k, z) ∈ recoveryBox b) :
    (1 - t, -k, z) ∈ recoveryBox b := reflectCenter_mapsTo b hp

theorem recoveredValue_reflect (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : Center) :
    recoveredValue b Q p = -recoveredValue b Q (reflectCenter p) := by
  rw [recoveredValue, recoveredValue, reflectCenter_reflectCenter]
  ring

theorem recoveredValue_reverse (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : (t, k, z) ∈ recoveryBox b) :
    recoveredValue b Q (t, k, z) = k + recoveredValue b Q (t, -k, 1 - z) := by
  simp only [recoveredValue, reflectCenter, neg_neg]
  rw [mixedValue_reverse hq hb hp, mixedValue_reverse hq hb (reflect_mem_recoveryBox hp), neg_neg]
  ring

theorem contDiff_reflectCenter : ContDiff ℝ 2 reflectCenter := by
  unfold reflectCenter
  fun_prop

theorem contDiff_recoveredValue (hq : CoreValueSpec b V Q) :
    ContDiff ℝ 2 (recoveredValue b Q) :=
  ((contDiff_mixedValue hq).sub ((contDiff_mixedValue hq).comp contDiff_reflectCenter)).div_const 2

theorem fderiv_recoveredValue_apply (hq : CoreValueSpec b V Q) (p v : Center) :
    fderiv ℝ (recoveredValue b Q) p v = (fderiv ℝ (mixedValue b Q) p v +
      fderiv ℝ (mixedValue b Q) (reflectCenter p) (v.1, v.2.1, -v.2.2)) / 2 := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have hr := (hi.fst.const_sub 1).prodMk (hi.snd.fst.neg.prodMk hi.snd.snd)
  change HasFDerivAt reflectCenter _ p at hr
  have hd := (contDiff_mixedValue hq).differentiable (by norm_num)
  have hf := ((hd p).hasFDerivAt.fun_sub
    ((hd (reflectCenter p)).hasFDerivAt.comp p hr)).const_mul (2 : ℝ)⁻¹
  simp only [Function.comp_apply, ← div_eq_inv_mul] at hf
  change HasFDerivAt (recoveredValue b Q) _ p at hf
  have he : -((v.1, v.2.1, -v.2.2) : Center) = (-v.1, -v.2.1, v.2.2) := by ext <;> simp
  rw [hf.fderiv, div_eq_inv_mul, ← sub_neg_eq_add, ← map_neg, he]
  rfl

theorem fderiv_recoveredValue_z (hq : CoreValueSpec b V Q) (p : Center) :
    fderiv ℝ (recoveredValue b Q) p (0, 0, 1) = (fderiv ℝ (mixedValue b Q) p (0, 0, 1) -
      fderiv ℝ (mixedValue b Q) (reflectCenter p) (0, 0, 1)) / 2 := by
  have he : ((0, 0, -1) : Center) = -((0, 0, 1) : Center) := by ext <;> simp
  rw [fderiv_recoveredValue_apply hq, he, map_neg, sub_eq_add_neg]

private theorem half_add_mem_Icc {x y d : ℝ} (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) :
    (x + y) / 2 ∈ Icc 0 d := by
  refine ⟨div_nonneg (add_nonneg hx.1 hy.1) zero_le_two, ?_⟩
  rw [div_le_iff₀ zero_lt_two, mul_two]
  exact add_le_add hx.2 hy.2

private theorem abs_half_sub_le {x y d : ℝ} (hx : |x| ≤ d) (hy : |y| ≤ d) :
    |(x - y) / 2| ≤ d := by
  rw [abs_div, abs_two, div_le_iff₀ zero_lt_two, mul_two]
  exact (abs_sub _ _).trans (add_le_add hx hy)

variable {t₁ t₂ k₁ k₂ z₁ z₂ : ℝ}

theorem fderiv_recoveredValue_t_nonneg (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ recoveryBox b) : 0 ≤ fderiv ℝ (recoveredValue b Q) p (1, 0, 0) := by
  simp only [fderiv_recoveredValue_apply hq, neg_zero]
  exact div_nonneg (add_nonneg (fderiv_mixedValue_t_nonneg hq hb hp)
    (fderiv_mixedValue_t_nonneg hq hb (reflectCenter_mapsTo b hp))) zero_le_two

theorem fderiv_recoveredValue_k_mem_Icc (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ recoveryBox b) : fderiv ℝ (recoveredValue b Q) p (0, 1, 0) ∈ Icc 0 1 := by
  simp only [fderiv_recoveredValue_apply hq, neg_zero]
  exact half_add_mem_Icc (fderiv_mixedValue_k_mem_Icc hq hb hp)
    (fderiv_mixedValue_k_mem_Icc hq hb (reflectCenter_mapsTo b hp))

theorem abs_fderiv_recoveredValue_z_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : 3 / 2 ≤ V) (hp : p ∈ recoveryBox b) :
    |fderiv ℝ (recoveredValue b Q) p (0, 0, 1)| ≤ V := by
  rw [fderiv_recoveredValue_z hq]
  exact abs_half_sub_le (abs_fderiv_mixedValue_z_le hq hb hV hp)
    (abs_fderiv_mixedValue_z_le hq hb hV (reflectCenter_mapsTo b hp))

theorem abs_recoveredValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : 3 / 2 ≤ V) (hp : p ∈ recoveryBox b) : |recoveredValue b Q p| ≤ V * p.2.2 :=
  abs_half_sub_le (abs_mixedValue_le hq hb hV hp)
    (abs_mixedValue_le hq hb hV (reflectCenter_mapsTo b hp))

theorem w₀_one_sub (t : ℝ) : w₀ (1 - t) = w₀ t := by simp [w₀, mul_comm]

theorem lam_one_sub (t : ℝ) : lam (1 - t) = lam t := by simp [lam, add_comm]

theorem ℓ_one_sub (t : ℝ) : ℓ (1 - t) = ℓ t := by rw [ℓ, w₀_one_sub, lam_one_sub, ℓ]

theorem c₀_one_sub (t : ℝ) : c₀ (1 - t) = -c₀ t := by
  rw [c₀, lam_one_sub, c₀, ← neg_div]
  ring

theorem B_f_recoveredValue (hq : CoreValueSpec b V Q) (p : Center) :
    B_f (recoveredValue b Q) p =
      (B_f (mixedValue b Q) p + B_f (mixedValue b Q) (reflectCenter p)) / 2 := by
  unfold B_f
  rw [fderiv_recoveredValue_z hq]
  simp only [fderiv_recoveredValue_apply hq, neg_zero, recoveredValue, reflectCenter,
    w₀_one_sub, c₀_one_sub]
  ring

theorem B_f_recoveredValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ recoveryBox b) (hy : |y| ≤ Y b) :
    B_f (recoveredValue b Q) p + y * fderiv ℝ (recoveredValue b Q) p (0, 0, 1) ≤
      V * √(y ^ 2 + (ℓ p.1 * p.2.2) ^ 2) + 10 ^ 5 * (η b / s b + p.2.2 / M b) := by
  have hr := B_f_mixedValue_le hq hb hV₀ hV (reflectCenter_mapsTo b hp)
    (y := -y) (by rwa [abs_neg])
  rw [B_f_recoveredValue hq, fderiv_recoveredValue_z hq]
  simp only [reflectCenter, ℓ_one_sub, neg_sq] at hr ⊢
  linarith only [B_f_mixedValue_le hq hb hV₀ hV hp hy, hr]

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
