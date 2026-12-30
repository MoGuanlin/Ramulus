module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.CenterControl
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Basic

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set Metric

variable {b : ℕ} {V t k z : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p : Center}

def recoveryBox (b : ℕ) : Set Center :=
  Icc (s b / (1 + s b)) (1 / (1 + s b)) ×ˢ
    Icc (-1) 1 ×ˢ Icc (z₀ b) (1 - z₀ b)

def κ (b : ℕ) : ℝ := 1 - 4 * η b

def contractLabel (b : ℕ) (p : Center) : Center := (p.1, κ b * p.2.1, p.2.2)

def contractedValue (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : Center) : ℝ :=
  smoothedValue b Q (contractLabel b p) / κ b

def mixedValue (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) (p : Center) : ℝ :=
  (1 - 20 * η b) * contractedValue b Q p + 20 * η b * (p.2.1 * p.2.2)

theorem κ_pos (hb : 32 ≤ b) : 0 < κ b := by
  unfold κ
  linarith only [η_lt_one_div_128 hb]

theorem one_sub_twenty_mul_η_pos (hb : 32 ≤ b) : 0 < 1 - 20 * η b := by
  linarith only [η_lt_one_div_128 hb]

theorem contractLabel_mapsTo (hb : 32 ≤ b) :
    MapsTo (contractLabel b) (recoveryBox b) (centerBox b) := by
  intro p hp
  refine ⟨hp.1, ?_, hp.2.2⟩
  change κ b * p.2.1 ∈ Icc (-1 + 4 * η b) (κ b)
  rw [show -1 + 4 * η b = -κ b by unfold κ; ring, mem_Icc, ← abs_le, abs_mul,
    abs_of_pos (κ_pos hb)]
  exact mul_le_of_le_one_right (κ_pos hb).le (abs_le.mpr hp.2.1)

theorem recoveryBox_z_mem_Icc (hp : p ∈ recoveryBox b) : p.2.2 ∈ Icc 0 1 := by
  have hz : 0 < z₀ b := by unfold z₀; positivity
  exact ⟨hz.le.trans hp.2.2.1, hp.2.2.2.trans (sub_le_self _ hz.le)⟩

theorem reverse_mem_recoveryBox (hp : (t, k, z) ∈ recoveryBox b) :
    (t, -k, 1 - z) ∈ recoveryBox b := by
  rcases hp with ⟨ht, ⟨hk, hk'⟩, hz, hz'⟩
  refine ⟨ht, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem contDiff_contractLabel (b : ℕ) : ContDiff ℝ 2 (contractLabel b) := by
  unfold contractLabel
  fun_prop

theorem contDiff_contractedValue (hq : CoreValueSpec b V Q) :
    ContDiff ℝ 2 (contractedValue b Q) :=
  ((contDiff_smoothedValue hq).comp (contDiff_contractLabel b)).div_const _

theorem contDiff_mixedValue (hq : CoreValueSpec b V Q) : ContDiff ℝ 2 (mixedValue b Q) := by
  have := contDiff_contractedValue hq
  unfold mixedValue
  fun_prop

theorem fderiv_contractedValue_apply (hq : CoreValueSpec b V Q) (p v : Center) :
    fderiv ℝ (contractedValue b Q) p v =
      fderiv ℝ (smoothedValue b Q) (contractLabel b p) (contractLabel b v) / κ b := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have hc := hi.fst.prodMk ((hi.snd.fst.const_mul (κ b)).prodMk hi.snd.snd)
  change HasFDerivAt (contractLabel b) _ p at hc
  have hd := (contDiff_smoothedValue hq).differentiable (by norm_num) (contractLabel b p)
  have hf := (hd.hasFDerivAt.comp p hc).const_mul (κ b)⁻¹
  simp only [Function.comp_apply, ← div_eq_inv_mul] at hf
  change HasFDerivAt (contractedValue b Q) _ p at hf
  rw [hf.fderiv, div_eq_inv_mul]
  rfl

theorem fderiv_contractedValue_k (hq : CoreValueSpec b V Q) (hb : 32 ≤ b) (p : Center) :
    fderiv ℝ (contractedValue b Q) p (0, 1, 0) =
      fderiv ℝ (smoothedValue b Q) (contractLabel b p) (0, 1, 0) := by
  have he : contractLabel b (0, 1, 0) = κ b • ((0, 1, 0) : Center) := by
    simp [contractLabel, Prod.smul_mk]
  rw [fderiv_contractedValue_apply hq, he, map_smul, smul_eq_mul,
    mul_div_cancel_left₀ _ (κ_pos hb).ne']

theorem fderiv_mixedValue_apply (hq : CoreValueSpec b V Q) (p v : Center) :
    fderiv ℝ (mixedValue b Q) p v =
      (1 - 20 * η b) * fderiv ℝ (contractedValue b Q) p v +
        20 * η b * (p.2.1 * v.2.2 + p.2.2 * v.2.1) := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) p).snd
  have hd := (contDiff_contractedValue hq).differentiable (by norm_num) p
  have hf := (hd.hasFDerivAt.const_mul (1 - 20 * η b)).fun_add
    ((hi.fst.fun_mul hi.snd).const_mul (20 * η b))
  change HasFDerivAt (mixedValue b Q) _ p at hf
  rw [hf.fderiv]
  rfl

theorem contractedValue_reverse (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : (t, k, z) ∈ recoveryBox b) :
    contractedValue b Q (t, k, z) = k + contractedValue b Q (t, -k, 1 - z) := by
  simp only [contractedValue, contractLabel, mul_neg]
  rw [smoothedValue_reverse hq hb (contractLabel_mapsTo hb hp), add_div,
    mul_div_cancel_left₀ _ (κ_pos hb).ne']

theorem mixedValue_reverse (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : (t, k, z) ∈ recoveryBox b) :
    mixedValue b Q (t, k, z) = k + mixedValue b Q (t, -k, 1 - z) := by
  rw [mixedValue, mixedValue, contractedValue_reverse hq hb hp]
  ring

variable {t₁ t₂ k₁ k₂ z₁ z₂ : ℝ}

theorem fderiv_contractedValue_t_nonneg (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ recoveryBox b) : 0 ≤ fderiv ℝ (contractedValue b Q) p (1, 0, 0) := by
  simp only [fderiv_contractedValue_apply hq, contractLabel, mul_zero]
  exact div_nonneg (fderiv_smoothedValue_t_nonneg hq hb (contractLabel_mapsTo hb hp)) (κ_pos hb).le

theorem fderiv_mixedValue_t_nonneg (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ recoveryBox b) : 0 ≤ fderiv ℝ (mixedValue b Q) p (1, 0, 0) := by
  simp only [fderiv_mixedValue_apply hq, mul_zero, add_zero]
  exact mul_nonneg (one_sub_twenty_mul_η_pos hb).le (fderiv_contractedValue_t_nonneg hq hb hp)

private theorem mix_mem_Icc (hb : 32 ≤ b) {x y d : ℝ} (hx : x ∈ Icc 0 d) (hy : y ∈ Icc 0 d) :
    (1 - 20 * η b) * x + 20 * η b * y ∈ Icc 0 d :=
  convex_Icc (𝕜 := ℝ) 0 d hx hy (one_sub_twenty_mul_η_pos hb).le
    (mul_nonneg (by norm_num) (η_pos b).le) (sub_add_cancel _ _)

theorem fderiv_contractedValue_k_mem_Icc (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ recoveryBox b) : fderiv ℝ (contractedValue b Q) p (0, 1, 0) ∈ Icc 0 1 := by
  rw [fderiv_contractedValue_k hq hb]
  exact fderiv_smoothedValue_k_mem_Icc hq hb (contractLabel_mapsTo hb hp)

theorem fderiv_mixedValue_k_mem_Icc (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ recoveryBox b) : fderiv ℝ (mixedValue b Q) p (0, 1, 0) ∈ Icc 0 1 := by
  simp only [fderiv_mixedValue_apply hq, mul_zero, mul_one, zero_add]
  exact mix_mem_Icc hb (fderiv_contractedValue_k_mem_Icc hq hb hp) (recoveryBox_z_mem_Icc hp)

theorem mixed_price_le (hb : 32 ≤ b) (hV : 3 / 2 ≤ V) :
    (1 - 20 * η b) * V / κ b + 20 * η b ≤ V := by
  have h : 20 ≤ 16 * V := by linarith only [hV]
  rw [← le_sub_iff_add_le, div_le_iff₀ (κ_pos hb), κ]
  linarith only [mul_le_mul_of_nonneg_right h (η_pos b).le, sq_nonneg (η b)]

private theorem abs_div_κ_le (hb : 32 ≤ b) {x d : ℝ} (hx : |x| ≤ V * d) :
    |x / κ b| ≤ V / κ b * d := by
  rw [abs_div, abs_of_pos (κ_pos hb), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hx (κ_pos hb).le

private theorem abs_mix_le (hb : 32 ≤ b) (hV : 3 / 2 ≤ V) {x y d : ℝ}
    (hx : |x| ≤ V / κ b * d) (hy : |y| ≤ d) :
    |(1 - 20 * η b) * x + 20 * η b * y| ≤ V * d := by
  have ha := (one_sub_twenty_mul_η_pos hb).le
  have hc : 0 ≤ 20 * η b := mul_nonneg (by norm_num) (η_pos b).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)).trans ?_
  rw [← mul_assoc, ← mul_div_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (mixed_price_le hb hV) ((abs_nonneg y).trans hy)

theorem abs_mixedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b) (hV : 3 / 2 ≤ V)
    (hp : p ∈ recoveryBox b) : |mixedValue b Q p| ≤ V * p.2.2 := by
  have hz := (recoveryBox_z_mem_Icc hp).1
  refine abs_mix_le hb hV (abs_div_κ_le hb (abs_smoothedValue_le hq hb
    (contractLabel_mapsTo hb hp))) ?_
  rw [abs_mul, abs_of_nonneg hz]
  exact mul_le_of_le_one_left hz (abs_le.mpr hp.2.1)

theorem abs_fderiv_contractedValue_z_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ recoveryBox b) : |fderiv ℝ (contractedValue b Q) p (0, 0, 1)| ≤ V / κ b := by
  simp only [fderiv_contractedValue_apply hq, contractLabel, mul_zero, abs_div,
    abs_of_pos (κ_pos hb)]
  exact div_le_div_of_nonneg_right (abs_fderiv_smoothedValue_z_le hq hb
    (contractLabel_mapsTo hb hp)) (κ_pos hb).le

theorem abs_fderiv_mixedValue_z_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : 3 / 2 ≤ V) (hp : p ∈ recoveryBox b) :
    |fderiv ℝ (mixedValue b Q) p (0, 0, 1)| ≤ V := by
  have h := abs_fderiv_contractedValue_z_le hq hb hp
  simp only [fderiv_mixedValue_apply hq, mul_one, mul_zero, add_zero]
  simpa only [mul_one] using abs_mix_le hb hV (d := 1) (by rwa [mul_one]) (abs_le.mpr hp.2.1)

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
