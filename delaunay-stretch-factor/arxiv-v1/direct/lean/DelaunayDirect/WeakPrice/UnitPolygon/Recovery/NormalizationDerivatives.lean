module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.Normalization
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set

variable {b : ℕ} {V τ w : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p : StripPoint}

def stripX (w : ℝ) : ℝ := 2 * w / (1 + w ^ 2)

def stripC (w : ℝ) : ℝ := (1 - w ^ 2) / (1 + w ^ 2)

abbrev RowData := ℝ × ℝ × ℝ × ℝ

def valueSlopes (P : StripPoint → ℝ) (p : StripPoint) : RowData :=
  (P p, fderiv ℝ P p (1, 0, 0), fderiv ℝ P p (0, 1, 0), fderiv ℝ P p (0, 0, 1))

def rowV (k r : ℝ) (D : RowData) : ℝ := k - 2 * r * D.1 + D.2.2.2

def rowG (τ r : ℝ) (D : RowData) : ℝ := 1 - τ * (1 + τ * r) * D.2.2.1

def rowC (τ β₀ c k r : ℝ) (D : RowData) : ℝ :=
  rowG τ r D - (1 + τ * r) * (c * (D.1 - k * D.2.2.1) + β₀ * D.2.1) -
    τ * c * rowV k r D

theorem uniqueDiffOn_stripBox (hb : 32 ≤ b) : UniqueDiffOn ℝ (stripBox b) := by
  have hs : s b < 1 := by
    rw [s, ε_eq_inv_pow, inv_pow, ← pow_mul]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))
  exact (uniqueDiffOn_Icc hs).prod ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).prod
    (uniqueDiffOn_Icc (by linarith only [T_pos b])))

theorem hasDerivAt_tanh_d_r (u : ℝ) : HasDerivAt tanh (d_r (tanh u)) u := by
  have hc := cosh_pos u
  rw [show tanh = fun x => sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
  apply ((hasDerivAt_sinh u).fun_div (hasDerivAt_cosh u) hc.ne').congr_deriv
  unfold d_r
  field_simp

theorem hasDerivAt_stripT (hw : 0 < w) : HasDerivAt stripT (-1 / (1 + w) ^ 2) w := by
  apply ((hasDerivAt_const w (1 : ℝ)).fun_div ((hasDerivAt_id' w).const_add 1)
    (by dsimp; positivity)).congr_deriv
  simp

private theorem contDiff_tanh_two : ContDiff ℝ 2 tanh := by
  rw [show tanh = fun x => sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
  exact contDiff_sinh.div contDiff_cosh (fun x => (cosh_pos x).ne')

theorem contDiffAt_stripH (hq : CoreValueSpec b V Q) (hp : p ∈ stripBox b) :
    ContDiffAt ℝ 2 (stripH b Q) p := by
  have hw := (s_pos b).trans_le hp.1.1
  have hf := contDiff_recoveredValue hq
  have hr := contDiff_tanh_two
  unfold stripH stripCenter stripT stripZ
  fun_prop (disch := positivity)

theorem contDiffAt_normalizedValue (hq : CoreValueSpec b V Q) (hp : p ∈ stripBox b) :
    ContDiffAt ℝ 2 (normalizedValue b Q) p := by
  have hH := contDiffAt_stripH hq hp
  have hr := contDiff_tanh_two
  unfold normalizedValue d_r
  fun_prop (disch := exact (d_r_tanh_pos _).ne')

private theorem hasDerivAt_d_r (r : ℝ) : HasDerivAt d_r (-2 * r) r := by
  apply ((hasDerivAt_pow 2 r).const_sub 1).congr_deriv
  norm_num [neg_mul]

theorem fderiv_stripH_apply (hq : CoreValueSpec b V Q) (hp : p ∈ stripBox b) (q : StripPoint) :
    fderiv ℝ (stripH b Q) p q = tanh p.2.2 * q.2.1 + d_r (tanh p.2.2) *
      (fderiv ℝ (normalizedValue b Q) p q +
        (p.2.1 - 2 * tanh p.2.2 * normalizedValue b Q p) * q.2.2) := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) p).snd
  have hr := (hasDerivAt_tanh_d_r p.2.2).comp_hasFDerivAt p hi.snd
  have hd := (hasDerivAt_d_r (tanh p.2.2)).comp_hasFDerivAt p hr
  have hP := ((contDiffAt_normalizedValue hq hp).differentiableAt (by norm_num)).hasFDerivAt
  have h := (hr.fun_mul hi.fst).fun_add (hd.fun_mul hP)
  have he := h.congr_of_eventuallyEq (Filter.Eventually.of_forall (stripH_eq b Q))
  rw [he.fderiv]
  change tanh p.2.2 * q.2.1 + p.2.1 * (d_r (tanh p.2.2) * q.2.2) +
    (d_r (tanh p.2.2) * fderiv ℝ (normalizedValue b Q) p q +
      normalizedValue b Q p * (-2 * tanh p.2.2 * (d_r (tanh p.2.2) * q.2.2))) = _
  ring

theorem fderiv_stripH_w (hq : CoreValueSpec b V Q) (hp : p ∈ stripBox b) :
    fderiv ℝ (stripH b Q) p (1, 0, 0) =
      d_r (tanh p.2.2) * fderiv ℝ (normalizedValue b Q) p (1, 0, 0) := by
  simp [fderiv_stripH_apply hq hp]

theorem fderiv_stripH_k (hq : CoreValueSpec b V Q) (hp : p ∈ stripBox b) :
    fderiv ℝ (stripH b Q) p (0, 1, 0) =
      tanh p.2.2 + d_r (tanh p.2.2) * fderiv ℝ (normalizedValue b Q) p (0, 1, 0) := by
  simp [fderiv_stripH_apply hq hp]

theorem fderiv_stripH_u (hq : CoreValueSpec b V Q) (hp : p ∈ stripBox b) :
    fderiv ℝ (stripH b Q) p (0, 0, 1) =
      d_r (tanh p.2.2) * rowV p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p) := by
  simp [fderiv_stripH_apply hq hp, rowV, valueSlopes, add_comm]

theorem fderiv_signedStripCenter_identity (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) (q : StripPoint) :
    2 * fderiv ℝ (recoveredValue b Q) (signedStripCenter τ p)
      (-1 / (1 + p.1) ^ 2 * q.1, -τ * q.2.1, -(τ * d_r (tanh p.2.2)) / 2 * q.2.2) =
      fderiv ℝ (stripH b Q) p q + -τ * q.2.1 := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have ht := (hasDerivAt_stripT ((s_pos b).trans_le hp.1.1)).comp_hasFDerivAt p hi.fst
  have hk := hi.snd.fst.const_mul (-τ)
  have hz := (((hasDerivAt_tanh_d_r p.2.2).const_mul τ).const_sub 1).div_const 2
  have hc := ht.prodMk (hk.prodMk (hz.comp_hasFDerivAt p hi.snd.snd))
  change HasFDerivAt (signedStripCenter τ) _ p at hc
  have hf := (contDiff_recoveredValue hq).differentiable (by norm_num) (signedStripCenter τ p)
  have hL := (hf.hasFDerivAt.comp p hc).const_mul 2
  have hH := (contDiffAt_stripH hq hp).differentiableAt (by norm_num)
  have hR := hH.hasFDerivAt.fun_add hk
  have he : EqOn (fun x => 2 * recoveredValue b Q (signedStripCenter τ x))
      (fun x => stripH b Q x + -τ * x.2.1) (stripBox b) :=
    fun _ hx => two_mul_recoveredValue_signedStripCenter hq hb hx hτ
  have h := (uniqueDiffOn_stripBox hb p hp).eq hL.hasFDerivWithinAt
    (hR.hasFDerivWithinAt.congr' he hp)
  exact DFunLike.congr_fun h q

theorem two_mul_fderiv_signed_k (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    2 * fderiv ℝ (recoveredValue b Q) (signedStripCenter τ p) (0, 1, 0) =
      1 - τ * fderiv ℝ (stripH b Q) p (0, 1, 0) := by
  have h := fderiv_signedStripCenter_identity hq hb hp hτ (0, 1, 0)
  simp only [mul_zero, mul_one] at h
  rw [show ((0, -τ, 0) : Center) = -τ • ((0, 1, 0) : Center) by simp [Prod.smul_mk],
    map_smul, smul_eq_mul] at h
  rcases (abs_eq zero_le_one).mp hτ with rfl | rfl <;> linarith only [h]

theorem fderiv_signed_z (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    fderiv ℝ (recoveredValue b Q) (signedStripCenter τ p) (0, 0, 1) =
      -τ * rowV p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p) := by
  have h := fderiv_signedStripCenter_identity hq hb hp hτ (0, 0, 1)
  simp only [mul_zero, mul_one, add_zero, fderiv_stripH_u hq hp] at h
  rw [show ∀ a : ℝ, ((0, 0, a) : Center) = a • ((0, 0, 1) : Center) by
    intro a; simp [Prod.smul_mk], map_smul, smul_eq_mul] at h
  apply mul_left_cancel₀ (d_r_tanh_pos p.2.2).ne'
  rcases (abs_eq zero_le_one).mp hτ with rfl | rfl <;> linarith only [h]

theorem two_mul_w₀_fderiv_signed_t (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    2 * w₀ (stripT p.1) * fderiv ℝ (recoveredValue b Q) (signedStripCenter τ p) (1, 0, 0) =
      -(d_r (tanh p.2.2) * p.1 * fderiv ℝ (normalizedValue b Q) p (1, 0, 0)) := by
  have h := fderiv_signedStripCenter_identity hq hb hp hτ (1, 0, 0)
  simp only [mul_zero, mul_one, add_zero, fderiv_stripH_w hq hp] at h
  rw [show ∀ a : ℝ, ((a, 0, 0) : Center) = a • ((1, 0, 0) : Center) by
    intro a; simp [Prod.smul_mk], map_smul, smul_eq_mul] at h
  have hw := (s_pos b).trans_le hp.1.1
  have he : w₀ (stripT p.1) = p.1 / (1 + p.1) ^ 2 := by
    unfold w₀ stripT
    field_simp
    ring
  rw [he]
  linear_combination -p.1 * h

theorem one_sub_mul_fderiv_stripH_k (hq : CoreValueSpec b V Q) (hp : p ∈ stripBox b)
    (hτ : |τ| = 1) :
    1 - τ * fderiv ℝ (stripH b Q) p (0, 1, 0) =
      (1 - τ * tanh p.2.2) * rowG τ (tanh p.2.2) (valueSlopes (normalizedValue b Q) p) := by
  have hd (r : ℝ) : d_r r = (1 - τ * r) * (1 + τ * r) := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, ← sq_abs τ, hτ, one_pow, one_mul, d_r]
  rw [fderiv_stripH_k hq hp, hd]
  simp only [rowG, valueSlopes]
  ring

theorem fderiv_normalizedValue_w_nonpos (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) : fderiv ℝ (normalizedValue b Q) p (1, 0, 0) ≤ 0 := by
  have hc := signedStripCenter_mapsTo b abs_one hp
  have ht : stripT p.1 ∈ Ioo 0 1 := (centerBox_subset_Ioo b (contractLabel_mapsTo hb hc)).1
  have hw : 0 < w₀ (stripT p.1) := mul_pos ht.1 (sub_pos.mpr ht.2)
  apply nonpos_of_mul_nonpos_right _ (mul_pos (d_r_tanh_pos p.2.2) ((s_pos b).trans_le hp.1.1))
  rw [← neg_nonneg, ← two_mul_w₀_fderiv_signed_t hq hb hp abs_one]
  exact mul_nonneg (by positivity) (fderiv_recoveredValue_t_nonneg hq hb hc)

theorem abs_rowV_normalizedValue_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV : 3 / 2 ≤ V) (hp : p ∈ stripBox b) :
    |rowV p.2.1 (tanh p.2.2) (valueSlopes (normalizedValue b Q) p)| ≤ V := by
  have h := abs_fderiv_recoveredValue_z_le hq hb hV (signedStripCenter_mapsTo b abs_one hp)
  rwa [fderiv_signed_z hq hb hp abs_one, neg_one_mul, abs_neg] at h

theorem rowG_normalizedValue_nonneg (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ stripBox b) (hτ : |τ| = 1) :
    0 ≤ rowG τ (tanh p.2.2) (valueSlopes (normalizedValue b Q) p) := by
  have hc := signedStripCenter_mapsTo b hτ hp
  have hz : 0 < (1 - τ * tanh p.2.2) / 2 := recoveryBox_z_pos hc
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1 - τ * tanh p.2.2 by linarith only [hz])
  rw [← one_sub_mul_fderiv_stripH_k hq hp hτ, ← two_mul_fderiv_signed_k hq hb hp hτ]
  exact mul_nonneg zero_le_two (fderiv_recoveredValue_k_mem_Icc hq hb hc).1

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
