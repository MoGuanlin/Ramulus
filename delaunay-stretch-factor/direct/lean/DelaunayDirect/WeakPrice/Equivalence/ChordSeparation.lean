module

public import DelaunayDirect.WeakPrice.Equivalence.EqualSignDifferential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set AffineMap

variable {φ ψ θ e a b r s v : ℝ} {Y : ℂ}

def chordMark (φ a r : ℝ) : ℂ := Complex.exp (↑(-φ) * Complex.I) * Z a r

def chordHeight (φ a : ℝ) (Y : ℂ) : ℝ :=
  (Complex.exp (φ * Complex.I) * Y).re - cos a

def chordPosition (φ a : ℝ) (Y : ℂ) : ℝ :=
  (Complex.exp (φ * Complex.I) * Y).im / sin a

@[simp] theorem Z_re (a r : ℝ) : (Z a r).re = cos a := by
  rw [Z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

@[simp] theorem Z_im (a r : ℝ) : (Z a r).im = sin a * r := by
  rw [Z, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

@[simp] theorem chordMark_zero (a r : ℝ) : chordMark 0 a r = Z a r := by
  simp [chordMark]

theorem chordMark_eq_rotatedMark (e a r : ℝ) :
    chordMark (sin a - sin e) a r = rotatedMark e a (sin a * r) := rfl

theorem exp_mul_chordMark (ψ φ a r : ℝ) :
    Complex.exp (ψ * Complex.I) * chordMark φ a r =
      Complex.exp (↑(ψ - φ) * Complex.I) * Z a r := by
  rw [chordMark, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    ← sub_eq_add_neg]

@[simp] theorem exp_mul_chordMark_self (φ a r : ℝ) :
    Complex.exp (φ * Complex.I) * chordMark φ a r = Z a r := by
  simp [exp_mul_chordMark]

@[simp] theorem chordHeight_chordMark (φ a r : ℝ) :
    chordHeight φ a (chordMark φ a r) = 0 := by
  rw [chordHeight, exp_mul_chordMark_self, Z_re, sub_self]

theorem chordMark_chordPosition (ha : a ∈ Ioo 0 π) (h : chordHeight φ a Y = 0) :
    chordMark φ a (chordPosition φ a Y) = Y := by
  apply mul_left_cancel₀ (Complex.exp_ne_zero (φ * Complex.I))
  rw [exp_mul_chordMark_self]
  apply Complex.ext
  · rw [Z_re]
    exact (sub_eq_zero.mp h).symm
  · rw [Z_im, chordPosition, mul_div_cancel₀ _ (sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne']

theorem norm_chordMark_sq (φ a r : ℝ) :
    ‖chordMark φ a r‖ ^ 2 = cos a ^ 2 + sin a ^ 2 * r ^ 2 := by
  rw [chordMark, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm,
    Complex.normSq_apply, Z_re, Z_im, ← sq, ← sq, mul_pow]

theorem norm_chordMark_lt_one_iff (ha : a ∈ Ioo 0 π) :
    ‖chordMark φ a r‖ < 1 ↔ r ∈ Ioo (-1 : ℝ) 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_chordMark_sq, ← lt_sub_iff_add_lt',
    ← sin_sq, mul_lt_iff_lt_one_right (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi ha.1 ha.2)),
    sq_lt_one_iff_abs_lt_one, abs_lt, mem_Ioo]

theorem chordPosition_mem (ha : a ∈ Ioo 0 π) (h : chordHeight φ a Y = 0) (hY : ‖Y‖ < 1) :
    chordPosition φ a Y ∈ Ioo (-1 : ℝ) 1 := by
  rw [← norm_chordMark_lt_one_iff (φ := φ) ha, chordMark_chordPosition ha h]
  exact hY

theorem chordHeight_at_mark (ψ b φ e r : ℝ) :
    chordHeight ψ b (chordMark φ e r) =
      cos (ψ - φ) * cos e - sin (ψ - φ) * (sin e * r) - cos b := by
  rw [chordHeight, exp_mul_chordMark, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Z_re, Z_im]

private theorem height_split (hd : |ψ - φ| < π) (e b r : ℝ) :
    chordHeight ψ b (chordMark φ e r) = cos (e + |ψ - φ|) - cos b +
      sin e * sinc (ψ - φ) * (|ψ - φ| - (ψ - φ) * r) := by
  have h : sin (ψ - φ) = sinc (ψ - φ) * (ψ - φ) := by
    by_cases hz : ψ - φ = 0
    · simp [hz]
    rw [sinc_of_ne_zero hz, div_mul_cancel₀ _ hz]
  rw [chordHeight_at_mark, cos_add, cos_abs, ← abs_sin_eq_sin_abs_of_abs_le_pi hd.le,
    h, abs_mul, abs_of_pos (sinc_pos hd)]
  ring

theorem chordHeight_earlier (he : 0 < e) (hb : b < π) (hg : |ψ - φ| ≤ b - e)
    (hr : r ∈ Icc (-1 : ℝ) 1) :
    0 ≤ chordHeight ψ b (chordMark φ e r) ∧
      (chordHeight ψ b (chordMark φ e r) = 0 ↔ (ψ - φ) * r = b - e) := by
  have hd := hg.trans_lt ((sub_lt_self _ he).trans hb)
  have h₀ := add_nonneg he.le (abs_nonneg (ψ - φ))
  have h₁ := le_sub_iff_add_le'.mp hg
  have hc := sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi h₀ hb.le h₁)
  have hep := (sub_nonneg.mp ((abs_nonneg _).trans hg)).trans_lt hb
  have hp := mul_pos (sin_pos_of_pos_of_lt_pi he hep) (sinc_pos hd)
  have hu : (ψ - φ) * r ≤ |ψ - φ| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hr)
  have ht := mul_nonneg hp.le (sub_nonneg.mpr hu)
  rw [height_split hd]
  refine ⟨add_nonneg hc ht, ?_⟩
  rw [add_eq_zero_iff_of_nonneg hc ht, sub_eq_zero,
    injOn_cos.eq_iff ⟨h₀, h₁.trans hb.le⟩ ⟨h₀.trans h₁, hb.le⟩,
    mul_eq_zero, or_iff_right hp.ne', sub_eq_zero]
  constructor
  · rintro ⟨h₁', h₂'⟩
    linarith only [h₁', h₂']
  intro h
  constructor <;> linarith only [h, hu, hg]

theorem chordHeight_supplement (ψ φ e b s : ℝ) :
    chordHeight ψ (π - e) (chordMark φ (π - b) s) = -chordHeight φ e (chordMark ψ b s) := by
  rw [chordHeight_at_mark, chordHeight_at_mark, cos_pi_sub, cos_pi_sub, sin_pi_sub,
    ← neg_sub ψ φ, cos_neg, sin_neg]
  ring

theorem chordHeight_later (he : 0 < e) (hb : b < π) (hg : |ψ - φ| ≤ b - e)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    chordHeight φ e (chordMark ψ b s) ≤ 0 ∧
      (chordHeight φ e (chordMark ψ b s) = 0 ↔ (ψ - φ) * s = b - e) := by
  have hg' : |ψ - φ| ≤ (π - e) - (π - b) := by rwa [sub_sub_sub_cancel_left]
  simpa only [chordHeight_supplement, sub_sub_sub_cancel_left, neg_nonneg, neg_eq_zero] using
    chordHeight_earlier (sub_pos.mpr hb) (sub_lt_self π he) hg' hs

private theorem rotation_mul_lt (heb : e < b) (hg : |ψ - φ| ≤ b - e)
    (hr : r ∈ Ioo (-1 : ℝ) 1) : (ψ - φ) * r < b - e := by
  apply (le_abs_self _).trans_lt
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hg (abs_nonneg _)).trans_lt
    (mul_lt_of_lt_one_right (sub_pos.mpr heb) (abs_lt.mpr hr))

theorem chordHeight_earlier_pos (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : |ψ - φ| ≤ b - e) (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 < chordHeight ψ b (chordMark φ e r) := by
  obtain ⟨h, hzero⟩ := chordHeight_earlier he hb hg (Ioo_subset_Icc_self hr)
  exact h.lt_of_ne fun hz => (rotation_mul_lt heb hg hr).ne (hzero.mp hz.symm)

theorem chordHeight_later_neg (he : 0 < e) (heb : e < b) (hb : b < π)
    (hg : |ψ - φ| ≤ b - e) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    chordHeight φ e (chordMark ψ b s) < 0 := by
  obtain ⟨h, hzero⟩ := chordHeight_later he hb hg (Ioo_subset_Icc_self hs)
  exact h.lt_of_ne fun hz => (rotation_mul_lt heb hg hs).ne (hzero.mp hz)

theorem chordHeight_lineMap (θ a : ℝ) (X Y : ℂ) (v : ℝ) :
    chordHeight θ a (lineMap X Y v) =
      (1 - v) * chordHeight θ a X + v * chordHeight θ a Y := by
  simp only [chordHeight, lineMap_apply_module, mul_add, Algebra.mul_smul_comm,
    Complex.add_re, Complex.smul_re, smul_eq_mul]
  ring

theorem norm_lineMap_chordMark_lt_one (he : e ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) (hv : v ∈ Icc 0 1) :
    ‖lineMap (chordMark φ e r) (chordMark ψ b s) v‖ < 1 := by
  rw [← mem_ball_zero_iff]
  exact (convex_ball _ _).lineMap_mem
    (mem_ball_zero_iff.mpr ((norm_chordMark_lt_one_iff he).mpr hr))
    (mem_ball_zero_iff.mpr ((norm_chordMark_lt_one_iff hb).mpr hs)) hv

theorem exists_middle_chordMark (he : 0 < e) (hea : e < a) (hab : a < b) (hb : b < π)
    (h₁ : |θ - φ| ≤ a - e) (h₂ : |ψ - θ| ≤ b - a)
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∃ t ∈ Ioo (-1 : ℝ) 1,
      chordMark θ a t ∈ openSegment ℝ (chordMark φ e r) (chordMark ψ b s) := by
  let X := chordMark φ e r
  let Y := chordMark ψ b s
  have ha : a ∈ Ioo 0 π := ⟨he.trans hea, hab.trans hb⟩
  have hc : Continuous (fun v : ℝ => chordHeight θ a (lineMap X Y v)) := by
    simp_rw [chordHeight_lineMap]
    exact ((continuous_const.sub continuous_id').mul continuous_const).add
      (continuous_id'.mul continuous_const)
  have h : (0 : ℝ) ∈ Ioo (chordHeight θ a (lineMap X Y (1 : ℝ)))
      (chordHeight θ a (lineMap X Y (0 : ℝ))) := by
    rw [lineMap_apply_one, lineMap_apply_zero]
    exact ⟨chordHeight_later_neg ha.1 hab hb h₂ hs, chordHeight_earlier_pos he hea ha.2 h₁ hr⟩
  obtain ⟨v, hv, hz⟩ := intermediate_value_Ioo' zero_le_one hc.continuousOn h
  have hn := norm_lineMap_chordMark_lt_one ⟨he, hea.trans ha.2⟩ ⟨ha.1.trans hab, hb⟩
    hr hs φ ψ (Ioo_subset_Icc_self hv)
  refine ⟨chordPosition θ a (lineMap X Y v), chordPosition_mem ha hz hn, ?_⟩
  rw [chordMark_chordPosition ha hz]
  exact lineMap_mem_openSegment ℝ X Y hv

structure EqualSignSegment (e b : ℝ) where
  r : ℝ
  s : ℝ
  pos : 0 < e
  lt : e < b
  lt_pi : b < π
  left : r ∈ Ioo (-1 : ℝ) 1
  right : s ∈ Ioo (-1 : ℝ) 1

namespace EqualSignSegment

variable (p : EqualSignSegment e b)

def point (v : ℝ) : ℂ := lineMap (chordMark 0 e p.r) (chordMark (sin b - sin e) b p.s) v

def H (a v : ℝ) : ℝ := chordHeight (sin a - sin e) a (p.point v)

@[simp] theorem point_zero : p.point 0 = Z e p.r := by
  rw [point, lineMap_apply_zero, chordMark_zero]

@[simp] theorem point_one : p.point 1 = chordMark (sin b - sin e) b p.s :=
  lineMap_apply_one _ _

theorem markDistance_eq : markDistance (Δ 1 1 e b) e b p.r p.s = ‖p.point 0 - p.point 1‖ := by
  rw [point_zero, point_one, markDistance, Δ, one_mul, one_mul]
  rfl

theorem norm_point_lt_one (hv : v ∈ Icc 0 1) : ‖p.point v‖ < 1 :=
  norm_lineMap_chordMark_lt_one ⟨p.pos, p.lt.trans p.lt_pi⟩ ⟨p.pos.trans p.lt, p.lt_pi⟩
    p.left p.right _ _ hv

theorem H_affine (a v : ℝ) : p.H a v = (1 - v) * p.H a 0 + v * p.H a 1 := by
  simp only [H, point, lineMap_apply_zero, lineMap_apply_one, chordHeight_lineMap]

@[simp] theorem H_start : p.H e 0 = 0 := by
  rw [H, point, lineMap_apply_zero, sub_self, chordHeight_chordMark]

@[simp] theorem H_end : p.H b 1 = 0 := by
  rw [H, point_one, chordHeight_chordMark]

theorem H_zero_pos (ha : a ∈ Ioc e b) : 0 < p.H a 0 := by
  rw [H, point, lineMap_apply_zero]
  apply chordHeight_earlier_pos p.pos ha.1 (ha.2.trans_lt p.lt_pi) _ p.left
  rw [sub_zero]
  simpa only [abs_of_nonneg (sub_nonneg.mpr ha.1.le)] using abs_sin_sub_sin_le a e

theorem H_one_neg (ha : a ∈ Ico e b) : p.H a 1 < 0 := by
  rw [H, point_one]
  apply chordHeight_later_neg (p.pos.trans_le ha.1) ha.2 p.lt_pi _ p.right
  rw [sub_sub_sub_cancel_right]
  simpa only [abs_of_nonneg (sub_nonneg.mpr ha.2.le)] using abs_sin_sub_sin_le b a

theorem H_endpoints (ha : a ∈ Icc e b) :
    0 ≤ p.H a 0 ∧ p.H a 1 ≤ 0 ∧ p.H a 1 < p.H a 0 := by
  rcases ha.1.eq_or_lt with rfl | hl
  · have h := p.H_one_neg ⟨le_rfl, p.lt⟩
    rw [H_start]
    exact ⟨le_rfl, h.le, h⟩
  have h := p.H_zero_pos ⟨hl, ha.2⟩
  have h' : p.H a 1 ≤ 0 := by
    rcases ha.2.eq_or_lt with rfl | hu
    · exact p.H_end.le
    exact (p.H_one_neg ⟨hl.le, hu⟩).le
  exact ⟨h.le, h', h'.trans_lt h⟩

end EqualSignSegment

end DelaunayDirect.SaturatedPrice
