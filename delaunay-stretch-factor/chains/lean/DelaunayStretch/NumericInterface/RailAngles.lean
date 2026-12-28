module

public import DelaunayStretch.NumericInterface.RailFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set

namespace Calibration

def railShortAngle (θ z : ℝ) : ℝ := arcsin z + θ

def railLongAngle (θ z : ℝ) : ℝ := arcsin z - θ

theorem railShortAngle_sub (θ x y : ℝ) :
    railShortAngle θ x - railShortAngle θ y = arcsin x - arcsin y :=
  add_sub_add_right_eq_sub _ _ _

theorem railLongAngle_sub (θ x y : ℝ) :
    railLongAngle θ x - railLongAngle θ y = arcsin x - arcsin y :=
  sub_sub_sub_cancel_right _ _ _

def freezeDelta (n : ℕ) (w : ℝ) : ℝ := (1 / 10 ^ 12) * w / (n + 1)

variable {w h r H ρ x y : ℝ} {n : ℕ}

theorem freezeDelta_pos (n : ℕ) (hw : 0 < w) : 0 < freezeDelta n w := by
  unfold freezeDelta
  positivity

theorem freezeDelta_le (n : ℕ) (hw : 0 ≤ w) : freezeDelta n w ≤ (1 / 10 ^ 12) * w :=
  div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))

theorem freezeDelta_sq_le (n : ℕ) (hw : w ∈ Icc (0 : ℝ) 1) :
    freezeDelta n w ^ 2 ≤ (1 / 10 ^ 24) * w := by
  have hδ : 0 ≤ freezeDelta n w := by
    have := hw.1
    unfold freezeDelta
    positivity
  calc
    _ ≤ ((1 / 10 ^ 12) * w) ^ 2 := pow_le_pow_left₀ hδ (freezeDelta_le n hw.1) 2
    _ = (1 / 10 ^ 24) * w ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hw.1, hw.2]) (by norm_num)

theorem frozen_control_error (hw : 0 < w) (hρ : w ≤ ρ) (hr : 0 < r)
    (hz : h / r ∈ Icc (0 : ℝ) 0.9)
    (hH : |H - h| ≤ 12 * freezeDelta n w ^ 2) (hR : |ρ - r| ≤ 12 * freezeDelta n w) :
    |H / ρ - h / r| ≤ (12 * freezeDelta n w ^ 2 + 0.9 * 12 * freezeDelta n w) / w := by
  have hp := hw.trans_le hρ
  have he : (H / ρ - h / r) * ρ = (H - h) - h / r * (ρ - r) := by
    rw [sub_mul, div_mul_cancel₀ _ hp.ne', mul_sub, div_mul_cancel₀ _ hr.ne']
    ring
  apply (le_div_iff₀ hw).mpr
  calc
    _ ≤ |H / ρ - h / r| * ρ := mul_le_mul_of_nonneg_left hρ (abs_nonneg _)
    _ = |(H - h) - h / r * (ρ - r)| := by rw [← he, abs_mul, abs_of_pos hp]
    _ ≤ |H - h| + |h / r * (ρ - r)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hz.1, mul_assoc]
      exact add_le_add hH (mul_le_mul hz.2 hR (abs_nonneg _) (by norm_num))

theorem normalized_control_bound (n : ℕ) (hw : w ∈ Ioc (0 : ℝ) 1) :
    (12 * freezeDelta n w ^ 2 + 0.9 * 12 * freezeDelta n w) / w ≤
      12 * (1 / 10 ^ 24) + 0.9 * 12 * (1 / 10 ^ 12) := by
  rw [div_le_iff₀ hw.1, add_mul, mul_assoc 12, mul_assoc (0.9 * 12)]
  exact add_le_add (mul_le_mul_of_nonneg_left (freezeDelta_sq_le n (Ioc_subset_Icc_self hw))
    (by norm_num)) (mul_le_mul_of_nonneg_left (freezeDelta_le n hw.1.le) (by norm_num))

theorem arcsin_rate_mem (hx : x ∈ Icc (0 : ℝ) 0.9) : 1 / d x ∈ Ioo (0 : ℝ) 3 := by
  have h : 1 / 3 < d x :=
    lt_sqrt_of_sq_lt (by linarith [pow_le_pow_left₀ hx.1 hx.2 2])
  have hp : 0 < d x := lt_trans (by norm_num) h
  exact ⟨one_div_pos.mpr hp, (div_lt_iff₀ hp).mpr (by linarith)⟩

theorem abs_arcsin_sub_le (hx : x ∈ Icc (0 : ℝ) 0.9) (hy : y ∈ Icc (0 : ℝ) 0.9) :
    |arcsin x - arcsin y| ≤ 3 * |x - y| := by
  have hd (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 0.9) : DifferentiableAt ℝ arcsin z :=
    (hasDerivAt_arcsin (neg_one_lt_zero.trans_le hz.1).ne'
      (hz.2.trans_lt (by norm_num : (0.9 : ℝ) < 1)).ne).differentiableAt
  have hb (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 0.9) : ‖deriv arcsin z‖ ≤ 3 := by
    rw [deriv_arcsin, Real.norm_eq_abs]
    change |1 / d z| ≤ 3
    rw [abs_of_pos (arcsin_rate_mem hz).1]
    exact (arcsin_rate_mem hz).2.le
  simpa only [Real.norm_eq_abs] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hd hb hy hx

theorem arcsin_error_of_control_error (hw : w ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 0.9) (hy : y ∈ Icc (0 : ℝ) 0.9)
    (he : |x - y| ≤ (12 * freezeDelta n w ^ 2 + 0.9 * 12 * freezeDelta n w) / w) :
    |arcsin x - arcsin y| < 0.001 := by
  calc
    _ ≤ 3 * |x - y| := abs_arcsin_sub_le hx hy
    _ ≤ 3 * (12 * (1 / 10 ^ 24) + 0.9 * 12 * (1 / 10 ^ 12)) :=
      mul_le_mul_of_nonneg_left (he.trans (normalized_control_bound n hw)) (by norm_num)
    _ < _ := by norm_num

end Calibration

namespace LowerNumericCertificate
open Calibration

variable {R : ODERootData} (C : LowerNumericCertificate R)
  {a b l u θ z : ℝ}
include C

theorem strictAntiOn_sigma : StrictAntiOn R.sigma (Icc (-R.D) R.p) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x hx => (R.ode x hx).2.2.continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [(R.ode x (interior_subset hx)).2.2.deriv]
  exact (C.rail_G_check x (interior_subset hx)).2

theorem rail_control_lt (hθ : θ ∈ Icc (-R.D) R.p) : R.sigma θ < 0.89 := by
  have h := C.strictAntiOn_sigma.antitoneOn (left_mem_Icc.mpr R.neg_D_le_p) hθ hθ.1
  rw [R.initial] at h
  exact h.trans_lt (by linarith only [(abs_le.mp R.box.2.1).2])

theorem strictAntiOn_railLongAngle :
    StrictAntiOn (fun θ => railLongAngle θ (R.sigma θ)) (Icc (-R.D) R.p) := by
  intro a ha b hb hab
  exact sub_lt_sub (arcsin_lt_arcsin (neg_one_lt_zero.trans (R.ode b hb).1.1).le
    (C.strictAntiOn_sigma ha hb hab) (R.ode a ha).1.2.le) hab

theorem strictAntiOn_railRadius (hl : l ∈ Icc (-R.D) R.p) (hu : 0 < u) :
    StrictAntiOn (railRadius R.sigma l u) (Icc (-R.D) R.p) := by
  have hd {x : ℝ} (hx : x ∈ Icc (-R.D) R.p) := hasDerivWithinAt_railRadius R.ode hl u hx
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x hx => (hd hx).continuousWithinAt) ?_
  intro x hx
  have h := interior_subset hx
  rw [((hd h).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
  have hg : 0 < 1 + G R.U_star x (R.sigma x) := by linarith only [(C.rail_G_check x h).1]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (railWidth_pos R.sigma l x hu)) hg)
    (pow_pos (R.ode x h).1.1 _)

theorem frozen_radius_between (hl : l ∈ Icc (-R.D) R.p) (hu : 0 < u)
    (ha : a ∈ Icc (-R.D) R.p) (hb : b ∈ Icc (-R.D) R.p) (hab : a < b) :
    (railWidth R.sigma l u a - railWidth R.sigma l u b) / (b - a) ∈
      Ioo (railRadius R.sigma l u b) (railRadius R.sigma l u a) := by
  have hs : Icc a b ⊆ Icc (-R.D) R.p := Icc_subset_Icc ha.1 hb.2
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => -railWidth R.sigma l u t) (railRadius R.sigma l u x) x := by
    have hw := hasDerivWithinAt_railWidth R.ode hl u (hs (Ioo_subset_Icc_self hx))
    have h := hw.hasDerivAt (Icc_mem_nhds (ha.1.trans_lt hx.1) (hx.2.trans_le hb.2))
    exact h.neg.congr_deriv (by rw [neg_div, neg_neg, railRadius])
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun t => -railWidth R.sigma l u t)
    (railRadius R.sigma l u) hab ((continuousOn_railWidth R.ode hl u).mono hs).neg hd
  rw [neg_sub_neg] at he
  rw [← he]
  have hx' := hs (Ioo_subset_Icc_self hx)
  have hr := C.strictAntiOn_railRadius hl hu
  exact ⟨hr hx' hb hx.2, hr ha hx' hx.1⟩

section Frozen

variable {n : ℕ} {w h ρ : ℝ} (hθ : θ ∈ Icc (-R.D) R.p)
  (hu : 0 < u) (hw : w ∈ Ioc (0 : ℝ) 1) (hρ : w ≤ ρ) (hh : 0 < h)
  (hwidth : |h - railWidth R.sigma l u θ| ≤ 12 * freezeDelta n w ^ 2)
  (hr : |ρ - railRadius R.sigma l u θ| ≤ 12 * freezeDelta n w)
include hθ hu hw hρ hh hwidth hr

theorem frozen_rail_control :
    h / ρ ∈ Ioo (0 : ℝ) 0.9 ∧
    |h / ρ - R.sigma θ| ≤ (12 * freezeDelta n w ^ 2 + 0.9 * 12 * freezeDelta n w) / w := by
  have hs := Ioo_subset_Icc_self (C.rail_control_check θ hθ)
  have hp := (railWidth_pos R.sigma l θ hu).trans (railWidth_lt_radius R.ode l hu hθ)
  have href : railWidth R.sigma l u θ / railRadius R.sigma l u θ ∈ Icc (0 : ℝ) 0.9 := by
    rw [railWidth_div_radius R.sigma l θ hu]
    exact hs
  have he := frozen_control_error hw.1 hρ hp href hwidth hr
  rw [railWidth_div_radius R.sigma l θ hu] at he
  refine ⟨⟨div_pos hh (hw.1.trans_le hρ), ?_⟩, he⟩
  linarith only [C.rail_control_lt hθ, (abs_le.mp (he.trans (normalized_control_bound n hw))).2]

theorem frozen_angle_error : |arcsin (h / ρ) - arcsin (R.sigma θ)| < 0.001 := by
  obtain ⟨hz, he⟩ := C.frozen_rail_control hθ hu hw hρ hh hwidth hr
  exact arcsin_error_of_control_error hw (Ioo_subset_Icc_self hz)
    (Ioo_subset_Icc_self (C.rail_control_check θ hθ)) he

end Frozen

theorem initial_angles (hθ : θ ∈ Icc (-R.D) R.p)
    (he : |arcsin z - arcsin (R.sigma θ)| ≤ 0.001) :
    railShortAngle θ z ∈ Ioo (0.27 : ℝ) 0.34 ∧ railLongAngle θ z ∈ Ioo (0.87 : ℝ) 1.82 := by
  rw [sub_eq_iff_eq_add'.mp (railShortAngle_sub θ z (R.sigma θ)),
    sub_eq_iff_eq_add'.mp (railLongAngle_sub θ z (R.sigma θ))]
  exact C.initial_angle_check θ hθ _ (abs_le.mp he)

theorem repeat_angles (hθ : θ ∈ Icc R.q R.p)
    (he : |arcsin z - arcsin (R.sigma θ)| ≤ 0.001) :
    railShortAngle θ z ∈ Ioo (0.27 : ℝ) 0.34 ∧ railLongAngle θ z ∈ Ioo (0.87 : ℝ) 1.10 := by
  rw [sub_eq_iff_eq_add'.mp (railShortAngle_sub θ z (R.sigma θ)),
    sub_eq_iff_eq_add'.mp (railLongAngle_sub θ z (R.sigma θ))]
  exact C.repeat_angle_check θ hθ _ (abs_le.mp he)

theorem frozen_long_comparison {x y : ℝ} (ha : a ∈ Icc (-R.D) R.p) (hb : b ∈ Icc (-R.D) R.p)
    (hab : a ≤ b) (hx : |arcsin x - arcsin (R.sigma a)| ≤ 0.001)
    (hy : |arcsin y - arcsin (R.sigma b)| ≤ 0.001) :
    railLongAngle b y ≤ railLongAngle a x + 0.002 := by
  rw [← railLongAngle_sub a] at hx
  rw [← railLongAngle_sub b] at hy
  have h : railLongAngle b (R.sigma b) ≤ railLongAngle a (R.sigma a) :=
    C.strictAntiOn_railLongAngle.antitoneOn ha hb hab
  linarith only [h, (abs_le.mp hx).1, (abs_le.mp hy).2]

theorem long_angles_at_level {x : ℝ} (ha : a ∈ Icc (-R.D) R.p)
    (hx : |arcsin x - arcsin (R.sigma a)| ≤ 0.001) (hlevel : railLongAngle a x = 1.08)
    (hθ : θ ∈ Icc (-R.D) R.p) (hz : |arcsin z - arcsin (R.sigma θ)| ≤ 0.001) :
    (θ ≤ a → 1.06 < railLongAngle θ z) ∧ (a ≤ θ → railLongAngle θ z < 1.10) := by
  constructor
  · intro h
    linarith only [hlevel, C.frozen_long_comparison hθ ha h hz hx]
  · intro h
    linarith only [hlevel, C.frozen_long_comparison ha hθ h hx hz]

end LowerNumericCertificate
end DelaunayStretch
