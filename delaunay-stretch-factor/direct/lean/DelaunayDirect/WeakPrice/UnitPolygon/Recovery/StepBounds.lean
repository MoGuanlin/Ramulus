module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.Kernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Function
open scoped Topology

variable {b : ℕ} {p : Center} {σ t k z y h A : ℝ}

theorem stepSize_pos (σ : ℝ) : 0 < stepSize σ := exp_pos _

theorem step_margins (hb : 32 ≤ b) (hσ : σ ∈ Icc (M b - 1) (2 * M b + 1)) :
    stepSize σ ≤ 1 / 10 ∧ stepSize σ * Y b < 1 / 10 ∧
    10 * (1 + Y b) * stepSize σ < η b := by
  have hY := zero_le_one.trans (one_le_Y b)
  have h₁ := (mul_le_mul_of_nonneg_left (log_margins hb hσ).2
    (show 0 ≤ (10 : ℝ) ^ 4 * (1 + Y b) by positivity)).trans_lt (step_scale_lt hb)
  have h₂ := stepSize_pos σ
  have h₃ := mul_nonneg hY h₂.le
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃, η_lt_s hb, s_le_one b]

theorem enlargedBox_subset_valueBox (hb : 32 ≤ b) (hp : p ∈ centerBox b) :
    enlargedBox b p ⊆ valueBox b := by
  rintro ⟨σ, t, k, z⟩ hx
  obtain ⟨⟨ht, ht'⟩, ⟨hk, hk'⟩, hz, hz'⟩ := box_margins hb hp hx
  refine ⟨Ioo_subset_Icc_self (log_margins hb hx.1).1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [s_pos b, η_pos b]

theorem hasDerivAt_φ (ht : t < 1) : HasDerivAt φ (2 / lam t) t := by
  have hn := (sub_pos.mpr ht).ne'
  have hg := (((hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_sub 1) hn).arctan).const_mul 2
  have he : φ =ᶠ[𝓝 t] (fun u => 2 * arctan (u / (1 - u))) := by
    filter_upwards [Iio_mem_nhds ht] with u hu using ite_eq_right (ne_of_lt hu)
  convert hg.congr_of_eventuallyEq he using 1
  rw [div_pow, one_add_div (pow_ne_zero 2 hn)]
  unfold lam
  field_simp
  ring

theorem two_mul_sub_le_φ_sub {u : ℝ} (ht : 0 ≤ t) (hu : u < 1) (htu : t < u) :
    2 * (u - t) ≤ φ u - φ t := by
  obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope φ (fun x => 2 / lam x) htu
    (fun x hx => (hasDerivAt_φ (hx.2.trans_lt hu)).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_φ (hx.2.trans hu))
  have hl : lam v ≤ 1 := by
    unfold lam
    nlinarith only [mul_nonneg (ht.trans hv.1.le) (sub_nonneg.mpr (hv.2.trans hu).le)]
  apply (le_div_iff₀ (sub_pos.mpr htu)).mp
  rw [← he, le_div_iff₀ (lam_pos v)]
  linarith

theorem tPlus_bounds (ht : t ∈ Ioo 0 1) (hh : stepSize σ < 1 - t) :
    tPlus σ t ∈ Ioo t 1 ∧ φ (tPlus σ t) = φ t + d (stepSize σ) t ∧
    |tPlus σ t - t| ≤ stepSize σ := by
  obtain ⟨hd, hd'⟩ := d_bounds ⟨stepSize_pos σ, by linarith only [hh, ht.1]⟩ ht
  have hπ : φ t + d (stepSize σ) t < π := by
    have hl := two_mul_le_φ (show 1 - t ∈ Ioo 0 1 from
      ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩)
    rw [φ_one_sub ht] at hl
    linarith
  have ht₀ := Ioo_subset_Icc_self ht
  obtain ⟨hu, he⟩ : tPlus σ t ∈ Icc 0 1 ∧ φ (tPlus σ t) = φ t + d (stepSize σ) t :=
    tInv_spec ⟨add_nonneg (φ_mem_Icc ht₀).1 hd.le, hπ.le⟩
  have htu := (strictMonoOn_φ.lt_iff_lt ht₀ hu).mp (by rw [he]; exact lt_add_of_pos_right _ hd)
  have hu₁ : tPlus σ t < 1 :=
    (strictMonoOn_φ.lt_iff_lt hu (right_mem_Icc.mpr zero_le_one)).mp (by rwa [he, φ_one])
  refine ⟨⟨htu, hu₁⟩, he, ?_⟩
  rw [abs_of_pos (sub_pos.mpr htu)]
  linarith only [two_mul_sub_le_φ_sub ht.1.le hu₁ htu, he, hd']

theorem step_factor_bounds {c : ℝ} (hh : h ∈ Icc 0 (1 / 10)) (hc : |c| ≤ 1) (t : ℝ) :
    |cos (d h t) + c * h - 1| ≤ 2 * h ∧ 1 / 2 ≤ cos (d h t) + c * h := by
  have hs : |h * ℓ t| ≤ h := by
    rw [abs_mul, abs_of_nonneg hh.1, ← sin_φ]
    exact mul_le_of_le_one_right hh.1 (abs_sin_le_one _)
  have hl : 1 - h ≤ cos (d h t) := by
    rw [d, cos_arcsin]
    apply le_sqrt_of_sq_le
    have hsq : (h * ℓ t) ^ 2 ≤ h ^ 2 := by rwa [sq_le_sq, abs_of_nonneg hh.1]
    nlinarith only [hsq, mul_le_of_le_one_right hh.1 (show h ≤ 1 by linarith [hh.2])]
  have ha : |c * h| ≤ h := by
    rw [abs_mul, abs_of_nonneg hh.1]
    exact mul_le_of_le_one_left hh.1 hc
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith only [hl, ha₁, ha₂, hh.1, hh.2, cos_le_one (d h t)]

theorem Aplus_bounds (hh : stepSize σ ≤ 1 / 10) (t : ℝ) :
    |Aplus σ t - 1| ≤ 2 * stepSize σ ∧ 1 / 2 ≤ Aplus σ t :=
  step_factor_bounds ⟨(stepSize_pos σ).le, hh⟩ (by rw [← cos_φ]; exact abs_cos_le_one _) t

theorem Aplus_pos (hh : stepSize σ ≤ 1 / 10) (t : ℝ) : 0 < Aplus σ t :=
  lt_of_lt_of_le (by norm_num) (Aplus_bounds hh t).2

theorem log_step_bound (hh : 0 ≤ h) (ha : |A - 1| ≤ 2 * h) (hA : 1 / 2 ≤ A) :
    |log A| ≤ 4 * h := by
  have hpos : 0 < A := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  have hi : A⁻¹ ≤ 1 + 4 * h := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith only [hl, mul_le_mul_of_nonneg_left hA hh]
  exact abs_le.mpr ⟨by linarith only [hi, one_sub_inv_le_log_of_pos hpos],
    by linarith only [hu, hh, log_le_sub_one_of_pos hpos]⟩

theorem affine_step_bound {x u : ℝ} (hh : 0 ≤ h) (ha : |A - 1| ≤ 2 * h)
    (hA : 1 / 2 ≤ A) (hx : |x| ≤ 1) (hu : |u| ≤ Y b) :
    |(x + u * h) / A - x| ≤ 10 * (1 + Y b) * h := by
  have hpos : 0 < A := by linarith
  have hY := zero_le_one.trans (one_le_Y b)
  rw [div_sub' hpos.ne', show x + u * h - A * x = u * h - (A - 1) * x by ring,
    abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    _ ≤ |u * h| + |(A - 1) * x| := abs_sub _ _
    _ ≤ Y b * h + 2 * h := by
      rw [abs_mul, abs_mul, abs_of_nonneg hh]
      exact add_le_add (mul_le_mul_of_nonneg_right hu hh)
        ((mul_le_of_le_one_right (abs_nonneg _) hx).trans ha)
    _ ≤ 10 * (1 + Y b) * h * (1 / 2) := by linarith only [hh, mul_nonneg hY hh]
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)

theorem step_angle_margins (hb : 32 ≤ b) (hp : p ∈ centerBox b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) :
    t ∈ Icc (s b / 4) (1 - s b / 4) ∧ stepSize σ < t ∧ stepSize σ < 1 - t := by
  obtain ⟨hl, hu⟩ := (box_margins hb hp hx).1
  have hh := (step_margins hb hx.1).2.2
  have hY := mul_le_mul_of_nonneg_right (one_le_Y b) (stepSize_pos σ).le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith only [hl, hu, hh, hY, η_lt_s hb, s_pos b]

theorem Φ_displacement (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) :
    ‖Φ y σ t k z - (σ, t, k, z)‖ ≤ 10 * (1 + Y b) * stepSize σ := by
  have hh := stepSize_pos σ
  have h₄ : 4 * stepSize σ ≤ 10 * (1 + Y b) * stepSize σ :=
    mul_le_mul_of_nonneg_right (by linarith only [one_le_Y b]) hh.le
  obtain ⟨ha, hA⟩ := Aplus_bounds (step_margins hb hx.1).1 t
  obtain ⟨_, hl, hu⟩ := step_angle_margins hb hp hx
  have ht : t ∈ Ioo 0 1 := ⟨hh.trans hl, by linarith only [hh, hu]⟩
  obtain ⟨_, _, hk, hz⟩ := enlargedBox_subset_valueBox hb hp hx
  have hk' : |k| ≤ 1 := abs_le.mpr hk
  have hz' : |z| ≤ 1 := (abs_of_nonneg hz.1).trans_le hz.2
  simp only [Φ, norm_prod_le_iff, Prod.fst_sub, Prod.snd_sub, norm_eq_abs, add_sub_cancel_left]
  refine ⟨(log_step_bound hh.le ha hA).trans h₄,
    (tPlus_bounds ht hu).2.2.trans (by linarith only [hh, h₄]), ?_,
    affine_step_bound hh.le ha hA hz' hy⟩
  simpa only [one_mul] using affine_step_bound hh.le ha hA hk'
    (show |(1 : ℝ)| ≤ Y b by rw [abs_one]; exact one_le_Y b)

theorem Φ_displacement_lt_η (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) :
    ‖Φ y σ t k z - (σ, t, k, z)‖ < η b :=
  (Φ_displacement hb hp hy hx).trans_lt (step_margins hb hx.1).2.2

theorem mem_enlargedBox_of_norm_sub_lt (hb : 32 ≤ b) {x x' : State}
    (hx : x ∈ testBox b p) (hd : ‖x' - x‖ < η b) : x' ∈ enlargedBox b p := by
  simp only [Prod.norm_def, max_lt_iff, Prod.fst_sub, Prod.snd_sub, norm_eq_abs] at hd
  have shift {u v c : ℝ} (hu : u ∈ Icc (c - η b) (c + η b)) (hv : |v - u| < η b) :
      v ∈ Icc (c - 2 * η b) (c + 2 * η b) := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hv
    constructor <;> linarith only [hu.1, hu.2, hl, hr]
  refine ⟨⟨?_, ?_⟩, shift hx.2.1 hd.2.1, shift hx.2.2.1 hd.2.2.1, shift hx.2.2.2 hd.2.2.2⟩
  all_goals
    obtain ⟨hl, hr⟩ := abs_lt.mp hd.1
    linarith only [hx.1.1, hx.1.2, hl, hr, η_lt_s hb, s_le_one b]

def forwardStep (y : ℝ) (x : State) : State := Φ y x.1 x.2.1 x.2.2.1 x.2.2.2

theorem exp_forwardStep (y : ℝ) (x : State) (hA : 0 < Aplus x.1 x.2.1) :
    exp (forwardStep y x).1 = exp x.1 * Aplus x.1 x.2.1 := by
  simp only [forwardStep, Φ, exp_add, exp_log hA]

theorem forwardStep_mapsTo (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) :
    MapsTo (forwardStep y) (testBox b p) (enlargedBox b p) := by
  rintro ⟨σ, t, k, z⟩ hx
  exact mem_enlargedBox_of_norm_sub_lt hb hx
    (Φ_displacement_lt_η hb hp hy (testBox_subset_enlargedBox hx))

theorem Φ_feasible (hb : 32 ≤ b) (hp : p ∈ centerBox b) (hy : |y| ≤ Y b)
    (hx : (σ, t, k, z) ∈ enlargedBox b p) :
    |exp σ * k + 1| ≤ exp σ * Aplus σ t ∧
    exp σ * z + y ∈ Ioo 0 (exp σ * Aplus σ t) := by
  obtain ⟨_, hk, hz⟩ := box_margins hb hp hx
  have hd := Φ_displacement_lt_η hb hp hy hx
  simp only [Φ, Prod.norm_def, max_lt_iff, Prod.fst_sub, Prod.snd_sub, norm_eq_abs] at hd
  have hA := Aplus_pos (step_margins hb hx.1).1 t
  have hk' : |(k + stepSize σ) / Aplus σ t| ≤ 1 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hd.2.2.1
    exact abs_le.mpr ⟨by linarith only [hl, hk.1, η_pos b], by linarith only [hu, hk.2, η_pos b]⟩
  have hz' : (z + y * stepSize σ) / Aplus σ t ∈ Ioo 0 1 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hd.2.2.2
    exact ⟨by linarith only [hl, hz.1, η_pos b], by linarith only [hu, hz.2, η_pos b]⟩
  have he : exp σ * stepSize σ = 1 := by rw [stepSize, exp_neg, mul_inv_cancel₀ (exp_pos _).ne']
  constructor
  · rw [abs_div, abs_of_pos hA, div_le_one hA] at hk'
    rw [← he, ← mul_add, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left hk' (exp_pos _).le
  · rw [show exp σ * z + y = exp σ * (z + y * stepSize σ) by
      rw [mul_add, mul_left_comm (exp σ) y, he, mul_one]]
    exact ⟨mul_pos (exp_pos _) ((div_pos_iff_of_pos_right hA).mp hz'.1),
      mul_lt_mul_of_pos_left ((div_lt_one hA).mp hz'.2) (exp_pos _)⟩

variable {V : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ}

theorem one_triangle_on_enlargedBox (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) (hx : (σ, t, k, z) ∈ enlargedBox b p) :
    (stepSize σ)⁻¹ * (Aplus σ t * valueAt Q (Φ y σ t k z) - Q σ t k z) ≤
      V * travelBound y σ t z + 4 * exp σ / H₀ b := by
  obtain ⟨_, _, hk, hz⟩ := enlargedBox_subset_valueBox hb hp hx
  obtain ⟨hlabel, hradius⟩ := Φ_feasible hb hp hy hx
  exact hq.one_triangle hx.1 (step_angle_margins hb hp hx).1 hk hz hy hlabel hradius

theorem one_triangle_on_support (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) {x : State} (hx : x ∈ support (Ψ b p)) :
    (stepSize x.1)⁻¹ * (Aplus x.1 x.2.1 * valueAt Q (forwardStep y x) - valueAt Q x) ≤
      V * travelBound y x.1 x.2.1 x.2.2.2 + 4 * exp x.1 / H₀ b :=
  one_triangle_on_enlargedBox hq hb hp hy (testBox_subset_enlargedBox (Ψ_support hx))

theorem weighted_one_triangle (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hp : p ∈ centerBox b) (hy : |y| ≤ Y b) (x : State) :
    (exp (forwardStep y x).1 * valueAt Q (forwardStep y x) - exp x.1 * valueAt Q x) * Ψ b p x ≤
      (V * travelBound y x.1 x.2.1 x.2.2.2 + 4 * exp x.1 / H₀ b) * Ψ b p x := by
  by_cases hΨ : Ψ b p x = 0
  · simp only [hΨ, mul_zero, le_refl]
  have hx : x ∈ support (Ψ b p) := hΨ
  have hσ := (testBox_subset_enlargedBox (Ψ_support hx)).1
  have hA := Aplus_pos (step_margins hb hσ).1 x.2.1
  have h := one_triangle_on_support hq hb hp hy hx
  rw [stepSize, exp_neg, inv_inv, mul_sub, ← mul_assoc, ← exp_forwardStep y x hA] at h
  exact mul_le_mul_of_nonneg_right h (Ψ_nonneg b p x)

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
