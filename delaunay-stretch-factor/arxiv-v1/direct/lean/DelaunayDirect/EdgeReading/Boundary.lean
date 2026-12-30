module

public import DelaunayDirect.EdgeReading.Reading
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

namespace DelaunayDirect.EdgeReading

open Real Set Filter
open scoped RealInnerProductSpace Topology

def direction (θ : ℝ) : Point := !₂[cos θ, sin θ]

def polar (r θ : ℝ) : Point := r • direction θ

def Z (θ : ℝ) : Point := polar (sin θ) θ

theorem inner_direction (θ φ : ℝ) : ⟪direction θ, direction φ⟫ = cos (θ - φ) := by
  simp [direction, PiLp.inner_apply, Fin.sum_univ_two, cos_sub, mul_comm]

theorem norm_direction (θ : ℝ) : ‖direction θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    inner_direction, sub_self, cos_zero, one_pow]

theorem norm_polar (r θ : ℝ) : ‖polar r θ‖ = |r| := by
  rw [polar, norm_smul, norm_direction, mul_one, Real.norm_eq_abs]

theorem dist_polar_sq (r θ s φ : ℝ) :
    dist (polar r θ) (polar s φ) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos (θ - φ) := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_polar, norm_polar, sq_abs, sq_abs,
    polar, polar, real_inner_smul_left, real_inner_smul_right, inner_direction]
  ring

theorem Z_sub_Z (θ φ : ℝ) : Z θ - Z φ = polar (sin (θ - φ)) (θ + φ) := by
  ext i
  fin_cases i
  · change sin θ * cos θ - sin φ * cos φ = sin (θ - φ) * cos (θ + φ)
    rw [sin_sub, cos_add]
    linear_combination sin φ * cos φ * sin_sq_add_cos_sq θ -
      sin θ * cos θ * sin_sq_add_cos_sq φ
  · change sin θ * sin θ - sin φ * sin φ = sin (θ - φ) * sin (θ + φ)
    rw [sin_sub, sin_add]
    linear_combination (sin φ) ^ 2 * sin_sq_add_cos_sq θ - (sin θ) ^ 2 * sin_sq_add_cos_sq φ

theorem dist_Z (θ φ : ℝ) : dist (Z θ) (Z φ) = |sin (θ - φ)| := by
  rw [dist_eq_norm, Z_sub_Z, norm_polar]

variable {θ φ : ℝ}

theorem dist_Z_of_le (hφ : 0 < φ) (h : φ ≤ θ) (hθ : θ < π) :
    dist (Z θ) (Z φ) = sin (θ - φ) := by
  rw [dist_Z, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h)
    ((sub_le_self θ hφ.le).trans hθ.le))]

theorem dist_zero_Z (hθ : θ ∈ Ioo 0 π) : dist 0 (Z θ) = sin θ := by
  rw [dist_zero_left, Z, norm_polar, abs_of_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]

theorem polar_mem_closedBall_iff {r : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 π) :
    polar r θ ∈ Metric.closedBall (polar (1 / 2) (π / 2)) (1 / 2) ↔ r ≤ sin θ := by
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num), dist_polar_sq,
    cos_sub, cos_pi_div_two, sin_pi_div_two, mul_zero, zero_add, mul_one]
  rcases hr.eq_or_lt with h | h
  · simp [← h, sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2]
  · refine Iff.trans ?_ (mul_le_mul_iff_right₀ h)
    constructor <;> intro he <;> linarith only [he]

section

variable {f g : ℝ → ℝ} {u v x : ℝ}

theorem hasDerivWithinAt_min_right (hf : HasDerivWithinAt f u (Ici x) x)
    (hg : HasDerivWithinAt g v (Ici x) x) :
    HasDerivWithinAt (fun y => min (f y) (g y))
      (if f x < g x then u else if g x < f x then v else min u v) (Ici x) x := by
  split_ifs with hfg hgf
  · apply hf.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [hf.continuousWithinAt.tendsto.eventually_lt
      hg.continuousWithinAt.tendsto hfg] with y hy using min_eq_left hy.le
  · apply hg.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [hg.continuousWithinAt.tendsto.eventually_lt
      hf.continuousWithinAt.tendsto hgf] with y hy using min_eq_right hy.le
  · have he : f x = g x := le_antisymm (le_of_not_gt hgf) (le_of_not_gt hfg)
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
      at hf hg ⊢
    apply (hf.min hg).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, slope_def_field, slope_def_field, he, min_self,
      min_div_div_right (sub_nonneg.mpr (mem_Ioi.mp hy).le), min_sub_sub_right]

private theorem exists_rightDeriv_min {s : Set ℝ}
    (hf : ∃ u ∈ s, HasDerivWithinAt f u (Ici x) x)
    (hg : ∃ v ∈ s, HasDerivWithinAt g v (Ici x) x) :
    ∃ w ∈ s, HasDerivWithinAt (fun y => min (f y) (g y)) w (Ici x) x := by
  obtain ⟨u, hu, hfu⟩ := hf
  obtain ⟨v, hv, hgv⟩ := hg
  refine ⟨_, ?_, hasDerivWithinAt_min_right hfu hgv⟩
  split_ifs
  · exact hu
  · exact hv
  · rcases min_choice u v with h | h <;> rwa [h]

end

structure NormalizedFace where
  α : ℝ
  γ : ℝ
  hB : ℝ
  hC : ℝ
  α_pos : 0 < α
  α_lt_γ : α < γ
  γ_lt_pi : γ < π
  ab : |hB| ≤ sin α
  ac : |hC| ≤ sin γ
  bc : |hB - hC| ≤ sin (γ - α)

namespace NormalizedFace

open EuclideanGeometry

variable (T : NormalizedFace)

theorem angle_mem : Icc T.α T.γ ⊆ Ioo 0 π := Icc_subset_Ioo T.α_pos T.γ_lt_pi

theorem sin_pos (hθ : θ ∈ Icc T.α T.γ) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi (T.angle_mem hθ).1 (T.angle_mem hθ).2

theorem gap_mem : T.γ - T.α ∈ Ioo 0 π :=
  ⟨sub_pos.mpr T.α_lt_γ, (sub_lt_self _ T.α_pos).trans T.γ_lt_pi⟩

theorem sin_gap_pos : 0 < sin (T.γ - T.α) :=
  sin_pos_of_pos_of_lt_pi T.gap_mem.1 T.gap_mem.2

def b (θ : ℝ) : ℝ :=
  min (sin θ) (min (T.hB + sin (θ - T.α)) (T.hC + sin (T.γ - θ)))

theorem b_eq_min_dist (hθ : θ ∈ Icc T.α T.γ) :
    T.b θ = min (dist 0 (Z θ))
      (min (T.hB + dist (Z θ) (Z T.α)) (T.hC + dist (Z θ) (Z T.γ))) := by
  obtain ⟨h₁, h₂⟩ := T.angle_mem hθ
  rw [b, dist_zero_Z (T.angle_mem hθ), dist_Z_of_le T.α_pos hθ.1 h₂,
    dist_comm (Z θ) (Z T.γ), dist_Z_of_le h₁ hθ.2 T.γ_lt_pi]

theorem b_first : T.b T.α = T.hB := by
  have h : T.hB ≤ T.hC + sin (T.γ - T.α) := by linarith only [(abs_le.mp T.bc).2]
  rw [b, sub_self, sin_zero, add_zero, min_eq_left h, min_eq_right (abs_le.mp T.ab).2]

theorem b_last : T.b T.γ = T.hC := by
  have h : T.hC ≤ T.hB + sin (T.γ - T.α) := by linarith only [(abs_le.mp T.bc).1]
  rw [b, sub_self, sin_zero, add_zero, min_eq_right h, min_eq_right (abs_le.mp T.ac).2]

theorem abs_b_le (hθ : θ ∈ Icc T.α T.γ) : |T.b θ| ≤ sin θ := by
  have lower {h : ℝ} {φ : ℝ} (hφ : φ ∈ Icc T.α T.γ) (hh : |h| ≤ sin φ) :
      -dist 0 (Z θ) ≤ h + dist (Z θ) (Z φ) := by
    rw [← dist_zero_Z (T.angle_mem hφ)] at hh
    linarith only [(abs_le.mp hh).1, dist_triangle 0 (Z θ) (Z φ)]
  rw [T.b_eq_min_dist hθ, ← dist_zero_Z (T.angle_mem hθ), abs_le]
  exact ⟨le_min (neg_le_self dist_nonneg)
    (le_min (lower (left_mem_Icc.mpr T.α_lt_γ.le) T.ab)
      (lower (right_mem_Icc.mpr T.α_lt_γ.le) T.ac)), min_le_left _ _⟩

theorem continuous_b : Continuous T.b := by
  unfold b
  fun_prop

theorem exists_rightDeriv_b (θ : ℝ) :
    ∃ w ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt T.b w (Ici θ) θ := by
  have hB : HasDerivAt (fun t => T.hB + sin (t - T.α)) (cos (θ - T.α)) θ := by
    simpa using (((hasDerivAt_id' θ).sub_const T.α).sin.const_add T.hB)
  have hC : HasDerivAt (fun t => T.hC + sin (T.γ - t)) (-cos (T.γ - θ)) θ := by
    simpa using (((hasDerivAt_id' θ).const_sub T.γ).sin.const_add T.hC)
  unfold b
  refine exists_rightDeriv_min ⟨_, abs_le.mp (abs_cos_le_one θ),
    (hasDerivAt_sin θ).hasDerivWithinAt⟩ (exists_rightDeriv_min
      ⟨_, abs_le.mp (abs_cos_le_one _), hB.hasDerivWithinAt⟩
      ⟨_, abs_le.mp ?_, hC.hasDerivWithinAt⟩)
  rw [abs_neg]
  exact abs_cos_le_one _

def sector : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc T.α T.γ ∧ p.1 ∈ Icc 0 (sin p.2)}

def radial (f : Profile) (r θ : ℝ) : ℝ := value f (sin θ) r 0 (T.b θ) θ

theorem radial_eq (f : Profile) (r θ : ℝ) :
    T.radial f r θ = sin θ * f θ (T.b θ / sin θ) (r / sin θ) := by
  rw [radial, value, sub_zero, zero_add]

theorem slope_le_one (hθ : θ ∈ Icc T.α T.γ) : |T.b θ / sin θ| ≤ 1 := by
  rw [abs_div, abs_of_pos (T.sin_pos hθ), div_le_one (T.sin_pos hθ)]
  exact T.abs_b_le hθ

theorem continuousOn_radial {f : Profile}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (Ioo 0 π ×ˢ Icc (-1) 1 ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ => T.radial f p.1 p.2) T.sector := by
  have hl : ContinuousOn (fun p : ℝ × ℝ => sin p.2) T.sector :=
    continuous_sin.comp_continuousOn continuousOn_snd
  have hn : ∀ p ∈ T.sector, sin p.2 ≠ 0 := fun _ hp => (T.sin_pos hp.1).ne'
  have hk := (T.continuous_b.comp_continuousOn continuousOn_snd).div hl hn
  have hz := continuousOn_fst.div hl hn
  simp only [radial_eq]
  refine hl.mul (hf.comp (continuousOn_snd.prodMk (hk.prodMk hz)) ?_)
  intro p hp
  exact ⟨T.angle_mem hp.1, abs_le.mp (T.slope_le_one hp.1),
    div_nonneg hp.2.1 (T.sin_pos hp.1).le, (div_le_one (T.sin_pos hp.1)).mpr hp.2.2⟩

end NormalizedFace

end DelaunayDirect.EdgeReading
