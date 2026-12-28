module

public import DelaunayDirect.WeakPrice.Equivalence.LocalComparison
import Mathlib.Algebra.Ring.Identities
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set MeasureTheory

variable {V B u Y a r : ℝ} {w : ℝ → ℝ → ℝ}

theorem Candidate.lipschitzOnWith_position (hw : Candidate V w) (ha : a ∈ Ioo 0 π) :
    LipschitzOnWith V.toNNReal (w a) (Icc (-1) 1) := by
  apply LipschitzOnWith.of_dist_le'
  intro r hr s hs
  simpa only [Real.dist_eq] using hw.abs_sub_le ha hr hs

theorem Candidate.abs_deriv_position_le (hw : Candidate V w) (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) : |deriv (w a) r| ≤ V := by
  have h := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2)
    (hw.lipschitzOnWith_position ha)
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal V (zero_le_one.trans hw.1.1)] using h

theorem Candidate.position_radicand_nonneg (hw : Candidate V w) (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) : 0 ≤ V ^ 2 - deriv (w a) r ^ 2 :=
  sub_nonneg.mpr (sq_le_sq.mpr ((hw.abs_deriv_position_le ha hr).trans (le_abs_self V)))

def normalSpeed (a r : ℝ) : ℝ := sin a * (1 - cos a * r)

theorem normalSpeed_pos (ha : a ∈ Ioo 0 π) (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 < normalSpeed a r := by
  refine mul_pos (sin_pos_of_pos_of_lt_pi ha.1 ha.2) (sub_pos.mpr ?_)
  apply (le_abs_self _).trans_lt
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg r) (abs_cos_le_one a)).trans_lt (abs_lt.mpr hr)

theorem mul_sqrt_le_direction (hu : |u| ≤ V) (B t : ℝ) :
    B * √(V ^ 2 - u ^ 2) ≤ t * u + V * √(B ^ 2 + t ^ 2) := by
  have hV := (abs_nonneg u).trans hu
  have hs := sub_nonneg.mpr (sq_le_sq.mpr (hu.trans (le_abs_self V)))
  rw [← sub_le_iff_le_add']
  calc
    _ ≤ √((B ^ 2 + t ^ 2) * (√(V ^ 2 - u ^ 2) ^ 2 + u ^ 2)) := by
      apply le_sqrt_of_sq_le
      rw [sq_add_sq_mul_sq_add_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by
      rw [sq_sqrt hs, sub_add_cancel, sqrt_mul' _ (sq_nonneg V), sqrt_sq hV, mul_comm]

private theorem scale_direction (h : ∀ t : ℝ, Y ≤ t * u + V * √(B ^ 2 + t ^ 2))
    {d : ℝ} (hd : 0 < d) (s : ℝ) :
    d * Y ≤ s * u + V * √((d * B) ^ 2 + s ^ 2) := by
  have he : (d * B) ^ 2 + s ^ 2 = d ^ 2 * (B ^ 2 + (s / d) ^ 2) := by
    rw [mul_add, ← mul_pow, ← mul_pow, mul_div_cancel₀ _ hd.ne']
  rw [he, sqrt_mul (sq_nonneg _), sqrt_sq hd.le]
  have ht := mul_le_mul_of_nonneg_left (h (s / d)) hd.le
  rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd.ne', mul_left_comm d V] at ht

theorem le_mul_sqrt_iff_forall (hB : 0 < B) (hu : |u| ≤ V) :
    Y ≤ B * √(V ^ 2 - u ^ 2) ↔ ∀ t : ℝ, Y ≤ t * u + V * √(B ^ 2 + t ^ 2) := by
  refine ⟨fun h t => h.trans (mul_sqrt_le_direction hu B t), ?_⟩
  intro h
  rcases le_or_gt Y 0 with hY | hY
  · exact hY.trans (mul_nonneg hB.le (sqrt_nonneg _))
  let y := Y / B
  have hy : 0 < y := div_pos hY hB
  have he : y / B * Y = y ^ 2 := by
    rw [div_mul_eq_mul_div, mul_div_assoc, sq]
  have ht := scale_direction h (div_pos hy hB) (-u)
  rw [he, div_mul_cancel₀ _ hB.ne', neg_mul, ← sq, neg_sq, neg_add_eq_sub,
    le_sub_iff_add_le] at ht
  have hs := add_pos_of_pos_of_nonneg (sq_pos_of_pos hy) (sq_nonneg u)
  have hn : √(y ^ 2 + u ^ 2) ≤ V := by
    apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr hs)).mp
    rwa [mul_self_sqrt hs.le]
  rw [mul_comm, ← div_le_iff₀ hB]
  exact le_sqrt_of_sq_le (le_sub_iff_add_le.mpr ((sqrt_le_left ((abs_nonneg u).trans hu)).mp hn))

theorem le_mul_sqrt_iff_forall_shift (hB : 0 < B) (hu : |u| ≤ V) (k : ℝ) :
    Y ≤ B * √(V ^ 2 - u ^ 2) ↔
      ∀ ν : ℝ, Y ≤ (ν - k) * u + V * √(B ^ 2 + (ν - k) ^ 2) := by
  rw [le_mul_sqrt_iff_forall hB hu]
  exact ⟨fun h ν => h (ν - k), fun h t => by simpa only [add_sub_cancel_right] using h (t + k)⟩

def markSpeed (a r ν : ℝ) : ℝ := √(normalSpeed a r ^ 2 + (ν - cos a ^ 2) ^ 2)

def JRate (w : ℝ → ℝ → ℝ) (a r ν : ℝ) : ℝ :=
  cos a * (w a r - r * deriv (w a) r) + sin a * deriv (fun b => w b r) a - 1 +
    ν * deriv (w a) r

theorem JRate_eq (w : ℝ → ℝ → ℝ) (a r ν : ℝ) :
    JRate w a r ν = (ν - cos a ^ 2) * deriv (w a) r -
      (1 - cos a * w a r - sin a * deriv (fun b => w b r) a +
        cos a * (r - cos a) * deriv (w a) r) := by
  unfold JRate
  ring

theorem Candidate.differential_iff_directions_at (hw : Candidate V w) (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    1 - cos a * w a r - sin a * deriv (fun b => w b r) a +
        cos a * (r - cos a) * deriv (w a) r ≤
      normalSpeed a r * √(V ^ 2 - deriv (w a) r ^ 2) ↔
    ∀ ν : ℝ, 0 ≤ JRate w a r ν + V * markSpeed a r ν := by
  rw [le_mul_sqrt_iff_forall_shift (normalSpeed_pos ha hr) (hw.abs_deriv_position_le ha hr)
    (cos a ^ 2)]
  apply forall_congr'
  intro ν
  rw [JRate_eq, sub_add_eq_add_sub _ _ (V * markSpeed a r ν), sub_nonneg, markSpeed]

def DirectionalTests (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1),
    DifferentiableAt ℝ (fun b => w b p.2) p.1 ∧ DifferentiableAt ℝ (w p.1) p.2 ∧
    ∀ ν : ℝ, 0 ≤ JRate w p.1 p.2 ν + V * markSpeed p.1 p.2 ν

theorem Candidate.differential_iff_directionalTests (hw : Candidate V w) :
    Differential V w ↔ DirectionalTests V w := by
  apply Filter.eventually_congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  rw [and_iff_right (hw.position_radicand_nonneg hp.1 hp.2)]
  exact and_congr_right' (and_congr_right' (hw.differential_iff_directions_at hp.1 hp.2))

end DelaunayDirect.SaturatedPrice
