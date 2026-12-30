import DelaunayDirect.SaturatedTrials.TrialBalance
import DelaunayDirect.SaturatedTrials.TrialSums

namespace DelaunayDirect.SaturatedTrials

namespace TightCurvature

theorem coefficient_lt {a M : ℝ} (ha : 0 < a) (ha' : a < 2 * M) :
    |a - M| < M :=
  abs_lt.mpr ⟨by linarith only [ha], by linarith only [ha']⟩

theorem triangle_sq_lt {a b M N x : ℝ} (ha : |a| < M) (hb : |b| < N)
    (hx : x ≠ 0) (y : ℝ) :
    (a * x + b * y) ^ 2 < (M * |x| + N * |y|) ^ 2 := by
  apply sq_lt_sq.mpr
  calc
    _ ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ < M * |x| + N * |y| := add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_right ha (abs_pos.mpr hx))
      (mul_le_mul_of_nonneg_right hb.le (abs_nonneg y))
    _ ≤ _ := le_abs_self _

theorem cauchy {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (x y : ℝ) :
    (M * |x| + N * |y|) ^ 2 ≤ (M + N) * (M * x ^ 2 + N * y ^ 2) := by
  rw [← sq_abs x, ← sq_abs y]
  apply sub_nonneg.mp
  calc
    0 ≤ M * N * (|x| - |y|) ^ 2 := mul_nonneg (mul_nonneg hM hN) (sq_nonneg _)
    _ = _ := by ring

end TightCurvature

namespace Pattern.FreeTrial

variable {m : ℕ} {P : Pattern m} (t : P.FreeTrial) {v Y : ℝ}

theorem tight_tangent (hp : P.Strict) (ht : P.Tight t.right) :
    t.bi = 1 ∧ t.bj = t.τ * t.bq ∧ t.bj ^ 2 = t.bq ^ 2 := by
  obtain ⟨hi, hq⟩ := t.velocities_tight hp ht
  refine ⟨hi, ?_, ?_⟩
  · rw [hq, ← mul_assoc, t.τ_mul_τ, one_mul]
  · rw [hq, mul_pow, sq t.τ, t.τ_mul_τ, one_mul]

theorem r_mul_N (hp : P.Strict) (v Y : ℝ) :
    t.r * t.N v Y = t.ℬ v + t.r * t.Lj v Y := by
  rw [N, mul_add, mul_div_cancel₀ _ (t.r_pos hp).ne']

theorem tight_quadratic (hp : P.Strict) (ht : P.Tight t.right) (v Y : ℝ) :
    t.Li v Y * t.bi ^ 2 + t.r * t.Lj v Y * t.bj ^ 2 +
      t.𝒜 v * t.bi ^ 2 + t.ℬ v * t.bq ^ 2 =
      t.M v Y * t.bi ^ 2 + t.r * t.N v Y * t.bq ^ 2 := by
  rw [(t.tight_tangent hp ht).2.2, M, t.r_mul_N hp]
  ring

theorem tight_linear (hp : P.Strict) (ht : P.Tight t.right) (v Y : ℝ) :
    t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq =
      (t.Li v Y + t.H' v t.i - t.M v Y) * t.bi +
        t.r * (t.Lj v Y - t.τ * t.H' v t.j - t.N v Y) * t.bq := by
  rw [(t.tight_tangent hp ht).2.1, M, mul_sub t.r _ (t.N v Y), t.r_mul_N hp]
  ring

theorem tight_square_lt (hp : P.Strict) (ht : P.Tight t.right)
    (hM : 0 < t.M v Y) (hN : 0 < t.N v Y)
    (hi : |t.Li v Y + t.H' v t.i - t.M v Y| < t.M v Y)
    (hj : |t.r * (t.Lj v Y - t.τ * t.H' v t.j - t.N v Y)| < t.r * t.N v Y) :
    (t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq) ^ 2 <
      t.W v * (t.M v Y * t.bi ^ 2 + t.r * t.N v Y * t.bq ^ 2) := by
  have hbi : t.bi ≠ 0 := (t.tight_tangent hp ht).1.trans_ne one_ne_zero
  rw [t.tight_linear hp ht v Y, ← t.M_add_r_mul_N hp v Y]
  exact (TightCurvature.triangle_sq_lt hi hj hbi t.bq).trans_le
    (TightCurvature.cauchy hM.le (mul_pos (t.r_pos hp) hN).le _ _)

theorem tight_second_pos (hp : P.Strict) (ht : P.Tight t.right)
    (hM : 0 < t.M v Y) (hN : 0 < t.N v Y)
    (hi : |t.Li v Y + t.H' v t.i - t.M v Y| < t.M v Y)
    (hj : |t.r * (t.Lj v Y - t.τ * t.H' v t.j - t.N v Y)| < t.r * t.N v Y) :
    0 < t.Li v Y * t.bi ^ 2 + t.r * t.Lj v Y * t.bj ^ 2 +
      t.𝒜 v * t.bi ^ 2 + t.ℬ v * t.bq ^ 2 -
      (t.H' v t.i * t.bi - t.r * t.H' v t.j * t.bj - t.𝒜 v * t.bi - t.ℬ v * t.bq) ^ 2 /
        t.W v := by
  have hW : 0 < t.W v := (add_pos hM (mul_pos (t.r_pos hp) hN)).trans_eq
    (t.M_add_r_mul_N hp v Y)
  rw [t.tight_quadratic hp ht, sub_pos, div_lt_iff₀' hW]
  exact t.tight_square_lt hp ht hM hN hi hj

end Pattern.FreeTrial

end DelaunayDirect.SaturatedTrials
