module

public import DelaunayDirect.SignChanges.TrigPoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace DelaunayDirect.SignChanges

open Real

noncomputable section

namespace ArctanSmall

def term (x : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

theorem geometric (t : ℝ) (m : ℕ) :
    1 / (1 + t ^ 2) - ∑ j ∈ Finset.range m, (-(t ^ 2)) ^ j =
      (-(t ^ 2)) ^ m / (1 + t ^ 2) := by
  have h := mul_neg_geom_sum (-(t ^ 2)) m
  rw [sub_neg_eq_add] at h
  rw [div_sub' (by positivity), h, sub_sub_cancel]

open intervalIntegral in
private theorem integral_term (x : ℝ) (j : ℕ) :
    (∫ t in (0 : ℝ)..x, (-(t ^ 2)) ^ j) = term x j := by
  have he (t : ℝ) : (-(t ^ 2)) ^ j = (-1) ^ j * t ^ (2 * j) := by
    rw [neg_pow, pow_mul]
  simp_rw [he]
  rw [integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
    ← mul_div_assoc, term, Nat.cast_add, Nat.cast_one]

open intervalIntegral in
private theorem error_eq (x : ℝ) (m : ℕ) :
    arctan x - ∑ j ∈ Finset.range m, term x j =
      ∫ t in (0 : ℝ)..x, (-(t ^ 2)) ^ m / (1 + t ^ 2) := by
  have hf : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) :=
    continuous_const.div (by fun_prop) (fun t => by positivity)
  have hg : Continuous (fun t : ℝ => ∑ j ∈ Finset.range m, (-(t ^ 2)) ^ j) := by
    fun_prop
  simp_rw [← geometric]
  rw [integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    integral_one_div_one_add_sq, arctan_zero, sub_zero,
    integral_finsetSum (f := fun (j : ℕ) (t : ℝ) => (-(t ^ 2)) ^ j)
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [integral_term]

theorem remainder_le (x : ℝ) (n : ℕ) :
    |arctan x - ∑ j ∈ Finset.range (n + 1), term x j| ≤
      |x| ^ (2 * n + 3) / ((2 * n + 3 : ℕ) : ℝ) := by
  rw [error_eq]
  calc
    _ ≤ |∫ t in (0 : ℝ)..x, t ^ (2 * (n + 1))| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_abs_of_norm_le
        (Filter.Eventually.of_forall fun t => ?_) ((continuous_id.pow _).intervalIntegrable _ _)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg t),
        abs_of_pos (by positivity : 0 < 1 + t ^ 2), pow_mul]
      exact div_le_self (pow_nonneg (sq_nonneg t) _) (le_add_of_nonneg_right (sq_nonneg t))
    _ = _ := by
      rw [integral_pow, zero_pow (by omega), sub_zero, abs_div, abs_pow,
        abs_of_pos (by positivity : 0 < ((2 * (n + 1) : ℕ) : ℝ) + 1),
        ← Nat.cast_succ, Nat.succ_eq_add_one, show 2 * (n + 1) + 1 = 2 * n + 3 by omega]

end ArctanSmall

namespace ExitInterval

def rat (a : ℤ) (d : ℕ) := (point ((a : ℝ) / d)).outward

theorem mem_rat (a : ℤ) (d : ℕ) : (a : ℝ) / d ∈ (rat a d).carrier :=
  (outward_covers _).subset (mem_point _)

theorem rat_raw (a : ℤ) {d : ℕ} (hd : 0 < d) :
    rat a d = raw (a * 2 ^ 44 / d) (-(-(a * 2 ^ 44) / d)) := by
  have h (z : ℤ) : down ((z : ℝ) / d) = grid (z * 2 ^ 44 / d) := by
    have he : grid (z * 2 ^ 44) = (z : ℝ) := by
      rw [grid, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]
    rw [← he]
    simpa only [Int.cast_natCast] using down_grid_div (z * 2 ^ 44) d (by exact_mod_cast hd)
  dsimp only [rat, point, outward, raw]
  rw [h, ← neg_div, ← Int.cast_neg, h, neg_mul, grid_neg]

theorem mag_raw_le_iff (l h : ℤ) {d : ℤ} (hd : 0 < d) :
    (raw l h).mag ≤ 1 / (d : ℝ) ↔ max (-l) h ≤ 2 ^ 44 / d := by
  dsimp only [raw, mag, grid]
  rw [← neg_div, ← Int.cast_neg, max_div_div_right (by positivity), ← Int.cast_max,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, Int.le_ediv_iff_mul_le hd]
  norm_cast

end ExitInterval

open ExitInterval

namespace ArctanSmall

def loop (sqX : ExitInterval) : ℕ → ExitInterval → ExitInterval
  | 0, out => out
  | j + 1, out => loop sqX j ((rat 1 (2 * j + 1)).sub (sqX.roundedMul out))

def polynomial (X : ExitInterval) (n : ℕ) :=
  (loop X.square (n + 1) (point 0)).roundedMul X

def withTail (x : ℝ) (j : ℕ) (v : ℝ) :=
  (∑ i ∈ Finset.range j, term x i) + (-1) ^ j * x ^ (2 * j + 1) * v

theorem withTail_step (x v : ℝ) (j : ℕ) :
    withTail x j (1 / ((2 * j + 1 : ℕ) : ℝ) - x ^ 2 * v) = withTail x (j + 1) v := by
  rw [withTail, withTail, Finset.sum_range_succ, term, pow_succ (-1 : ℝ),
    show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, pow_add x (2 * j + 1)]
  ring

variable {X I : ExitInterval} {x v : ℝ}

theorem loop_mem (hx : x ∈ X.carrier) (j : ℕ) (hv : v ∈ I.carrier) :
    withTail x j v ∈ ((loop X.square j I).roundedMul X).carrier := by
  induction j generalizing I v with
  | zero => simpa [loop, withTail, mul_comm] using mem_roundedMul hv hx
  | succ j ih =>
    rw [loop, ← withTail_step]
    apply ih
    refine mem_sub ?_ (mem_roundedMul (mem_square hx) hv)
    simpa only [Int.cast_one] using mem_rat 1 (2 * j + 1)

theorem mem_polynomial (hx : x ∈ X.carrier) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), term x j) ∈ (polynomial X n).carrier := by
  simpa only [withTail, mul_zero, add_zero, polynomial] using loop_mem hx (n + 1) (mem_point 0)

theorem remainder_lt {n : ℕ}
    (h : (n = 26 ∧ |x| ≤ 1 / 2) ∨ (n = 9 ∧ |x| ≤ 1 / 5)) :
    |arctan x - ∑ j ∈ Finset.range (n + 1), term x j| < grid 1 := by
  apply (remainder_le x n).trans_lt
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;>
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity)) <;> norm_num [grid]

end ArctanSmall

def arctansmall (X : ExitInterval) (n : ℕ) := (ArctanSmall.polynomial X n).widen (grid 1)

theorem mem_arctansmall {X : ExitInterval} {x : ℝ} {n : ℕ} (hx : x ∈ X.carrier)
    (h : (n = 26 ∧ X.mag ≤ 1 / 2) ∨ (n = 9 ∧ X.mag ≤ 1 / 5)) :
    arctan x ∈ (arctansmall X n).carrier := by
  have ha := abs_le_mag hx
  have he := ArctanSmall.remainder_lt (x := x) (n := n)
    (h.imp (fun t => ⟨t.1, ha.trans t.2⟩) (fun t => ⟨t.1, ha.trans t.2⟩))
  exact mem_widen (ArctanSmall.mem_polynomial hx n) he.le

theorem mem_arctansmall_raw {l h : ℤ} {x : ℝ} {n : ℕ} (hx : x ∈ (raw l h).carrier)
    (guard : (n = 26 ∧ max (-l) h ≤ 2 ^ 44 / 2) ∨ (n = 9 ∧ max (-l) h ≤ 2 ^ 44 / 5)) :
    arctan x ∈ (arctansmall (raw l h) n).carrier := by
  apply mem_arctansmall hx
  rcases guard with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · left
    exact ⟨rfl, by simpa using (mag_raw_le_iff l h (d := 2) (by decide)).mpr hb⟩
  · right
    exact ⟨rfl, by simpa using (mag_raw_le_iff l h (d := 5) (by decide)).mpr hb⟩

def arctanhalf := arctansmall (rat 1 2) 26

theorem mem_arctanhalf : arctan (1 / 2) ∈ arctanhalf.carrier := by
  rw [arctanhalf, rat_raw 1 (by decide)]
  refine mem_arctansmall_raw ?_ (.inl ⟨rfl, by decide⟩)
  norm_num [carrier, raw, grid]

namespace ProfileAngle

def residual (X : ExitInterval) :=
  (((X.add X).sub (point 1)).divPos ((point 2).add X)).outward

def eval (X : ExitInterval) :=
  let b := arctanhalf.add (arctansmall (residual X) 9)
  b.add b

variable {X : ExitInterval} {p β : ℝ}

theorem mem_residual (hp : p ∈ X.carrier) (hd : 0 < 2 + X.lo) :
    (2 * p - 1) / (2 + p) ∈ (residual X).carrier := by
  rw [two_mul]
  exact (outward_covers _).subset
    (mem_divPos (mem_sub (mem_add hp hp) (mem_point 1)) (mem_add (mem_point 2) hp) hd)

theorem arctan_split (hp : 0 < 2 + p) :
    arctan p = arctan (1 / 2) + arctan ((2 * p - 1) / (2 + p)) := by
  have h : p * (-(1 / 2)) < 1 := by linarith
  have he : (p + -(1 / 2)) / (1 - p * (-(1 / 2))) = (2 * p - 1) / (2 + p) :=
    (div_eq_div_iff (sub_pos.mpr h).ne' hp.ne').mpr (by ring)
  rw [← he, ← arctan_add h, arctan_neg]
  ring

theorem mem_two_arctan (hp : p ∈ X.carrier) (hd : 0 < 2 + X.lo)
    (hm : (residual X).mag ≤ 1 / 5) : 2 * arctan p ∈ (eval X).carrier := by
  have hr := mem_arctansmall (mem_residual hp hd) (.inr ⟨rfl, hm⟩)
  have hb := mem_add mem_arctanhalf hr
  rw [arctan_split (hd.trans_le (add_le_add le_rfl hp.1)), two_mul]
  exact mem_add hb hb

theorem mem_beta (hβ : β ∈ Set.Ioo 0 (π / 2)) (hp : tan (β / 2) ∈ X.carrier)
    (hd : 0 < 2 + X.lo) (hm : (residual X).mag ≤ 1 / 5) : β ∈ (eval X).carrier := by
  have he := arctan_tan (x := β / 2) (by linarith [hβ.1, pi_pos]) (by linarith [hβ.2, pi_pos])
  simpa only [he, two_mul, add_halves] using mem_two_arctan hp hd hm

end ProfileAngle

end

end DelaunayDirect.SignChanges
