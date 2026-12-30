module

public import DelaunayDirect.SignChanges.TrigPoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
namespace DelaunayDirect.SignChanges

open Real
open scoped Nat

noncomputable section

namespace ExitInterval

def divNat (I : ExitInterval) (n : ℕ) : ExitInterval :=
  outward ⟨I.lo / n, I.hi / n⟩

theorem divNat_raw (l h : ℤ) {n : ℕ} (hn : 0 < n) :
    (raw l h).divNat n = raw (l / n) (-(-h / n)) := by
  have hd (z : ℤ) : down (grid z / n) = grid (z / (n : ℤ)) := by
    simpa only [Int.cast_natCast] using down_grid_div z n (by exact_mod_cast hn)
  dsimp only [divNat, raw, outward]
  rw [hd, ← neg_div, ← grid_neg, hd, grid_neg]

theorem mem_divNat {I : ExitInterval} {x : ℝ} (hx : x ∈ I.carrier) {n : ℕ} (hn : 0 < n) :
    x / n ∈ (I.divNat n).carrier := by
  have hp := (Nat.cast_pos (α := ℝ)).mpr hn
  exact (outward_covers _).subset
    ⟨div_le_div_of_nonneg_right hx.1 hp.le, div_le_div_of_nonneg_right hx.2 hp.le⟩

end ExitInterval

open ExitInterval

namespace TrigPoint
namespace SmallSC

def update (m I : ExitInterval) (den : ℕ) : ExitInterval :=
  (point 1).add ((I.roundedMul m).divNat den)

def loop (m : ExitInterval) : ℕ → SinCos → SinCos
  | 0, p => p
  | j + 1, p =>
    let k := 2 * (j + 1)
    loop m j ⟨update m p.s (k * (k + 1)), update m p.c (k * (k - 1))⟩

def term (x : ℝ) (d j : ℕ) : ℝ := (-1) ^ j * x ^ (2 * j + d) / (2 * j + d)!

def withTail (x : ℝ) (d j : ℕ) (v : ℝ) : ℝ :=
  (∑ i ∈ Finset.range j, term x d i) + term x d j * v

theorem term_succ (x : ℝ) (d j den : ℕ)
    (hd : den = (2 * j + d + 2) * (2 * j + d + 1)) :
    term x d (j + 1) = term x d j * (-(x ^ 2)) / den := by
  rw [term, term, show 2 * (j + 1) + d = 2 * j + d + 2 by omega,
    pow_succ (-1 : ℝ), pow_add x, Nat.factorial_succ (2 * j + d + 1),
    Nat.factorial_succ (2 * j + d), hd]
  simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem withTail_step (x v : ℝ) (d j den : ℕ)
    (hd : den = (2 * j + d + 2) * (2 * j + d + 1)) :
    withTail x d j (1 + v * (-(x ^ 2)) / den) = withTail x d (j + 1) v := by
  rw [withTail, withTail, Finset.sum_range_succ, term_succ x d j den hd]
  ring

theorem withTail_one (x : ℝ) (d n : ℕ) :
    withTail x d n 1 = ∑ i ∈ Finset.range (n + 1), term x d i := by
  rw [withTail, Finset.sum_range_succ, mul_one]

variable {X m I : ExitInterval} {x v : ℝ}

theorem mem_update (hm : -(x ^ 2) ∈ m.carrier) (hv : v ∈ I.carrier)
    {den : ℕ} (hd : 0 < den) :
    1 + v * (-(x ^ 2)) / den ∈ (update m I den).carrier :=
  mem_add (mem_point 1) (mem_divNat (mem_roundedMul hv hm) hd)

theorem loop_mem (hx : x ∈ X.carrier) (hm : -(x ^ 2) ∈ m.carrier)
    (j : ℕ) {p : SinCos} {s c : ℝ} (hs : s ∈ p.s.carrier) (hc : c ∈ p.c.carrier) :
    withTail x 1 j s ∈ (X.roundedMul (loop m j p).s).carrier ∧
    withTail x 0 j c ∈ (loop m j p).c.carrier := by
  induction j generalizing p s c with
  | zero =>
    simpa [withTail, term, loop] using And.intro (mem_roundedMul hx hs) hc
  | succ j ih =>
    let k := 2 * (j + 1)
    have ds : k * (k + 1) = (2 * j + 1 + 2) * (2 * j + 1 + 1) := mul_comm k (k + 1)
    have dc : k * (k - 1) = (2 * j + 0 + 2) * (2 * j + 0 + 1) := rfl
    rw [loop, ← withTail_step x s 1 j _ ds, ← withTail_step x c 0 j _ dc]
    exact ih (mem_update hm hs (by rw [ds]; positivity))
      (mem_update hm hc (by rw [dc]; positivity))

def polynomials (X : ExitInterval) (n : ℕ) : SinCos :=
  let p := loop X.square.neg n ⟨point 1, point 1⟩
  ⟨X.roundedMul p.s, p.c⟩

theorem mem_polynomials (hx : x ∈ X.carrier) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), term x 1 i) ∈ (polynomials X n).s.carrier ∧
    (∑ i ∈ Finset.range (n + 1), term x 0 i) ∈ (polynomials X n).c.carrier := by
  rw [← withTail_one, ← withTail_one]
  exact loop_mem hx (mem_neg (mem_square hx)) n (p := ⟨point 1, point 1⟩)
    (mem_point 1) (mem_point 1)

theorem remainder_of_bound {b : ℝ} {n : ℕ} (hx : |x| ≤ b) (hb : b ≤ 1)
    (hs : b ^ (2 * (n + 1) + 1) / (2 * (n + 1) + 1)! < grid 1)
    (hc : b ^ (2 * (n + 1)) / (2 * (n + 1))! < grid 1) :
    |sin x - ∑ i ∈ Finset.range (n + 1), term x 1 i| < grid 1 ∧
    |cos x - ∑ i ∈ Finset.range (n + 1), term x 0 i| < grid 1 := by
  have bound (k : ℕ) : |x| ^ k / k ! ≤ b ^ k / k ! :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx k) (by positivity)
  have h := hx.trans hb
  exact ⟨(abs_sin_sub_sum_range_le h (n + 1)).trans_lt ((bound _).trans_lt hs),
    (abs_cos_sub_sum_range_le h (n + 1)).trans_lt ((bound _).trans_lt hc)⟩

theorem remainder_lt {n : ℕ}
    (h : (n = 9 ∧ |x| ≤ 1 / 2) ∨ (n = 3 ∧ |x| ≤ 1 / 64)) :
    |sin x - ∑ i ∈ Finset.range (n + 1), term x 1 i| < grid 1 ∧
    |cos x - ∑ i ∈ Finset.range (n + 1), term x 0 i| < grid 1 := by
  rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · apply remainder_of_bound hx <;> norm_num [grid]
  · apply remainder_of_bound hx <;> norm_num [grid]

end SmallSC

def smallsc (X : ExitInterval) (n : ℕ) : SinCos :=
  let p := SmallSC.polynomials X n
  ⟨p.s.widen (grid 1), p.c.widen (grid 1)⟩

theorem mem_smallsc {X : ExitInterval} {x : ℝ} {n : ℕ} (hx : x ∈ X.carrier)
    (h : (n = 9 ∧ X.mag ≤ 1 / 2) ∨ (n = 3 ∧ X.mag ≤ 1 / 64)) :
    (smallsc X n).Contains x := by
  have ha := abs_le_mag hx
  obtain ⟨hs, hc⟩ := SmallSC.mem_polynomials hx n
  obtain ⟨es, ec⟩ := SmallSC.remainder_lt (x := x) (n := n)
    (h.imp (fun t => ⟨t.1, ha.trans t.2⟩) (fun t => ⟨t.1, ha.trans t.2⟩))
  exact ⟨mem_widen hs es.le, mem_widen hc ec.le⟩

theorem smallsc_bounds : SmallPointBounds smallsc := by
  have mag_point (x : ℝ) : (point x).mag = |x| := by
    rw [mag, point, abs_eq_max_neg, max_comm]
  constructor
  · intro x hx
    exact mem_smallsc (mem_point x) (.inl ⟨rfl, (mag_point x).le.trans hx⟩)
  · intro x hx
    exact mem_smallsc (mem_point x) (.inr ⟨rfl, (mag_point x).le.trans hx⟩)

theorem mem_scpt {m : ℤ} (hm : |m| ≤ 8 * 2 ^ 44) :
    (scpt smallsc m).Contains (grid m) :=
  smallsc_bounds.mem_scpt hm

end TrigPoint

end

end DelaunayDirect.SignChanges
