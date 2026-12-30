module

public import DelaunayDirect.SignChanges.GridInterval

@[expose] public section
namespace DelaunayDirect.SignChanges

open Real Set

noncomputable section

namespace ExitInterval

def neg (I : ExitInterval) : ExitInterval := ⟨-I.hi, -I.lo⟩

theorem mem_neg {I : ExitInterval} {x : ℝ} (hx : x ∈ I.carrier) : -x ∈ I.neg.carrier :=
  ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem grid_neg (z : ℤ) : grid (-z) = -grid z := by
  rw [grid, Int.cast_neg, neg_div, grid]

theorem down_grid (z : ℤ) : down (grid z) = grid z := by
  unfold down
  rw [show grid z * 2 ^ 44 = (z : ℝ) from div_mul_cancel₀ _ (by positivity), Int.floor_intCast]

theorem outward_point_grid (z : ℤ) : (point (grid z)).outward = point (grid z) := by
  simp only [outward, point, ← grid_neg, down_grid, neg_neg]

theorem half_raw (l h : ℤ) : (raw l h).half = raw (l / 2) (-(-h / 2)) := by
  have hd (z : ℤ) : down (grid z / 2) = grid (z / 2) := by
    simpa only [Int.cast_ofNat] using down_grid_div z 2 (by norm_num)
  dsimp only [half, raw, outward]
  rw [hd, ← neg_div, ← grid_neg, hd, grid_neg]

end ExitInterval

open ExitInterval

structure SinCos where
  s : ExitInterval
  c : ExitInterval

def SinCos.Contains (p : SinCos) (x : ℝ) : Prop :=
  sin x ∈ p.s.carrier ∧ cos x ∈ p.c.carrier

namespace SinCos

def double (p : SinCos) : SinCos :=
  ⟨(p.s.add p.s).roundedMul p.c, p.c.square.sub p.s.square⟩

def add (p q : SinCos) : SinCos :=
  ⟨(p.s.roundedMul q.c).add (p.c.roundedMul q.s),
   (p.c.roundedMul q.c).sub (p.s.roundedMul q.s)⟩

def reflect (p : SinCos) : SinCos := ⟨p.s.neg, p.c⟩

variable {p q : SinCos} {x y : ℝ}

theorem Contains.double (hp : p.Contains x) : p.double.Contains (2 * x) := by
  unfold Contains
  rw [sin_two_mul, cos_two_mul', two_mul (sin x)]
  exact ⟨mem_roundedMul (ExitInterval.mem_add hp.1 hp.1) hp.2,
    ExitInterval.mem_sub (mem_square hp.2) (mem_square hp.1)⟩

theorem Contains.add (hp : p.Contains x) (hq : q.Contains y) : (p.add q).Contains (x + y) := by
  unfold Contains
  rw [sin_add, cos_add]
  exact ⟨ExitInterval.mem_add (mem_roundedMul hp.1 hq.2) (mem_roundedMul hp.2 hq.1),
    ExitInterval.mem_sub (mem_roundedMul hp.2 hq.2) (mem_roundedMul hp.1 hq.1)⟩

theorem Contains.reflect (hp : p.Contains x) : p.reflect.Contains (-x) := by
  unfold Contains
  rw [sin_neg, cos_neg]
  exact ⟨ExitInterval.mem_neg hp.1, hp.2⟩

end SinCos

namespace TrigPoint

def step : ℤ := 2 ^ 44 / 128
def index (m : ℤ) : ℤ := (m + step / 2) / step
def residual (m : ℤ) : ℤ := m - index m * step

theorem index_mem {m : ℤ} (hm : 0 ≤ m) (hmax : m ≤ 8 * 2 ^ 44) :
    index m ∈ Icc 0 1024 := by
  norm_num [mem_Icc, index, step] at hmax ⊢
  omega

theorem residual_bounds (m : ℤ) : -(step / 2) ≤ residual m ∧ residual m < step / 2 := by
  norm_num [residual, index, step]
  omega

theorem residual_abs_le (m : ℤ) : |grid (residual m)| ≤ 1 / 64 := by
  obtain ⟨hl, hu⟩ := residual_bounds m
  have h := abs_le.mpr ⟨hl, hu.le⟩
  rw [grid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 44), ← Int.cast_abs]
  exact (div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by positivity)).trans
    (by norm_num [step])

theorem grid_split (m : ℤ) :
    (index m : ℝ) / 128 + grid (residual m) = grid m := by
  have he (j : ℤ) : grid (j * step) = (j : ℝ) / 128 := by
    norm_num [grid, step]
    ring
  rw [residual, grid_sub, he, add_sub_cancel]

def tableInput (j : ℤ) := (point ((j : ℝ) / 2048)).outward

theorem tableInput_eq (j : ℤ) : tableInput j = point ((j : ℝ) / 2048) := by
  have he : (j : ℝ) / 2048 = grid (j * 2 ^ 33) := by
    simp only [grid, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  rw [tableInput, he, outward_point_grid]

theorem table_abs_le {j : ℤ} (hj : j ∈ Icc 0 1024) : |(j : ℝ) / 2048| ≤ 1 / 2 := by
  have hl : 0 ≤ (j : ℝ) := Int.cast_nonneg hj.1
  have hu : (j : ℝ) ≤ 1024 := by exact_mod_cast hj.2
  rw [abs_of_nonneg (by positivity)]
  linarith

variable (small : ExitInterval → ℕ → SinCos)

def tabtrig (j : ℤ) : SinCos := (small (tableInput j) 9).double.double.double.double

def scpt (m : ℤ) : SinCos :=
  let p := tabtrig small (index |m|)
  let q := small (point (grid (residual |m|))) 3
  if m < 0 then (p.add q).reflect else p.add q

variable {small}

theorem mem_tabtrig {j : ℤ} (hp : (small (tableInput j) 9).Contains ((j : ℝ) / 2048)) :
    (tabtrig small j).Contains ((j : ℝ) / 128) := by
  have h := hp.double.double.double.double
  rw [show 2 * (2 * (2 * (2 * ((j : ℝ) / 2048)))) = (j : ℝ) / 128 by ring] at h
  exact h

theorem mem_scpt_of_small {m : ℤ}
    (hp : (small (tableInput (index |m|)) 9).Contains ((index |m| : ℝ) / 2048))
    (hq : (small (point (grid (residual |m|))) 3).Contains (grid (residual |m|))) :
    (scpt small m).Contains (grid m) := by
  have h := (mem_tabtrig hp).add hq
  rw [grid_split] at h
  dsimp only [scpt]
  split
  · have he : -grid |m| = grid m := by rw [abs_of_neg ‹m < 0›, grid_neg, neg_neg]
    exact he ▸ h.reflect
  · have he : grid |m| = grid m := by rw [abs_of_nonneg (le_of_not_gt ‹¬m < 0›)]
    exact he ▸ h

structure SmallPointBounds (small : ExitInterval → ℕ → SinCos) : Prop where
  table : ∀ x : ℝ, |x| ≤ 1 / 2 → (small (point x) 9).Contains x
  residual : ∀ x : ℝ, |x| ≤ 1 / 64 → (small (point x) 3).Contains x

theorem SmallPointBounds.mem_scpt (hs : SmallPointBounds small) {m : ℤ}
    (hm : |m| ≤ 8 * 2 ^ 44) : (scpt small m).Contains (grid m) := by
  refine mem_scpt_of_small ?_ (hs.residual _ (residual_abs_le _))
  rw [tableInput_eq]
  exact hs.table _ (table_abs_le (index_mem (abs_nonneg m) hm))

def midIndex (l h : ℤ) := l + (h - l) / 2

variable {l h : ℤ}

theorem SmallPointBounds.mem_mid (hs : SmallPointBounds small)
    (hm : |midIndex l h| ≤ 8 * 2 ^ 44) :
    (scpt small (midIndex l h)).Contains (raw l h).mid := by
  rw [mid_raw]
  exact hs.mem_scpt hm

end TrigPoint

end

end DelaunayDirect.SignChanges
