module

public import DelaunayDirect.DelaunayCompletion.CapSide
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Filter Real Set Topology

def LiftDropBound (b : ℕ) (α θ : ℤ → ℝ) : Prop :=
  ∀ i j : ℤ, i < j → j < i + b → α i + θ i - α j + θ j < π / 2

variable {b : ℕ}

theorem liftDropBound_iff_one_period {α θ : ℤ → ℝ} (hb : 0 < b)
    (hα : ∀ i : ℤ, α (i + b) = α i + 2 * π) (hθ : Function.Periodic θ (b : ℤ)) :
    LiftDropBound b α θ ↔
      ∀ i ∈ Ico (0 : ℤ) (b : ℤ), ∀ j ∈ Ioo i (i + b),
        α i + θ i - α j + θ j < π / 2 := by
  refine ⟨fun h i _ j hj => h i j hj.1 hj.2, ?_⟩
  intro h i j hij hjb
  let drop (k : ℤ) := α k + θ k - α (k + (j - i)) + θ (k + (j - i))
  have hp : Function.Periodic drop (b : ℤ) := by
    intro k
    unfold drop
    rw [add_right_comm k (b : ℤ) (j - i), hα k, hθ k, hα (k + (j - i)), hθ (k + (j - i))]
    ring
  have he : drop (i % b) = drop i := by
    rw [Int.emod_def, mul_comm (b : ℤ)]
    simpa using hp.sub_int_mul_eq (x := i) (i / b)
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hi : i % b ∈ Ico (0 : ℤ) (b : ℤ) :=
    ⟨Int.emod_nonneg i hb'.ne', Int.emod_lt_of_pos i hb'⟩
  have hsmall : drop (i % b) < π / 2 :=
    h _ hi (i % b + (j - i)) ⟨by omega, by omega⟩
  rw [he] at hsmall
  simpa only [drop, show i + (j - i) = j by omega] using hsmall

structure CapBoundary (b : ℕ) where
  L : ℤ → ℝ
  ω : ℤ → ℝ
  α : ℤ → ℝ
  period_pos : 0 < b
  length_periodic : Function.Periodic L (b : ℤ)
  angle_periodic : Function.Periodic ω (b : ℤ)
  turn : ∀ i : ℤ, α (i + b) = α i + 2 * π
  length_pos : ∀ i, 0 < L i
  acute : ∀ i, ω i ∈ Ioo 0 (π / 2)
  drop : LiftDropBound b α ω

namespace CapBoundary

def ofClockwise (L ω w : ℤ → ℝ) (hb : 0 < b)
    (hL : Function.Periodic L (b : ℤ)) (hω : Function.Periodic ω (b : ℤ))
    (hw : ∀ i : ℤ, w (i + b) = w i - 2 * π)
    (hpos : ∀ i, 0 < L i) (hacute : ∀ i, ω i ∈ Ioo 0 (π / 2))
    (hrise : ∀ i j : ℤ, i < j → j < i + b → w j - w i + ω i + ω j < π / 2) :
    CapBoundary b where
  L i := L ((b : ℤ) - 1 - i)
  ω i := ω ((b : ℤ) - 1 - i)
  α i := w ((b : ℤ) - 1 - i) + π
  period_pos := hb
  length_periodic := hL.const_sub ((b : ℤ) - 1)
  angle_periodic := hω.const_sub ((b : ℤ) - 1)
  turn i := by
    have he := hw ((b : ℤ) - 1 - (i + b))
    rw [show (b : ℤ) - 1 - (i + b) + b = b - 1 - i by omega] at he
    linarith
  length_pos i := hpos _
  acute i := hacute _
  drop := by
    intro i j hij hjb
    have he := hrise ((b : ℤ) - 1 - j) ((b : ℤ) - 1 - i) (by omega) (by omega)
    dsimp
    linarith

structure Admissible (B : CapBoundary b) (h : ℝ) (m : ℤ → ℕ) (φ : ℤ → ℝ) : Prop where
  step_pos : 0 < h
  count_periodic : Function.Periodic m (b : ℤ)
  angle_periodic : Function.Periodic φ (b : ℤ)
  side : ∀ i, CapSide (B.L i) (B.ω i) h (m i) (φ i)
  drop : LiftDropBound b B.α φ

variable (B : CapBoundary b)

def counts (h : ℝ) (i : ℤ) : ℕ := capCount (B.L i) (B.ω i) h

def angles (h : ℝ) (i : ℤ) : ℝ := capAngle (B.L i) (B.ω i) h

theorem counts_periodic (h : ℝ) : Function.Periodic (B.counts h) (b : ℤ) := by
  intro i
  rw [counts, B.length_periodic i, B.angle_periodic i, counts]

theorem angles_periodic (h : ℝ) : Function.Periodic (B.angles h) (b : ℤ) := by
  intro i
  rw [angles, B.length_periodic i, B.angle_periodic i, angles]

theorem ceiling_admissible_iff {h : ℝ} (hh : 0 < h) :
    B.Admissible h (B.counts h) (B.angles h) ↔
      ∀ i ∈ Ico (0 : ℤ) (b : ℤ), ∀ j ∈ Ioo i (i + b),
        B.α i + B.angles h i - B.α j + B.angles h j < π / 2 := by
  rw [← liftDropBound_iff_one_period B.period_pos B.turn (B.angles_periodic h)]
  exact ⟨fun ha => ha.drop, fun hd =>
    ⟨hh, B.counts_periodic h, B.angles_periodic h,
      fun i => capSide_of_ceil (B.length_pos i) (B.acute i) hh, hd⟩⟩

theorem eventually_admissible :
    ∀ᶠ h in 𝓝[>] 0, B.Admissible h (B.counts h) (B.angles h) := by
  have ht (i : ℤ) : Tendsto (fun h => B.angles h i) (𝓝[>] 0) (𝓝 (B.ω i)) :=
    tendsto_capAngle (B.length_pos i) (B.acute i)
  have hall : ∀ᶠ h in 𝓝[>] 0, ∀ i ∈ Ico (0 : ℤ) (b : ℤ), ∀ j ∈ Ioo i (i + b),
      B.α i + B.angles h i - B.α j + B.angles h j < π / 2 := by
    apply (eventually_all_finite (finite_Ico _ _)).mpr
    intro i _
    apply (eventually_all_finite (finite_Ioo _ _)).mpr
    intro j hj
    have hlim := (((ht i).const_add (B.α i)).sub_const (B.α j)).add (ht j)
    exact hlim.eventually_lt tendsto_const_nhds (B.drop i j hj.1 hj.2)
  filter_upwards [self_mem_nhdsWithin, hall] with h hh htests
  exact (B.ceiling_admissible_iff hh).mpr htests

theorem exists_admissible :
    ∃ (h : ℝ) (m : ℤ → ℕ) (φ : ℤ → ℝ), B.Admissible h m φ := by
  obtain ⟨h, ha⟩ := B.eventually_admissible.exists
  exact ⟨h, B.counts h, B.angles h, ha⟩

theorem eventually_dyadic_admissible :
    ∀ᶠ k : ℕ in atTop, let h := (1 / 2 : ℝ) ^ k
      B.Admissible h (B.counts h) (B.angles h) := by
  have ht := tendsto_pow_atTop_nhdsWithin_zero_of_lt_one
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)
  exact ht.eventually B.eventually_admissible

end CapBoundary
end DelaunayDirect.DelaunayCompletion
