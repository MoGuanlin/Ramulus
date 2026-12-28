module

public import DelaunayDirect.NumericInterface.UpperSectorSupportPolynomial
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SectorSupport

open Set
open scoped unitInterval

def bernsteinEval (c : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin 5, c i * ((Nat.choose 4 i.val : ℝ) * t ^ i.val * (1 - t) ^ (4 - i.val))

theorem bernsteinEval_eq (c : Fin 5 → ℝ) (t : ℝ) :
    bernsteinEval c t = c 0 * (1 - t) ^ 4 + c 1 * (4 * t * (1 - t) ^ 3) +
      c 2 * (6 * t ^ 2 * (1 - t) ^ 2) + c 3 * (4 * t ^ 3 * (1 - t)) + c 4 * t ^ 4 := by
  norm_num [bernsteinEval, Fin.sum_univ_five, Nat.choose]

theorem bernsteinEval_pos {c : Fin 5 → ℝ} (hc : ∀ i, 0 < c i)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < bernsteinEval c t := by
  let x : I := ⟨t, ht⟩
  have hw : 0 < ∑ i : Fin 5, bernstein 4 i x := by simp
  obtain ⟨i, hi, hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => bernstein_nonneg)).mp hw
  have hs : 0 < ∑ j : Fin 5, c j * bernstein 4 j x :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hc j).le bernstein_nonneg)
      ⟨i, hi, mul_pos (hc i) hp⟩
  simpa only [bernstein_apply, x, bernsteinEval] using hs

def bernsteinMatrix (l h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => ∑ n ∈ Finset.range (min i.val j.val + 1),
    ((i.val.choose n : ℝ) * j.val.choose n / Nat.choose 4 n) * l ^ (j.val - n) * (h - l) ^ n

def toBernstein (l h : ℝ) : Module.End ℝ (Fin 5 → ℝ) :=
  (bernsteinMatrix l h).mulVecLin

theorem toBernstein_apply (l h : ℝ) (a : Fin 5 → ℝ) (i : Fin 5) :
    toBernstein l h a i = ∑ j, bernsteinMatrix l h i j * a j := rfl

theorem bernsteinMatrix_column (l h t : ℝ) (j : Fin 5) :
    bernsteinEval (fun i => bernsteinMatrix l h i j) t = (l + (h - l) * t) ^ j.val := by
  rw [bernsteinEval_eq]
  simp only [bernsteinMatrix, Matrix.of_apply]
  generalize h - l = d
  fin_cases j <;> norm_num [Finset.sum_range_succ, Nat.choose] <;> ring

theorem bernsteinEval_toBernstein (l h : ℝ) (a : Fin 5 → ℝ) (t : ℝ) :
    bernsteinEval (toBernstein l h a) t = quartic a (l + (h - l) * t) := by
  simp only [bernsteinEval, toBernstein_apply, Finset.sum_mul, quartic]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← bernsteinMatrix_column l h t j, bernsteinEval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quartic_pos_of_bernsteinEval {l h u : ℝ} {a : Fin 5 → ℝ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < bernsteinEval (toBernstein l h a) t)
    (hu : u ∈ Icc l h) : 0 < quartic a u := by
  rw [← segment_eq_Icc (hu.1.trans hu.2), segment_eq_image'] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  simpa only [bernsteinEval_toBernstein, smul_eq_mul, mul_comm t] using hp t ht

def splitLeft : Module.End ℝ (Fin 5 → ℝ) :=
  LinearMap.pi fun i => (2 ^ i.val : ℝ)⁻¹ •
    ∑ j : Fin (i.val + 1), (i.val.choose j.val : ℝ) • LinearMap.proj (j.castLE i.isLt)

theorem splitLeft_apply (c : Fin 5 → ℝ) (i : Fin 5) :
    splitLeft c i = (∑ j : Fin (i.val + 1), (i.val.choose j.val : ℝ) * c (j.castLE i.isLt)) /
      2 ^ i.val := by
  simp [splitLeft, LinearMap.sum_apply, div_eq_inv_mul]

def splitRight : Module.End ℝ (Fin 5 → ℝ) :=
  let rev : Module.End ℝ (Fin 5 → ℝ) := LinearMap.funLeft ℝ ℝ Fin.rev
  rev ∘ₗ splitLeft ∘ₗ rev

def adjacentMean {n : ℕ} (c : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  (c i.castSucc + c i.succ) / 2

theorem splitLeft_eq_averages (c : Fin 5 → ℝ) :
    let a := adjacentMean c
    let b := adjacentMean a
    let d := adjacentMean b
    splitLeft c = ![c 0, a 0, b 0, d 0, adjacentMean d 0] := by
  funext i
  rw [splitLeft_apply]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, Nat.choose, adjacentMean] <;> ring

theorem bernsteinEval_splitLeft (c : Fin 5 → ℝ) (t : ℝ) :
    bernsteinEval (splitLeft c) t = bernsteinEval c (t / 2) := by
  rw [splitLeft_eq_averages, bernsteinEval_eq, bernsteinEval_eq]
  norm_num [adjacentMean]
  ring

theorem bernsteinEval_rev (c : Fin 5 → ℝ) (t : ℝ) :
    bernsteinEval (c ∘ Fin.rev) t = bernsteinEval c (1 - t) := by
  rw [bernsteinEval_eq, bernsteinEval_eq]
  simp only [Function.comp_apply, sub_sub_cancel]
  ring!

theorem bernsteinEval_splitRight (c : Fin 5 → ℝ) (t : ℝ) :
    bernsteinEval (splitRight c) t = bernsteinEval c ((1 + t) / 2) := by
  change bernsteinEval (splitLeft (c ∘ Fin.rev) ∘ Fin.rev) t = _
  rw [bernsteinEval_rev, bernsteinEval_splitLeft, bernsteinEval_rev]
  congr 1
  ring

theorem bernsteinEval_pos_of_split {c : Fin 5 → ℝ}
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, 0 < bernsteinEval (splitLeft c) t)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, 0 < bernsteinEval (splitRight c) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 < bernsteinEval c t := by
  rintro t ⟨ht, ht'⟩
  rcases le_total t (1 / 2) with h | h
  · have hp := hl (2 * t) ⟨by linarith, by linarith⟩
    rwa [bernsteinEval_splitLeft, show 2 * t / 2 = t by ring] at hp
  · have hp := hr (2 * t - 1) ⟨by linarith, by linarith⟩
    rwa [bernsteinEval_splitRight, show (1 + (2 * t - 1)) / 2 = t by ring] at hp

end DelaunayDirect.SectorSupport
