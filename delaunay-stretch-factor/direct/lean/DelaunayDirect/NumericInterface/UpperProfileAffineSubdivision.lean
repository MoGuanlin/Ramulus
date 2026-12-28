module

public import DelaunayDirect.NumericInterface.UpperProfileAffineBernstein
public import DelaunayDirect.NumericInterface.SectorBernstein
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set

namespace ProfileBernstein

open SectorSupport (adjacentMean)

def leftColumn (j i : Fin 8) : ℝ := (i.val.choose j.val : ℝ) / 2 ^ i.val

def splitLeft : Module.End ℝ (Fin 8 → ℝ) :=
  (Matrix.of fun i j => leftColumn j i).mulVecLin

theorem splitLeft_eq_sum (c : Fin 8 → ℝ) (i : Fin 8) :
    splitLeft c i = ∑ j, leftColumn j i * c j := rfl

def splitRight : Module.End ℝ (Fin 8 → ℝ) :=
  let rev : Module.End ℝ (Fin 8 → ℝ) := LinearMap.funLeft ℝ ℝ Fin.rev
  rev ∘ₗ splitLeft ∘ₗ rev

theorem eval_leftColumn (j : Fin 8) (u : ℝ) :
    eval (leftColumn j) u =
      (Nat.choose 7 j.val : ℝ) * (u / 2) ^ j.val * (1 - u / 2) ^ (7 - j.val) := by
  let shift : Fin (7 - j.val + 1) → Fin 8 := fun r => ⟨j.val + r.val, by omega⟩
  have hinj : Function.Injective shift := by
    intro r s he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  symm
  rw [show 1 - u / 2 = u / 2 + (1 - u) by ring, add_pow, Finset.sum_range, Finset.mul_sum, eval]
  refine Fintype.sum_of_injective shift hinj _ _ ?_ ?_
  · intro i hi
    have h : i.val < j.val := by
      by_contra! h
      exact hi ⟨⟨i.val - j.val, by omega⟩, Fin.ext (Nat.add_sub_of_le h)⟩
    simp [leftColumn, Nat.choose_eq_zero_of_lt h]
  · intro r
    have hm : (Nat.choose 7 (j.val + r.val) : ℝ) * (j.val + r.val).choose j.val =
        (Nat.choose 7 j.val : ℝ) * (7 - j.val).choose r.val := by
      rw [← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        Nat.cast_mul]
    rw [leftColumn]
    dsimp only [shift]
    calc
      _ = (Nat.choose 7 j.val : ℝ) * (7 - j.val).choose r.val *
          (u / 2) ^ (j.val + r.val) * (1 - u) ^ (7 - (j.val + r.val)) := by
        rw [pow_add, show 7 - (j.val + r.val) = 7 - j.val - r.val by omega]
        ring
      _ = _ := by rw [← hm, div_pow]; ring

theorem eval_splitLeft (c : Fin 8 → ℝ) (u : ℝ) :
    eval (splitLeft c) u = eval c (u / 2) := by
  simp only [eval, splitLeft_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← eval_leftColumn, eval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eval_rev (c : Fin 8 → ℝ) (u : ℝ) :
    eval (c ∘ Fin.rev) u = eval c (1 - u) := by
  unfold eval
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have hi : i.rev.val = 7 - i.val := by rw [Fin.val_rev]; omega
  rw [Function.comp_apply, Fin.revPerm_apply, hi, Nat.choose_symm i.is_le,
    Nat.sub_sub_self i.is_le, sub_sub_cancel]
  ring

theorem eval_splitRight (c : Fin 8 → ℝ) (u : ℝ) :
    eval (splitRight c) u = eval c ((1 + u) / 2) := by
  change eval (splitLeft (c ∘ Fin.rev) ∘ Fin.rev) u = _
  rw [eval_rev, eval_splitLeft, eval_rev]
  congr 1
  ring

theorem eval_pos_of_split {c : Fin 8 → ℝ}
    (hl : ∀ u ∈ Icc (0 : ℝ) 1, 0 < eval (splitLeft c) u)
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, 0 < eval (splitRight c) u) :
    ∀ u ∈ Icc (0 : ℝ) 1, 0 < eval c u := by
  rintro u ⟨hu, hu'⟩
  rcases le_total u (1 / 2) with h | h
  · have hp := hl (2 * u) ⟨by linarith, by linarith⟩
    rwa [eval_splitLeft, show 2 * u / 2 = u by ring] at hp
  · have hp := hr (2 * u - 1) ⟨by linarith, by linarith⟩
    rwa [eval_splitRight, show (1 + (2 * u - 1)) / 2 = u by ring] at hp

def Cover (test : Module.End ℝ (Fin 8 → ℝ) → Prop) :
    ℕ → Module.End ℝ (Fin 8 → ℝ) → Prop
  | 0, M => test M
  | n + 1, M => test M ∨ Cover test n (splitLeft ∘ₗ M) ∧ Cover test n (splitRight ∘ₗ M)

variable {n : ℕ} {M : Module.End ℝ (Fin 8 → ℝ)}
  {test test' : Module.End ℝ (Fin 8 → ℝ) → Prop} {a b : Fin 8 → ℝ}

theorem Cover.imp (hc : Cover test n M) (ht : ∀ N, test N → test' N) :
    Cover test' n M := by
  induction n generalizing M with
  | zero => exact ht M hc
  | succ n ih =>
    rw [Cover] at hc ⊢
    exact hc.imp (ht M) (fun h => ⟨ih h.1, ih h.2⟩)

theorem monotone_splitLeft : Monotone splitLeft := by
  intro c d h i
  rw [splitLeft_eq_sum, splitLeft_eq_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h j) (by unfold leftColumn; positivity)

theorem monotone_splitRight : Monotone splitRight :=
  fun _ _ h i => monotone_splitLeft (fun j => h j.rev) i.rev

theorem Cover.monotone_maps (hc : Cover test n M) (hm : Monotone M) :
    Cover (fun N => Monotone N ∧ test N) n M := by
  induction n generalizing M with
  | zero => exact ⟨hm, hc⟩
  | succ n ih =>
    rw [Cover] at hc ⊢
    exact hc.imp (fun h => ⟨hm, h⟩) fun h =>
      ⟨ih h.1 (monotone_splitLeft.comp hm), ih h.2 (monotone_splitRight.comp hm)⟩

theorem Cover.mono_row (hc : Cover (fun N => ∀ i, 0 < N a i) n LinearMap.id)
    (hab : a ≤ b) : Cover (fun N => ∀ i, 0 < N b i) n LinearMap.id :=
  (hc.monotone_maps monotone_id).imp fun _ h i => (h.2 i).trans_le (h.1 hab i)

theorem eval_pos_of_cover (hc : Cover (fun N => ∀ i, 0 < N a i) n M) :
    ∀ u ∈ Icc (0 : ℝ) 1, 0 < eval (M a) u := by
  induction n generalizing M with
  | zero => exact fun _ hu => eval_pos hc hu
  | succ n ih =>
    rw [Cover] at hc
    rcases hc with h | ⟨hl, hr⟩
    · exact fun _ hu => eval_pos h hu
    · exact eval_pos_of_split (ih hl) (ih hr)

end ProfileBernstein

namespace ODERootData

open ProfileBernstein

theorem profileAffineF_pos_of_cover (R : ODERootData) {δ t : ℝ} {n : ℕ}
    (hc : Cover (fun N => ∀ i, 0 < N (R.profileAffineRow δ) i) n LinearMap.id)
    (ht : t ∈ Icc 0 R.profileD) : 0 < R.profileAffineF δ t :=
  R.profileAffineF_pos_of_eval (eval_pos_of_cover hc) ht

end ODERootData

end DelaunayDirect
