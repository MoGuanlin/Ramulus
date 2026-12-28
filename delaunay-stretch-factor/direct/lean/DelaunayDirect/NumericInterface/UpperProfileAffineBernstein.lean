module

public import DelaunayDirect.NumericInterface.UpperProfileAffinePhase
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set

namespace ProfileBernstein

open scoped unitInterval

def eval (c : Fin 8 → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin 8, c i * ((Nat.choose 7 i.val : ℝ) * u ^ i.val * (1 - u) ^ (7 - i.val))

theorem eval_eq (c : Fin 8 → ℝ) (u : ℝ) :
    eval c u = c 0 * (1 - u) ^ 7 + c 1 * (7 * u * (1 - u) ^ 6) +
      c 2 * (21 * u ^ 2 * (1 - u) ^ 5) + c 3 * (35 * u ^ 3 * (1 - u) ^ 4) +
      c 4 * (35 * u ^ 4 * (1 - u) ^ 3) + c 5 * (21 * u ^ 5 * (1 - u) ^ 2) +
      c 6 * (7 * u ^ 6 * (1 - u)) + c 7 * u ^ 7 := by
  norm_num [eval, Fin.sum_univ_eight, Nat.choose]

theorem eval_add (c e : Fin 8 → ℝ) (u : ℝ) :
    eval (fun i => c i + e i) u = eval c u + eval e u := by
  simp only [eval, add_mul, Finset.sum_add_distrib]

theorem eval_affine (a b d u : ℝ) :
    eval (fun i => a + d * i.val / 7 * b) u = a + d * u * b := by
  rw [eval_eq]
  norm_num
  ring

theorem eval_pos {c : Fin 8 → ℝ} (hc : ∀ i, 0 < c i) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < eval c u := by
  let x : I := ⟨u, hu⟩
  have hw : 0 < ∑ i : Fin 8, bernstein 7 i x := by simp
  obtain ⟨i, hi, hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => bernstein_nonneg)).mp hw
  have hs : 0 < ∑ j : Fin 8, c j * bernstein 7 j x :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hc j).le bernstein_nonneg)
      ⟨i, hi, mul_pos (hc i) hp⟩
  simpa only [bernstein_apply, x, eval] using hs

def correctionColumn (j : Fin 6) (i : Fin 8) : ℝ :=
  if j.val ≤ i.val then
    (Nat.choose (5 - j.val) (i.val - j.val) : ℝ) / Nat.choose 7 i.val
  else 0

theorem correctionColumn_terminal (j : Fin 6) {i : Fin 8} (hi : 5 < i.val) :
    correctionColumn j i = 0 := by
  rw [correctionColumn, ite_eq_left (by omega), Nat.choose_eq_zero_of_lt (by omega),
    Nat.cast_zero, zero_div]

theorem eval_correctionColumn (j : Fin 6) (u : ℝ) :
    eval (correctionColumn j) u = u ^ j.val * (1 - u) ^ 2 := by
  let shift : Fin (5 - j.val + 1) → Fin 8 := fun r => ⟨j.val + r.val, by omega⟩
  have hinj : Function.Injective shift := by
    intro r s he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  symm
  calc
    _ = u ^ j.val * (1 - u) ^ 2 * (u + (1 - u)) ^ (5 - j.val) := by simp
    _ = _ := by
      rw [add_pow, Finset.sum_range, Finset.mul_sum, eval]
      refine Fintype.sum_of_injective shift hinj _ _ ?_ ?_
      · intro i hi
        by_cases hji : j.val ≤ i.val
        · have h : 5 < i.val := by
            by_contra! h
            exact hi ⟨⟨i.val - j.val, by omega⟩, Fin.ext (Nat.add_sub_of_le hji)⟩
          rw [correctionColumn_terminal j h, zero_mul]
        · simp [correctionColumn, hji]
      · intro r
        have hne : (Nat.choose 7 (shift r).val : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (shift r).is_le)
        rw [correctionColumn, ite_eq_left (Nat.le_add_right j.val r.val)]
        conv_rhs => rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hne]
        dsimp only [shift]
        rw [Nat.add_sub_cancel_left, show 7 - (j.val + r.val) = 2 + (5 - j.val - r.val) by omega,
          pow_add, pow_add]
        ring

end ProfileBernstein

namespace ODERootData

open ProfileBernstein ProfileMatch

variable (R : ODERootData) {δ t : ℝ}

def profileAffineCorrection (i : Fin 8) : ℝ :=
  ∑ j : Fin 6 with j.val ≤ i.val, R.profilePCoeffs j * R.profileD ^ (j.val + 2) *
    Nat.choose (5 - j.val) (i.val - j.val) / Nat.choose 7 i.val

theorem profileAffineCorrection_eq_sum (i : Fin 8) :
    R.profileAffineCorrection i =
      ∑ j : Fin 6, R.profilePCoeffs j * R.profileD ^ (j.val + 2) * correctionColumn j i := by
  simp only [profileAffineCorrection, Finset.sum_filter, correctionColumn, mul_ite, mul_zero,
    ← mul_div_assoc]

theorem eval_profileAffineCorrection (u : ℝ) :
    eval R.profileAffineCorrection u =
      (R.profileD - R.profileD * u) ^ 2 * R.profileP (R.profileD * u) := by
  simp only [eval, R.profileAffineCorrection_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm, R.profileP_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = R.profilePCoeffs j * R.profileD ^ (j.val + 2) * eval (correctionColumn j) u := by
      rw [eval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = _ := by
      rw [eval_correctionColumn, pow_add, mul_pow]
      ring

def profileAffineT (i : Fin 8) : ℝ := R.profileD * i.val / 7

def profileAffineRow (δ : ℝ) (i : Fin 8) : ℝ :=
  R.profileAffineCorrection i + (1 + R.profileAffineT i) * R.profileAffineDelta δ -
    k (R.profileAffineB δ) * R.g (R.profileAffineZ δ)

def profileAffineRowSlope (δ : ℝ) (i : Fin 8) : ℝ :=
  R.profileAffineFSlope δ (R.profileAffineT i)

theorem profileAffineRow_eq (δ : ℝ) (i : Fin 8) :
    R.profileAffineRow δ i = R.profileAffineCorrection i +
      ((R.profileAffineDelta δ - k (R.profileAffineB δ) * R.g (R.profileAffineZ δ)) +
        R.profileAffineT i * R.profileAffineDelta δ) := by
  rw [profileAffineRow]
  ring

theorem profileAffineRowSlope_eq (δ : ℝ) (i : Fin 8) :
    R.profileAffineRowSlope δ i =
      (R.profileAffineDeltaSlope δ + kSlope (R.profileAffineB δ) * R.g (R.profileAffineZ δ) -
        k (R.profileAffineB δ) * profileAffineBeta * R.gSlope (R.profileAffineZ δ)) +
      R.profileAffineT i * R.profileAffineDeltaSlope δ := by
  rw [profileAffineRowSlope, profileAffineFSlope]
  ring

theorem eval_profileAffineRow (δ u : ℝ) :
    eval (R.profileAffineRow δ) u = R.profileAffineF δ (R.profileD * u) := by
  rw [funext (R.profileAffineRow_eq δ), eval_add, R.eval_profileAffineCorrection]
  unfold profileAffineT
  rw [eval_affine, profileAffineF]
  ring

theorem hasDerivAt_profileAffineRow (hδ : δ ∈ Icc 0 R.profileAffineWidth) (i : Fin 8) :
    HasDerivAt (fun x => R.profileAffineRow x i) (R.profileAffineRowSlope δ i) δ := by
  have h := (R.hasDerivAt_profileAffineF hδ (R.profileAffineT i)).add_const
    (R.profileAffineCorrection i -
      (R.profileD - R.profileAffineT i) ^ 2 * R.profileP (R.profileAffineT i))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  unfold profileAffineRow profileAffineF
  ring

theorem profileAffineF_pos_of_eval
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, 0 < eval (R.profileAffineRow δ) u)
    (ht : t ∈ Icc 0 R.profileD) : 0 < R.profileAffineF δ t := by
  have hu : t / R.profileD ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 R.profileD_pos.le, (div_le_one R.profileD_pos).mpr ht.2⟩
  simpa only [R.eval_profileAffineRow, mul_div_cancel₀ _ R.profileD_pos.ne'] using hp _ hu

end ODERootData

end DelaunayDirect
