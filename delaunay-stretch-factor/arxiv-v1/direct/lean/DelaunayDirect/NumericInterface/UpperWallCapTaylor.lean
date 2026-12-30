module

public import DelaunayDirect.NumericInterface.UpperWallCapTube
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set
open scoped ContDiff

namespace ODE

def fieldDomain (U : ℝ) : Set (ℝ × ℝ) := {p | denom U p.1 p.2 ≠ 0}

theorem isOpen_fieldDomain (U : ℝ) : IsOpen (fieldDomain U) := by
  unfold fieldDomain denom
  exact isOpen_ne_fun (by fun_prop) continuous_const

theorem contDiffOn_G (U : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G U p.1 p.2) (fieldDomain U) := by
  unfold G
  refine ContDiffOn.fun_div ?_ ?_ (fun _ hp => hp)
  · fun_prop
  · unfold denom
    fun_prop

def flowCoeff (U : ℝ) : ℕ → (ℝ × ℝ) → ℝ
  | 0 => Prod.snd
  | k + 1 => fun p => fderiv ℝ (flowCoeff U k) p (1, G U p.1 p.2) / (k + 1 : ℝ)

theorem flowCoeff_zero (U z w : ℝ) : flowCoeff U 0 (z, w) = w := rfl

theorem flowCoeff_one (U z w : ℝ) : flowCoeff U 1 (z, w) = G U z w := by
  simp only [flowCoeff, fderiv_snd, Nat.cast_zero, zero_add, div_one]
  rfl

theorem contDiffOn_flowCoeff (U : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (flowCoeff U k) (fieldDomain U) := by
  induction k with
  | zero =>
    rw [flowCoeff]
    fun_prop
  | succ k ih =>
    have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_fieldDomain U)).mp ih).2
    rw [flowCoeff]
    exact (hd.clm_apply (contDiffOn_const.prodMk (contDiffOn_G U))).div_const _

variable {U a b z δ : ℝ} {Y : ℝ → ℝ}

theorem hasDerivWithinAt_flowCoeff {s : Set ℝ}
    (hY : HasDerivWithinAt Y (G U z (Y z)) s z) (hd : denom U z (Y z) ≠ 0) (k : ℕ) :
    HasDerivWithinAt (fun t => flowCoeff U k (t, Y t))
      ((k + 1 : ℝ) * flowCoeff U (k + 1) (z, Y z)) s z := by
  have hp : (z, Y z) ∈ fieldDomain U := hd
  have hc := (contDiffOn_flowCoeff U k).contDiffAt ((isOpen_fieldDomain U).mem_nhds hp)
  rw [flowCoeff, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero k)]
  exact (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt_of_eq z
    ((hasDerivAt_id' z).hasDerivWithinAt.prodMk hY) rfl

def taylorSum (n : ℕ) (c : ℕ → ℝ) (δ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), δ ^ k * c k

theorem taylorSum_zero (n : ℕ) (c : ℕ → ℝ) : taylorSum n c 0 = c 0 := by
  simp [taylorSum, Finset.sum_range_succ']

theorem taylorSum_succ (n : ℕ) (c : ℕ → ℝ) (δ : ℝ) :
    taylorSum (n + 1) c δ = taylorSum n c δ + δ ^ (n + 1) * c (n + 1) :=
  Finset.sum_range_succ _ _

theorem taylorSum_mono {n : ℕ} {c d : ℕ → ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ k ≤ n, c k ≤ d k) : taylorSum n c δ ≤ taylorSum n d δ :=
  Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (pow_nonneg hδ k)

theorem taylorSum_add_mem {n : ℕ} {c lower upper : ℕ → ℝ} {r : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ k ≤ n, c k ∈ Icc (lower k) (upper k))
    (hr : r ∈ Icc (lower (n + 1)) (upper (n + 1))) :
    taylorSum n c δ + δ ^ (n + 1) * r ∈
      Icc (taylorSum (n + 1) lower δ) (taylorSum (n + 1) upper δ) := by
  rw [taylorSum_succ, taylorSum_succ]
  exact ⟨add_le_add (taylorSum_mono hδ fun k hk => (hc k hk).1)
      (mul_le_mul_of_nonneg_left hr.1 (pow_nonneg hδ _)),
    add_le_add (taylorSum_mono hδ fun k hk => (hc k hk).2)
      (mul_le_mul_of_nonneg_left hr.2 (pow_nonneg hδ _))⟩

section Derivatives

variable (hY : IsIntegralCurveOn Y (G U) (Icc a b))
  (hd : ∀ t ∈ Icc a b, denom U t (Y t) ≠ 0) (hab : a < b)
include hY hd hab

theorem hasDerivWithinAt_iteratedDerivWithin_flow (k : ℕ) (hz : z ∈ Icc a b) :
    HasDerivWithinAt (iteratedDerivWithin k Y (Icc a b))
      ((k + 1).factorial * flowCoeff U (k + 1) (z, Y z)) (Icc a b) z := by
  induction k generalizing z with
  | zero =>
    simpa only [iteratedDerivWithin_zero, zero_add, Nat.factorial_one, Nat.cast_one,
      one_mul, flowCoeff_one] using hY z hz
  | succ k ih =>
    have h := (hasDerivWithinAt_flowCoeff (hY z hz) (hd z hz) (k + 1)).const_mul
      ((k + 1).factorial : ℝ)
    refine (h.congr_of_mem ?_ hz).congr_deriv ?_
    · intro t ht
      rw [iteratedDerivWithin_succ]
      exact (ih ht).derivWithin (uniqueDiffOn_Icc hab t ht)
    · rw [Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_add (k + 1) 1, Nat.cast_one,
        mul_assoc, mul_left_comm]

theorem iteratedDerivWithin_flow (k : ℕ) (hz : z ∈ Icc a b) :
    iteratedDerivWithin k Y (Icc a b) z = k.factorial * flowCoeff U k (z, Y z) := by
  cases k with
  | zero => simp [flowCoeff_zero]
  | succ k =>
    rw [iteratedDerivWithin_succ]
    exact (hasDerivWithinAt_iteratedDerivWithin_flow hY hd hab k hz).derivWithin
      (uniqueDiffOn_Icc hab z hz)

theorem flowCoeff_eq_iteratedDerivWithin (k : ℕ) (hz : z ∈ Icc a b) :
    flowCoeff U k (z, Y z) = iteratedDerivWithin k Y (Icc a b) z / k.factorial := by
  rw [iteratedDerivWithin_flow hY hd hab k hz,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

theorem contDiffOn_flow : ContDiffOn ℝ ∞ Y (Icc a b) := by
  refine contDiffOn_of_differentiableOn_deriv fun k _ t ht => ?_
  exact (hasDerivWithinAt_iteratedDerivWithin_flow hY hd hab k ht).differentiableWithinAt

theorem taylorWithinEval_flow (n : ℕ) :
    taylorWithinEval Y n (Icc a b) a b =
      taylorSum n (fun k => flowCoeff U k (a, Y a)) (b - a) := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_eq_mul, flowCoeff_eq_iteratedDerivWithin hY hd hab k (left_mem_Icc.mpr hab.le)]
  ring

theorem exists_flow_taylor (n : ℕ) :
    ∃ t ∈ Ioo a b, Y b = taylorSum n (fun k => flowCoeff U k (a, Y a)) (b - a) +
      (b - a) ^ (n + 1) * flowCoeff U (n + 1) (t, Y t) := by
  have hf : ContDiffOn ℝ n Y (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact contDiffOn_infty.mp (contDiffOn_flow hY hd hab) n
  have hf' : DifferentiableOn ℝ (iteratedDerivWithin n Y (uIcc a b)) (uIoo a b) := by
    rw [uIcc_of_le hab.le, uIoo_of_le hab.le]
    intro t ht
    exact ((hasDerivWithinAt_iteratedDerivWithin_flow hY hd hab n
      (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self).differentiableWithinAt
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange hab.ne hf hf'
  rw [uIoo_of_le hab.le] at ht
  rw [uIcc_of_le hab.le, taylorWithinEval_flow hY hd hab, sub_eq_iff_eq_add'] at he
  refine ⟨t, ht, he.trans ?_⟩
  rw [flowCoeff_eq_iteratedDerivWithin hY hd hab (n + 1) (Ioo_subset_Icc_self ht),
    ← mul_div_assoc, mul_comm (iteratedDerivWithin _ _ _ t)]

end Derivatives

section Midpoint

variable {lo hi : ℝ} (hmid : Y a = (lo + hi) / 2)
  (hY : IsIntegralCurveOn Y (G U) (Icc a b)) (hy : MapsTo Y (Icc a b) (stepTube a b lo hi))
  (hd : ∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi, denom U t w ≠ 0)
include hmid hY hy hd

theorem exists_midpoint_taylor (hδ : δ ∈ Ioc 0 (b - a)) :
    ∃ t ∈ Ioo a (a + δ), Y t ∈ stepTube a b lo hi ∧
      Y (a + δ) = taylorSum 12 (fun k => flowCoeff U k (a, (lo + hi) / 2)) δ +
        δ ^ 13 * flowCoeff U 13 (t, Y t) := by
  have hs : Icc a (a + δ) ⊆ Icc a b := Icc_subset_Icc_right (le_sub_iff_add_le'.mp hδ.2)
  obtain ⟨t, ht, he⟩ := exists_flow_taylor (hY.mono hs)
    (fun u hu => hd u (hs hu) _ (hy (hs hu))) (lt_add_of_pos_right a hδ.1) 12
  rw [hmid, add_sub_cancel_left] at he
  exact ⟨t, ht, hy (hs (Ioo_subset_Icc_self ht)), he⟩

theorem midpoint_mem_of_taylor {lower upper : ℕ → ℝ} (hδ : δ ∈ Icc 0 (b - a))
    (hc : ∀ k ≤ 12, flowCoeff U k (a, (lo + hi) / 2) ∈ Icc (lower k) (upper k))
    (hr : ∀ t ∈ Icc a b, ∀ w ∈ stepTube a b lo hi,
      flowCoeff U 13 (t, w) ∈ Icc (lower 13) (upper 13)) :
    Y (a + δ) ∈ Icc (taylorSum 13 lower δ) (taylorSum 13 upper δ) := by
  rcases hδ.1.eq_or_lt with he | hp
  · subst δ
    rw [add_zero, hmid, taylorSum_zero, taylorSum_zero]
    exact hc 0 (Nat.zero_le _)
  obtain ⟨t, ht, hw, he⟩ := exists_midpoint_taylor hmid hY hy hd ⟨hp, hδ.2⟩
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le.trans (le_sub_iff_add_le'.mp hδ.2)⟩
  rw [he]
  exact taylorSum_add_mem hδ.1 hc (hr t ht' _ hw)

end Midpoint

def taylorEnclosure (lo hi M : ℝ) (lower upper : ℕ → ℝ) (δ : ℝ) : Set ℝ :=
  Icc (taylorSum 13 lower δ - exp (M * δ) * ((hi - lo) / 2))
    (taylorSum 13 upper δ + exp (M * δ) * ((hi - lo) / 2))

end ODE

namespace ODERootData

theorem sigma_mem_of_taylor (R : ODERootData) {a b lo hi m M δ : ℝ} {lower upper : ℕ → ℝ}
    (hs : Icc a b ⊆ Icc (-R.D) R.p) (h₀ : R.sigma a ∈ Icc lo hi)
    (hv : ∀ t ∈ Icc a b, ∀ w ∈ ODE.stepTube a b lo hi, |ODE.G R.U_star t w| < 1)
    (hd : ∀ t ∈ Icc a b, ∀ w ∈ ODE.stepTube a b lo hi, ODE.denom R.U_star t w ≠ 0)
    (hb : ∀ t ∈ Icc a b, ∀ w ∈ ODE.stepTube a b lo hi, ODE.Gw R.U_star t w ∈ Icc m M)
    (hc : ∀ k ≤ 12, ODE.flowCoeff R.U_star k (a, (lo + hi) / 2) ∈ Icc (lower k) (upper k))
    (hr : ∀ t ∈ Icc a b, ∀ w ∈ ODE.stepTube a b lo hi,
      ODE.flowCoeff R.U_star 13 (t, w) ∈ Icc (lower 13) (upper 13))
    (hδ : δ ∈ Icc 0 (b - a)) :
    R.sigma (a + δ) ∈ ODE.taylorEnclosure lo hi M lower upper δ :=
  R.sigma_mem_of_midpoint_enclosure hs h₀ hv hd hb hδ fun _ hmid hY hy =>
    ODE.midpoint_mem_of_taylor hmid hY hy hd hδ hc hr

end ODERootData

end DelaunayDirect
