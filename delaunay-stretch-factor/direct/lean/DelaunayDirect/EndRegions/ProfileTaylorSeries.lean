module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

@[expose] public section

noncomputable section
namespace DelaunayDirect.EndRegions

open Finset Set
open scoped ContDiff Nat

variable {J : Set ℝ} {r : ℝ} {k n : ℕ}

def profileCoeff (J : Set ℝ) (r : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  taylorCoeffWithin f k J r

@[simp] lemma profileCoeff_zero (J : Set ℝ) (r : ℝ) (f : ℝ → ℝ) :
    profileCoeff J r f 0 = f r := by simp [profileCoeff, taylorCoeffWithin]

lemma profileCoeff_succ (J : Set ℝ) (r : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    profileCoeff J r f (k + 1) = profileCoeff J r (derivWithin f J) k / (k + 1 : ℝ) := by
  simp only [profileCoeff, taylorCoeffWithin, smul_eq_mul, iteratedDerivWithin_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev, div_eq_mul_inv]
  ring

def profilePoly (v : ℕ → ℝ) (n : ℕ) (τ : ℝ) := ∑ i ∈ range (n + 1), v i * τ ^ i

lemma profilePoly_eq_taylor (J : Set ℝ) (r : ℝ) (f : ℝ → ℝ) (n : ℕ) (τ : ℝ) :
    profilePoly (profileCoeff J r f) n τ = taylorWithinEval f n J r (r + τ) := by
  rw [profilePoly, taylor_within_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [profileCoeff, taylorCoeffWithin, smul_eq_mul, add_sub_cancel_left]
  ring

lemma profilePoly_iteratedDeriv (v : ℕ → ℝ) (n k : ℕ) :
    iteratedDeriv k (profilePoly v n) 0 = if k ≤ n then v k * k ! else 0 := by
  unfold profilePoly
  rw [iteratedDeriv_fun_sum (f := fun i τ => v i * τ ^ i) (fun _ _ => by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Nat.cast_ite,
    Nat.cast_zero, mul_ite, mul_zero, sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

lemma profilePoly_deriv (f : ℝ → ℝ) (J : Set ℝ) (r : ℝ) (n k : ℕ) :
    iteratedDeriv k (profilePoly (profileCoeff J r f) n) 0 =
      if k ≤ n then iteratedDerivWithin k f J r else 0 := by
  rw [profilePoly_iteratedDeriv]
  simp only [profileCoeff, taylorCoeffWithin, smul_eq_mul]
  split
  · field_simp
  · rfl

private lemma partSize_lt (c : OrderedFinpartition k) (hc : c.length ≠ 1)
    (i : Fin c.length) : c.partSize i < k := by
  have hs : ∑ j, c.partSize j = k := by simpa using c.sum_sigma_eq_sum (fun _ => 1 : Fin k → ℕ)
  have hl : 1 < (univ : Finset (Fin c.length)).card := by
    simp only [card_univ, Fintype.card_fin]
    exact lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)) (Ne.symm hc)
  obtain ⟨j, hj, hne⟩ := exists_mem_ne hl i
  apply lt_of_lt_of_eq _ hs
  rw [← add_sum_erase _ _ (Finset.mem_univ i)]
  exact lt_add_of_pos_right _ (sum_pos (fun a _ => c.partSize_pos a) ⟨j, mem_erase.mpr ⟨hne, hj⟩⟩)

private theorem comp_deriv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {f g : ℝ → E} (hJ : UniqueDiffOn ℝ J) (hr : r ∈ J)
    (hf : ContDiffWithinAt ℝ ∞ f J r) (hg : ContDiffAt ℝ ∞ g 0)
    (hF : ContDiffAt ℝ ∞ F (f r)) (he : f r = g 0)
    (hlo : ∀ i < k, iteratedDerivWithin i f J r = iteratedDeriv i g 0) :
    iteratedDerivWithin k (F ∘ f) J r - iteratedDeriv k (F ∘ g) 0 =
      fderiv ℝ F (f r) (iteratedDerivWithin k f J r - iteratedDeriv k g 0) := by
  let L := fderiv ℝ F (f r)
  have h₁ : iteratedDerivWithin k (L ∘ f) J r = L (iteratedDerivWithin k f J r) := by
    rw [iteratedDerivWithin, L.iteratedFDerivWithin_comp_left hf hJ hr (by simp)]
    rfl
  have h₂ : iteratedDeriv k (L ∘ g) 0 = L (iteratedDeriv k g 0) := by
    rw [iteratedDeriv, L.iteratedFDeriv_comp_left hg (by simp)]
    rfl
  have hF' : ContDiffAt ℝ ∞ F (g 0) := he ▸ hF
  have hk : (k : ℕ∞ω) ≤ ∞ := by simp
  rw [map_sub, ← h₁, ← h₂,
    iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition hF.contDiffWithinAt hf
      uniqueDiffOn_univ hJ hr (mapsTo_univ _ _) hk,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hF' hg hk,
    iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition L.contDiff.contDiffWithinAt hf
      uniqueDiffOn_univ hJ hr (mapsTo_univ _ _) hk,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition L.contDiff.contDiffAt hg hk]
  simp only [iteratedFDerivWithin_univ, ← he, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : c.length = 1
  · have h : iteratedFDeriv ℝ c.length F (f r) = iteratedFDeriv ℝ c.length L (f r) := by
      rw [hc]
      ext v
      simp [iteratedFDeriv_one_apply, L]
    rw [h]
  · have h := funext fun i => hlo _ (partSize_lt c hc i)
    rw [h, sub_self, sub_self]

def profileSeriesCoeff (F : (ℝ × ℝ) × ℝ → ℝ) (r : ℝ) (v p : ℕ → ℝ) (k n : ℕ) :=
  profileCoeff Set.univ 0 (fun τ => F ((r + τ, profilePoly v k τ), profilePoly p n τ)) k

lemma profileSeriesCoeff_congr {v p w q : ℕ → ℝ} (F : (ℝ × ℝ) × ℝ → ℝ) (r : ℝ)
    (hv : ∀ i ≤ k, v i = w i) (hp : ∀ i ≤ n, p i = q i) :
    profileSeriesCoeff F r v p k n = profileSeriesCoeff F r w q k n := by
  have he {a b : ℕ → ℝ} {m : ℕ} (h : ∀ i ≤ m, a i = b i) : profilePoly a m = profilePoly b m := by
    funext τ
    exact sum_congr rfl fun i hi => congrArg (· * τ ^ i)
      (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  rw [profileSeriesCoeff, profileSeriesCoeff, he hv, he hp]

theorem profileCoeff_sub_series {V P : ℝ → ℝ} {F : (ℝ × ℝ) × ℝ → ℝ}
    (hJ : UniqueDiffOn ℝ J) (hr : r ∈ J) (hV : ContDiffWithinAt ℝ ∞ V J r)
    (hP : ContDiffWithinAt ℝ ∞ P J r) (hF : ContDiffAt ℝ ∞ F ((r, V r), P r))
    (hn : k ≤ n + 1) :
    profileCoeff J r (fun x => F ((x, V x), P x)) k -
      profileSeriesCoeff F r (profileCoeff J r V) (profileCoeff J r P) k n =
    fderiv ℝ F ((r, V r), P r) ((0, 0), if k ≤ n then 0 else profileCoeff J r P k) := by
  let v := profilePoly (profileCoeff J r V) k
  let p := profilePoly (profileCoeff J r P) n
  let f := fun x => ((x, V x), P x)
  let g := fun τ => ((r + τ, v τ), p τ)
  have ht : ContDiffWithinAt ℝ ∞ (fun x => x) J r := contDiffWithinAt_id
  have ht' : ContDiffAt ℝ ∞ (fun τ => r + τ) 0 := by fun_prop
  have hv : ContDiffAt ℝ ∞ v 0 := by unfold v profilePoly; fun_prop
  have hp : ContDiffAt ℝ ∞ p 0 := by unfold p profilePoly; fun_prop
  have he : f r = g 0 := by simp [f, g, v, p, profilePoly_eq_taylor]
  have hd (i : ℕ) (hi : i ≤ k) :
      iteratedDerivWithin i f J r - iteratedDeriv i g 0 =
        ((0, 0), if i ≤ n then 0 else iteratedDerivWithin i P J r) := by
    have htime : iteratedDerivWithin i (fun x => x) J r =
        iteratedDeriv i (fun τ => r + τ) 0 := by
      cases i with
      | zero => simp
      | succ i =>
        rw [iteratedDeriv_const_add (f := fun x => x) (Nat.succ_pos i),
          iteratedDerivWithin_fun_id hr hJ, iteratedDeriv_fun_id]
        simp
    have hf : iteratedDerivWithin i f J r = ((iteratedDerivWithin i (fun x => x) J r,
        iteratedDerivWithin i V J r), iteratedDerivWithin i P J r) := by
      unfold f iteratedDerivWithin
      rw [iteratedFDerivWithin_prodMk (ht.prodMk hV) hP hJ hr (by simp),
        iteratedFDerivWithin_prodMk ht hV hJ hr (by simp)]
      rfl
    have hg : iteratedDeriv i g 0 = ((iteratedDeriv i (fun τ => r + τ) 0,
        iteratedDeriv i v 0), iteratedDeriv i p 0) := by
      unfold g iteratedDeriv
      rw [iteratedFDeriv_prodMk (ht'.prodMk hv) hp (by simp),
        iteratedFDeriv_prodMk ht' hv (by simp)]
      rfl
    rw [hf, hg, htime]
    by_cases h : i ≤ n <;> simp [v, p, profilePoly_deriv, hi, h, Prod.mk_sub_mk] <;> rfl
  have hlo (i : ℕ) (hi : i < k) : iteratedDerivWithin i f J r = iteratedDeriv i g 0 := by
    apply sub_eq_zero.mp
    rw [hd i hi.le, ite_eq_left (Nat.le_of_lt_succ (hi.trans_le hn))]
    rfl
  have h := comp_deriv_sub (f := f) (g := g) hJ hr ((ht.prodMk hV).prodMk hP)
    ((ht'.prodMk hv).prodMk hp) hF he hlo
  rw [hd k le_rfl] at h
  change (k ! : ℝ)⁻¹ • iteratedDerivWithin k (F ∘ f) J r -
    (k ! : ℝ)⁻¹ • iteratedDerivWithin k (F ∘ g) Set.univ 0 = _
  rw [iteratedDerivWithin_univ, ← smul_sub, h, ← map_smul]
  by_cases hk : k ≤ n <;> simp [hk, f, profileCoeff, taylorCoeffWithin, Prod.smul_mk]

end DelaunayDirect.EndRegions
