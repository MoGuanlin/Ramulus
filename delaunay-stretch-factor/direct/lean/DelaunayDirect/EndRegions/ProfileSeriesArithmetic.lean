module

public import DelaunayDirect.EndRegions.ProfileTaylorSeries
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

@[expose] public section

noncomputable section
namespace DelaunayDirect.EndRegions

open Finset Set
open scoped ContDiff Nat Pointwise Topology

variable {f g : ℝ → ℝ} {k n : ℕ}

lemma profileCoeff_univ (r : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    profileCoeff univ r f k = (k ! : ℝ)⁻¹ * iteratedDeriv k f r := by
  rw [profileCoeff, taylorCoeffWithin, iteratedDerivWithin_univ, smul_eq_mul]

lemma profileCoeff_poly (v : ℕ → ℝ) (n k : ℕ) :
    profileCoeff univ 0 (profilePoly v n) k = if k ≤ n then v k else 0 := by
  rw [profileCoeff_univ, profilePoly_iteratedDeriv]
  split
  · field_simp
  · exact mul_zero _

@[simp] lemma profilePoly_zero (v : ℕ → ℝ) (n : ℕ) : profilePoly v n 0 = v 0 := by
  simpa using profileCoeff_poly v n 0

lemma profileCoeff_const (c : ℝ) (k : ℕ) :
    profileCoeff univ 0 (fun _ => c) k = if k = 0 then c else 0 := by
  cases k <;> simp [profileCoeff_univ, iteratedDeriv_const]

lemma profileCoeff_const_mul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    profileCoeff univ 0 (fun τ => c * f τ) k = c * profileCoeff univ 0 f k := by
  rw [profileCoeff_univ, profileCoeff_univ, iteratedDeriv_const_mul_field, mul_left_comm]

lemma profileCoeff_div_const (f : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    profileCoeff univ 0 (fun τ => f τ / c) k = profileCoeff univ 0 f k / c := by
  rw [profileCoeff_univ, profileCoeff_univ, iteratedDeriv_div_const, mul_div_assoc]

lemma profileCoeff_add (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (k : ℕ) :
    profileCoeff univ 0 (fun τ => f τ + g τ) k =
      profileCoeff univ 0 f k + profileCoeff univ 0 g k := by
  simp only [profileCoeff_univ, iteratedDeriv_fun_add (n := k) (hf.of_le (by simp))
    (hg.of_le (by simp)), mul_add]

lemma profileCoeff_sub (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (k : ℕ) :
    profileCoeff univ 0 (fun τ => f τ - g τ) k =
      profileCoeff univ 0 f k - profileCoeff univ 0 g k := by
  simp only [profileCoeff_univ, iteratedDeriv_fun_sub (n := k) (hf.of_le (by simp))
    (hg.of_le (by simp)), mul_sub]

theorem profileCoeff_mul (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) (k : ℕ) :
    profileCoeff univ 0 (fun τ => f τ * g τ) k =
      ∑ i ∈ range (k + 1), profileCoeff univ 0 f i * profileCoeff univ 0 g (k - i) := by
  simp only [profileCoeff_univ, iteratedDeriv_fun_mul (n := k) (hf.of_le (by simp))
    (hg.of_le (by simp)), Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : (k.choose i : ℝ) * i ! * (k - i)! = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hi)
  field_simp
  rw [← h]
  ring

theorem profileCoeff_div (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (h₀ : g 0 ≠ 0) (k : ℕ) :
    profileCoeff univ 0 (fun τ => f τ / g τ) k =
      (profileCoeff univ 0 f k - ∑ i ∈ range k,
        profileCoeff univ 0 (fun τ => f τ / g τ) i * profileCoeff univ 0 g (k - i)) / g 0 := by
  have he : (fun τ => f τ / g τ * g τ) =ᶠ[𝓝 0] f :=
    (hg.continuousAt.eventually_ne h₀).mono fun τ hτ => div_mul_cancel₀ _ hτ
  have hc : profileCoeff univ 0 (fun τ => f τ / g τ * g τ) k = profileCoeff univ 0 f k := by
    rw [profileCoeff_univ, profileCoeff_univ, he.iteratedDeriv_eq k]
  rw [profileCoeff_mul (hf.fun_div hg h₀) hg, sum_range_succ, Nat.sub_self, profileCoeff_zero] at hc
  exact (eq_div_iff h₀).mpr (eq_sub_of_add_eq' hc)

variable {A B Q : ℕ → Set ℝ} {v : ℕ → ℝ}

structure IsProfileSeries (f : ℝ → ℝ) (A : ℕ → Set ℝ) (n : ℕ) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  coeff : ∀ k ≤ n, profileCoeff univ 0 f k ∈ A k

def profileSeriesPrefix (A : ℕ → Set ℝ) (d k : ℕ) : Set ℝ :=
  if k ≤ d then A k else {0}

def profileSeriesConst (c : ℝ) (k : ℕ) : Set ℝ := if k = 0 then {c} else {0}

def profileSeriesMul (A B : ℕ → Set ℝ) (k : ℕ) : Set ℝ :=
  ∑ i ∈ range (k + 1), A i * B (k - i)

@[simp] lemma profileSeriesMul_zero (A B : ℕ → Set ℝ) :
    profileSeriesMul A B 0 = A 0 * B 0 := by simp [profileSeriesMul]

def profileSeriesDivStep (A B Q : ℕ → Set ℝ) (k : ℕ) : Set ℝ :=
  (A k - ∑ i ∈ range k, Q i * B (k - i)) / B 0

def profileSeriesDiv (A B : ℕ → Set ℝ) (k : ℕ) : Set ℝ :=
  (A k - ∑ i : Fin k, profileSeriesDiv A B i * B (k - i)) / B 0

lemma profileSeriesDiv_eq (A B : ℕ → Set ℝ) (k : ℕ) :
    profileSeriesDiv A B k = profileSeriesDivStep A B (profileSeriesDiv A B) k := by
  rw [profileSeriesDiv, profileSeriesDivStep, ← Fin.sum_univ_eq_sum_range]

@[simp] lemma profileSeriesDiv_zero (A B : ℕ → Set ℝ) :
    profileSeriesDiv A B 0 = A 0 / B 0 := by
  rw [profileSeriesDiv_eq, profileSeriesDivStep]
  simp

namespace IsProfileSeries

lemma zero (hf : IsProfileSeries f A n) : f 0 ∈ A 0 := by
  simpa using hf.coeff 0 (Nat.zero_le _)

lemma mono (hf : IsProfileSeries f A n) (hk : k ≤ n) (h : ∀ i ≤ k, A i ⊆ B i) :
    IsProfileSeries f B k :=
  ⟨hf.smooth, fun i hi => h i hi (hf.coeff i (hi.trans hk))⟩

lemma poly (hv : ∀ i ≤ n, v i ∈ A i) : IsProfileSeries (profilePoly v n) A n := by
  refine ⟨by unfold profilePoly; fun_prop, fun i hi => ?_⟩
  rw [profileCoeff_poly, ite_eq_left hi]
  exact hv i hi

lemma poly_prefix {d : ℕ} (hv : ∀ i ≤ d, v i ∈ A i) (n : ℕ) :
    IsProfileSeries (profilePoly v d) (profileSeriesPrefix A d) n := by
  refine ⟨(poly hv).smooth, fun i _ => ?_⟩
  rw [profileCoeff_poly, profileSeriesPrefix]
  split
  · exact hv i ‹i ≤ d›
  · exact mem_singleton _

lemma const (c : ℝ) (n : ℕ) : IsProfileSeries (fun _ => c) (profileSeriesConst c) n := by
  refine ⟨contDiffAt_const, fun k _ => ?_⟩
  rw [profileCoeff_const, profileSeriesConst]
  split <;> exact mem_singleton _

lemma const_mul (hf : IsProfileSeries f A n) (c : ℝ) :
    IsProfileSeries (fun τ => c * f τ) (fun i => {c} * A i) n := by
  refine ⟨contDiffAt_const.mul hf.smooth, fun k hk => ?_⟩
  rw [profileCoeff_const_mul]
  exact Set.mul_mem_mul (mem_singleton _) (hf.coeff k hk)

lemma div_const (hf : IsProfileSeries f A n) (c : ℝ) :
    IsProfileSeries (fun τ => f τ / c) (fun i => A i / {c}) n := by
  refine ⟨hf.smooth.div_const c, fun k hk => ?_⟩
  rw [profileCoeff_div_const]
  exact Set.div_mem_div (hf.coeff k hk) (mem_singleton _)

lemma add (hf : IsProfileSeries f A n) (hg : IsProfileSeries g B n) :
    IsProfileSeries (fun τ => f τ + g τ) (A + B) n := by
  refine ⟨hf.smooth.add hg.smooth, fun k hk => ?_⟩
  rw [profileCoeff_add hf.smooth hg.smooth]
  exact Set.add_mem_add (hf.coeff k hk) (hg.coeff k hk)

lemma sub (hf : IsProfileSeries f A n) (hg : IsProfileSeries g B n) :
    IsProfileSeries (fun τ => f τ - g τ) (A - B) n := by
  refine ⟨hf.smooth.sub hg.smooth, fun k hk => ?_⟩
  rw [profileCoeff_sub hf.smooth hg.smooth]
  exact Set.sub_mem_sub (hf.coeff k hk) (hg.coeff k hk)

lemma mul (hf : IsProfileSeries f A n) (hg : IsProfileSeries g B n) :
    IsProfileSeries (fun τ => f τ * g τ) (profileSeriesMul A B) n := by
  refine ⟨hf.smooth.mul hg.smooth, fun k hk => ?_⟩
  rw [profileCoeff_mul hf.smooth hg.smooth, profileSeriesMul]
  refine Set.finsetSum_mem_finsetSum _ _ _ fun i hi => ?_
  exact Set.mul_mem_mul (hf.coeff i ((Finset.mem_range_succ_iff.mp hi).trans hk))
    (hg.coeff _ ((Nat.sub_le k i).trans hk))

theorem div_of_steps (hf : IsProfileSeries f A n) (hg : IsProfileSeries g B n)
    (h₀ : 0 ∉ B 0) (hQ : ∀ k ≤ n, profileSeriesDivStep A B Q k ⊆ Q k) :
    IsProfileSeries (fun τ => f τ / g τ) Q n := by
  have hne : g 0 ≠ 0 := ne_of_mem_of_not_mem hg.zero h₀
  refine ⟨hf.smooth.fun_div hg.smooth hne, ?_⟩
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [profileCoeff_div hf.smooth hg.smooth hne]
    apply hQ k hk
    refine Set.div_mem_div (Set.sub_mem_sub (hf.coeff k hk) ?_) hg.zero
    refine Set.finsetSum_mem_finsetSum _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact Set.mul_mem_mul (ih i hi' (hi'.le.trans hk)) (hg.coeff _ ((Nat.sub_le k i).trans hk))

theorem div (hf : IsProfileSeries f A n) (hg : IsProfileSeries g B n) (h₀ : 0 ∉ B 0) :
    IsProfileSeries (fun τ => f τ / g τ) (profileSeriesDiv A B) n :=
  hf.div_of_steps hg h₀ fun k _ => (profileSeriesDiv_eq A B k).symm.subset

end IsProfileSeries
end DelaunayDirect.EndRegions
