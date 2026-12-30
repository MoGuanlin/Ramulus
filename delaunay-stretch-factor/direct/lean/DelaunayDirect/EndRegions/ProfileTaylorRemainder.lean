module

public import DelaunayDirect.EndRegions.ProfileTaylorSeries

@[expose] public section

noncomputable section
namespace DelaunayDirect.EndRegions

open Set
open scoped ContDiff Pointwise

variable {J K D : Set ℝ} {t r τ : ℝ} {f : ℝ → ℝ}

lemma profileCoeff_restrict (hKJ : K ⊆ J) (hK : UniqueDiffOn ℝ K) (hJ : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ ∞ f J) (hr : r ∈ K) :
    profileCoeff K r f = profileCoeff J r f := by
  funext k
  rw [profileCoeff, profileCoeff, taylorCoeffWithin, taylorCoeffWithin, iteratedDerivWithin,
    iteratedDerivWithin, iteratedFDerivWithin_subset hKJ hK hJ (hf.of_le (by simp)) hr]

theorem profile_lagrange (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f J)
    (hseg : uIcc t r ⊆ J) (n : ℕ) :
    ∃ s ∈ uIcc t r, (t ≠ r → s ∈ uIoo t r) ∧
      f r = profilePoly (profileCoeff J t f) n (r - t) +
        profileCoeff J s f (n + 1) * (r - t) ^ (n + 1) := by
  by_cases h : t = r
  · subst r
    exact ⟨t, left_mem_uIcc, by simp, by simp [profilePoly_eq_taylor]⟩
  have hK := uniqueDiffOn_uIcc h
  have hfk := hf.mono hseg
  have hd := hfk.differentiableOn_iteratedDerivWithin (m := n) (by simp) hK
  obtain ⟨s, hs, he⟩ := taylor_mean_remainder_lagrange h (hfk.of_le (by simp))
    (hd.mono uIoo_subset_uIcc_self)
  have hs' := uIoo_subset_uIcc_self hs
  refine ⟨s, hs', fun _ => hs, ?_⟩
  rw [← profileCoeff_restrict hseg hK hJ hf left_mem_uIcc,
    ← profileCoeff_restrict hseg hK hJ hf hs', profilePoly_eq_taylor, add_sub_cancel,
    ← sub_eq_iff_eq_add', he, profileCoeff, taylorCoeffWithin, smul_eq_mul]
  ring

def profileSlopeCoeff (v : ℕ → ℝ) (i : ℕ) : ℝ := (i + 1 : ℝ) * v (i + 1)

lemma profileCoeff_derivWithin (J : Set ℝ) (t : ℝ) (f : ℝ → ℝ) :
    profileCoeff J t (derivWithin f J) = profileSlopeCoeff (profileCoeff J t f) := by
  funext i
  rw [profileSlopeCoeff, profileCoeff_succ, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero i)]

theorem profile_taylor_remainders (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f J)
    (hseg : uIcc t r ⊆ J) :
    (∃ s ∈ uIcc t r, f r = profilePoly (profileCoeff J t f) 13 (r - t) +
      profileCoeff J s f 14 * (r - t) ^ 14) ∧
    (∃ u ∈ uIcc t r, derivWithin f J r =
      profilePoly (profileSlopeCoeff (profileCoeff J t f)) 12 (r - t) +
        14 * profileCoeff J u f 14 * (r - t) ^ 13) := by
  obtain ⟨s, hs, _, hv⟩ := profile_lagrange hJ hf hseg 13
  obtain ⟨u, hu, _, hd⟩ := profile_lagrange hJ (hf.derivWithin hJ le_rfl) hseg 12
  refine ⟨⟨s, hs, hv⟩, u, hu, ?_⟩
  rw [profileCoeff_derivWithin, profileCoeff_derivWithin, profileSlopeCoeff] at hd
  norm_num at hd
  exact hd

variable {A A' : ℕ → Set ℝ} {v : ℕ → ℝ} {n : ℕ}

def profileHorner (A : ℕ → Set ℝ) (D : Set ℝ) : ℕ → Set ℝ
  | 0 => A 0
  | n + 1 => profileHorner (fun i => A (i + 1)) D n * D + A 0

def profileSlopeRange (A : ℕ → Set ℝ) (i : ℕ) : Set ℝ := {(i + 1 : ℝ)} * A (i + 1)

lemma profileHorner_mono {D' : Set ℝ} (hA : ∀ i ≤ n, A i ⊆ A' i) (hD : D ⊆ D') :
    profileHorner A D n ⊆ profileHorner A' D' n := by
  induction n generalizing A A' with
  | zero => exact hA 0 le_rfl
  | succ n ih =>
    rw [profileHorner, profileHorner]
    exact Set.add_subset_add (Set.mul_subset_mul (ih fun i hi => hA _ (Nat.succ_le_succ hi)) hD)
      (hA 0 (Nat.zero_le _))

lemma profilePoly_mem_horner (hv : ∀ i ≤ n, v i ∈ A i) (hτ : τ ∈ D) :
    profilePoly v n τ ∈ profileHorner A D n := by
  induction n generalizing v A with
  | zero => simpa [profilePoly, profileHorner] using hv 0 le_rfl
  | succ n ih =>
    have he : profilePoly v (n + 1) τ =
        profilePoly (fun i => v (i + 1)) n τ * τ + v 0 := by
      rw [profilePoly, Finset.sum_range_succ', profilePoly, Finset.sum_mul]
      simp only [pow_zero, mul_one, pow_succ, mul_assoc]
    rw [he, profileHorner]
    exact Set.add_mem_add (Set.mul_mem_mul (ih fun i hi => hv _ (Nat.succ_le_succ hi)) hτ)
      (hv 0 (Nat.zero_le _))

lemma profilePoly_remainder_mem {b : ℝ} (hv : ∀ i ≤ n, v i ∈ A i)
    (hb : b ∈ A (n + 1)) (hτ : τ ∈ D) :
    profilePoly v n τ + b * τ ^ (n + 1) ∈ profileHorner A D (n + 1) := by
  let w := fun i => if i ≤ n then v i else b
  have hw (i : ℕ) (hi : i ≤ n + 1) : w i ∈ A i := by
    rcases hi.eq_or_lt with rfl | hi'
    · simpa [w] using hb
    have h := Nat.le_of_lt_succ hi'
    simpa [w, h] using hv i h
  have he : profilePoly w (n + 1) τ = profilePoly v n τ + b * τ ^ (n + 1) := by
    rw [profilePoly, Finset.sum_range_succ, show w (n + 1) = b by simp [w]]
    exact congrArg (· + b * τ ^ (n + 1)) (Finset.sum_congr rfl fun i hi => by
      simp [w, Nat.le_of_lt_succ (Finset.mem_range.mp hi)])
  rw [← he]
  exact profilePoly_mem_horner hw hτ

theorem profile_taylor_mem (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ ∞ f J)
    (hseg : uIcc t r ⊆ J) (hv : ∀ i < 14, profileCoeff J t f i ∈ A i)
    (htop : ∀ s ∈ J, profileCoeff J s f 14 ∈ A 14) (hd : r - t ∈ D) :
    f r ∈ profileHorner A D 14 ∧ derivWithin f J r ∈ profileHorner (profileSlopeRange A) D 13 := by
  obtain ⟨⟨s, hs, he⟩, ⟨u, hu, he'⟩⟩ := profile_taylor_remainders hJ hf hseg
  rw [he, he']
  refine ⟨profilePoly_remainder_mem (fun i hi => hv i (Nat.lt_succ_of_le hi))
    (htop s (hseg hs)) hd, profilePoly_remainder_mem ?_ ?_ hd⟩
  · intro i hi
    exact Set.mul_mem_mul (mem_singleton _) (hv (i + 1) (Nat.succ_lt_succ (Nat.lt_succ_of_le hi)))
  · exact Set.mul_mem_mul (by norm_num) (htop u (hseg hu))

end DelaunayDirect.EndRegions
