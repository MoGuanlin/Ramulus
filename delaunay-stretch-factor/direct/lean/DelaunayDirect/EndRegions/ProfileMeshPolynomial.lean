import DelaunayDirect.EndRegions.ProfileTaylorCoefficients
import DelaunayDirect.EndRegions.ProfileTaylorRemainder

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Set
open scoped ContDiff

variable {t : ℝ} {E P W Q : Set ℝ} {A A' : ℕ → Set ℝ}

def profileTaylorRange (J W Q : Set ℝ) (i : ℕ) : Set ℝ :=
  {y | ∃ r ∈ J, ∃ v p : ℕ → ℝ, v 0 ∈ W ∧ p 0 ∈ Q ∧
    IsProfileTaylor profileRef r v p 14 ∧ v i = y}

def profileCellCoeffs (t : ℝ) (E W Q : Set ℝ) (i : ℕ) : Set ℝ :=
  if i < 14 then profileTaylorRange {t} E (odeP profileRef t '' E) i
  else profileTaylorRange (profileCell t) W Q i

theorem profileCellCoeffs_subset (hp : MapsTo (odeP profileRef t) E P)
    (he : ∀ i < 14, profileTaylorRange {t} E P i ⊆ A i)
    (htop : profileTaylorRange (profileCell t) W Q 14 ⊆ A 14) :
    ∀ i ≤ 14, profileCellCoeffs t E W Q i ⊆ A i := by
  intro i hi
  rcases hi.eq_or_lt with rfl | hi'
  · simpa [profileCellCoeffs] using htop
  rw [profileCellCoeffs, ite_eq_left hi']
  rintro _ ⟨s, hs, v, p, hv, hp₀, hcoeff, rfl⟩
  exact he i hi' ⟨s, hs, v, p, hv, hp.image_subset hp₀, hcoeff, rfl⟩

def IsProfilePolynomial (f : ℝ → ℝ) (t : ℝ) (A : ℕ → Set ℝ) : Prop :=
  ∀ r ∈ profileCell t, ∀ D : Set ℝ, r - t ∈ D →
    f r ∈ profileHorner A D 14 ∧
    odeRHS profileRef r (f r) ∈ profileHorner (profileSlopeRange A) D 13

namespace IsProfilePolynomial

variable {f : ℝ → ℝ}

theorem of_taylor (hode : IsIntegralCurveOn f (odeRHS profileRef) (profileCell t))
    (hf : ContDiffOn ℝ ∞ f (profileCell t)) (he : f t ∈ E)
    (hb : ∀ r ∈ profileCell t, f r ∈ W ∧ odeP profileRef r (f r) ∈ Q)
    (hc : ∀ r ∈ profileCell t, IsProfileTaylor profileRef r (profileCoeff (profileCell t) r f)
      (profileCoeff (profileCell t) r (fun s => odeP profileRef s (f s))) 14) :
    IsProfilePolynomial f t (profileCellCoeffs t E W Q) := by
  have hJ : UniqueDiffOn ℝ (profileCell t) := uniqueDiffOn_Icc (by linarith)
  have ht : t ∈ profileCell t := left_mem_Icc.mpr (by linarith)
  have mem {s : ℝ} {J R S : Set ℝ} (hs : s ∈ profileCell t) (hs' : s ∈ J)
      (hv : f s ∈ R) (hp : odeP profileRef s (f s) ∈ S) (i : ℕ) :
      profileCoeff (profileCell t) s f i ∈ profileTaylorRange J R S i :=
    ⟨s, hs', _, _, by rwa [profileCoeff_zero], by rwa [profileCoeff_zero], hc s hs, rfl⟩
  intro r hr D hd
  rw [← (hode r hr).derivWithin (hJ r hr)]
  refine profile_taylor_mem hJ hf (uIcc_subset_Icc ht hr) ?_ ?_ hd
  · intro i hi
    rw [profileCellCoeffs, ite_eq_left hi]
    exact mem ht (mem_singleton _) he (mem_image_of_mem _ he) i
  · intro s hs
    rw [profileCellCoeffs, ite_eq_right (lt_irrefl 14)]
    exact mem hs hs (hb s hs).1 (hb s hs).2 14

theorem mono (h : IsProfilePolynomial f t A) (hA : ∀ i ≤ 14, A i ⊆ A' i) :
    IsProfilePolynomial f t A' := by
  intro r hr D hd
  obtain ⟨hv, hp⟩ := h r hr D hd
  refine ⟨profileHorner_mono hA Subset.rfl hv, profileHorner_mono ?_ Subset.rfl hp⟩
  intro i hi
  exact Set.mul_subset_mul Subset.rfl (hA _ (Nat.succ_le_succ hi))

theorem endpoint (h : IsProfilePolynomial f t A) :
    f (t + 1 / 1024) ∈ profileHorner A {1 / 1024} 14 :=
  (h _ (right_mem_Icc.mpr (by linarith)) _ (by simp)).1

end IsProfilePolynomial
end DelaunayDirect.EndRegions
