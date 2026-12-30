import DelaunayDirect.EndRegions.ProfileMeshArithmetic
import DelaunayDirect.EndRegions.ProfileTaylorRemainder

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileInterval

open Metric NonemptyInterval Set
open scoped Pointwise

variable {X Y P A B D : ProfileInterval} {S T U : Set ℝ}

def center (X : ProfileInterval) : ℝ := (X.fst + X.snd) / 2

def radius (X : ProfileInterval) : ℝ := (X.snd - X.fst) / 2

lemma coe_closedBall (X : ProfileInterval) :
    (X : Set ℝ) = closedBall X.center X.radius := by
  rw [Real.closedBall_eq_Icc, coe_def, center, radius]
  congr 1 <;> ring

lemma dist_le_radius {x : ℝ} (hx : x ∈ X) : dist x X.center ≤ X.radius :=
  mem_closedBall.mp (by rwa [← coe_closedBall])

lemma add_subset (hS : S ⊆ (X : Set ℝ)) (hT : T ⊆ (Y : Set ℝ)) :
    S + T ⊆ ↑(X + Y) := by
  rintro _ ⟨_, hs, _, ht, rfl⟩
  exact mem_add (hS hs) (hT ht)

lemma mul_subset (hS : S ⊆ (X : Set ℝ)) (hT : T ⊆ (Y : Set ℝ)) :
    S * T ⊆ ↑(mul X Y) := by
  rintro _ ⟨_, hs, _, ht, rfl⟩
  exact mem_mul (hS hs) (hT ht)

lemma half_subset (hS : S ⊆ (X : Set ℝ)) : S / {2} ⊆ ↑(half X) := by
  rintro _ ⟨_, hs, _, rfl, rfl⟩
  exact mem_half (hS hs)

lemma quot_subset (hS : S ⊆ (X : Set ℝ)) (hT : T ⊆ (Y : Set ℝ)) (hy : 0 < Y.fst) :
    S / T ⊆ ↑(mul X (recip Y)) := by
  rintro _ ⟨_, hs, _, ht, rfl⟩
  exact mem_quot (hS hs) (hT ht) hy

def horner (vc : ℕ → ProfileInterval) (Δ : ProfileInterval) : ℕ → ProfileInterval
  | 0 => vc 0
  | n + 1 => mul (horner (fun i => vc (i + 1)) Δ n) Δ + vc 0

def dc (vc : ℕ → ProfileInterval) (i : ℕ) : ProfileInterval :=
  mul (pure (i + 1 : ℝ)) (vc (i + 1))

variable {vc : ℕ → ProfileInterval} {C : ℕ → Set ℝ} {n : ℕ}

theorem horner_subset (hc : ∀ i ≤ n, C i ⊆ (vc i : Set ℝ)) (hΔ : S ⊆ (X : Set ℝ)) :
    profileHorner C S n ⊆ ↑(horner vc X n) := by
  induction n generalizing C vc with
  | zero => exact hc 0 le_rfl
  | succ n ih =>
    rw [profileHorner, horner]
    exact add_subset (mul_subset (ih fun i hi => hc _ (Nat.succ_le_succ hi)) hΔ)
      (hc 0 (Nat.zero_le _))

theorem slope_subset (hc : ∀ i ≤ n + 1, C i ⊆ (vc i : Set ℝ)) (hΔ : S ⊆ (X : Set ℝ)) :
    profileHorner (profileSlopeRange C) S n ⊆ ↑(horner (dc vc) X n) := by
  refine horner_subset (fun i hi => ?_) hΔ
  exact mul_subset (singleton_subset_iff.mpr (mem_pure_self _)) (hc _ (Nat.succ_le_succ hi))

def vpp (A B P D : ProfileInterval) : ProfileInterval :=
  half (mul B P) + mul (mul (mul A P) P) (recip (1 - mul P P)) +
    half (mul (P + recip P) D)

theorem vpp_subset (ha : S ⊆ (A : Set ℝ)) (hb : T ⊆ (B : Set ℝ))
    (hd : U ⊆ (D : Set ℝ)) (hl : 0 < P.fst) (hu : P.snd < 1) :
    let Q := (P : Set ℝ)
    T * Q / {2} + S * Q * Q / ({1} - Q * Q) + (Q + {1} / Q) * U / {2} ⊆ ↑(vpp A B P D) := by
  have hp : (P : Set ℝ) ⊆ (P : Set ℝ) := Subset.rfl
  have hq : {1} - (P : Set ℝ) * P ⊆ ↑(1 - mul P P) := by
    rintro _ ⟨_, rfl, _, h, rfl⟩
    exact NonemptyInterval.sub_mem_sub _ _ one_mem_one (mul_subset hp hp h)
  have hr : {1} / (P : Set ℝ) ⊆ ↑(recip P) := by
    rintro _ ⟨_, rfl, _, h, rfl⟩
    exact mem_recip h hl
  exact add_subset (add_subset (half_subset (mul_subset hb hp))
    (quot_subset (mul_subset (mul_subset ha hp) hp) hq (denom_pos hl hu)))
    (half_subset (mul_subset (add_subset hp hr) hd))

end DelaunayDirect.EndRegions.ProfileInterval
