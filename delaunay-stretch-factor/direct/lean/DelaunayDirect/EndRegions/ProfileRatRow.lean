import DelaunayDirect.EndRegions.ProfileRatMesh

noncomputable section
namespace DelaunayDirect.EndRegions

open NonemptyInterval

lemma profileTaylorRanges_state_zero (c : ℝ) (J W Q D : Set ℝ) (k : ℕ) :
    (profileTaylorRanges c J W Q D k).1 0 = W := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [profileTaylorRanges, profileTaylorState, Function.update_of_ne
      (Nat.succ_ne_zero (k + 1)).symm, ih]

def profileTaylorCall (J W Q : Set ℝ) : ℕ → Set ℝ :=
  profileTaylorVC J W Q (profileHppRange W (profileSeriesB profileRef J 0) Q)

theorem profileCellTaylorRanges_subset_iff {t : ℝ} {V P W Q : Set ℝ} {C : ℕ → Set ℝ}
    (h₀ : V ⊆ C 0) :
    (∀ i ≤ 14, profileCellTaylorRanges t V P W Q i ⊆ C i) ↔
      (∀ i, 1 ≤ i → i ≤ 13 → profileTaylorCall {t} V P i ⊆ C i) ∧
      profileTaylorCall (profileCell t) W Q 14 ⊆ C 14 := by
  let E := profileTaylorCall {t} V P
  let T := profileTaylorCall (profileCell t) W Q
  change (∀ i ≤ 14, profileTaylorSplice E T i ⊆ C i) ↔ _
  constructor
  · intro h
    refine ⟨fun i _ hi => ?_, ?_⟩
    · simpa only [profileTaylorSplice, ite_eq_left (Nat.lt_succ_of_le hi)] using
        h i (Nat.le_succ_of_le hi)
    · simpa only [profileTaylorSplice, ite_eq_right (lt_irrefl 14)] using h 14 le_rfl
  · rintro ⟨he, ht⟩ i hi
    rw [profileTaylorSplice]
    split
    · rcases i with _ | i
      · unfold E profileTaylorCall profileTaylorVC
        rw [profileTaylorRanges_state_zero]
        exact h₀
      · exact he _ (Nat.succ_pos i) (by omega)
    · obtain rfl : i = 14 := by omega
      exact ht

lemma ProfileInterval.horner_mono {X Y : ProfileInterval} (h : X ≤ Y)
    (C : ℕ → ProfileInterval) (n : ℕ) :
    ProfileInterval.horner C X n ≤ ProfileInterval.horner C Y n := by
  induction n generalizing C with
  | zero => exact le_refl (C 0)
  | succ n ih =>
    rw [ProfileInterval.horner, ProfileInterval.horner]
    have hm := ProfileInterval.mul_mono (ih (fun i => C (i + 1))) h
    exact ⟨add_le_add hm.1 le_rfl, add_le_add hm.2 le_rfl⟩

namespace ProfileRatInterval

def horner (vc : ℕ → ProfileRatInterval) (Δ : ProfileRatInterval) : ℕ → ProfileRatInterval
  | 0 => vc 0
  | n + 1 => mul (horner (fun i => vc (i + 1)) Δ n) Δ + vc 0

def dc (vc : ℕ → ProfileRatInterval) (i : ℕ) : ProfileRatInterval :=
  mul (pure (i + 1 : ℚ)) (vc (i + 1))

lemma real_horner (vc : ℕ → ProfileRatInterval) (Δ : ProfileRatInterval) (n : ℕ) :
    (horner vc Δ n).real = ProfileInterval.horner (fun i => (vc i).real) Δ.real n := by
  induction n generalizing vc with
  | zero => rfl
  | succ n ih =>
    rw [horner, real_add, real_mul, ih, ProfileInterval.horner]

lemma real_dc (vc : ℕ → ProfileRatInterval) :
    (fun i => (dc vc i).real) = ProfileInterval.dc (fun i => (vc i).real) := by
  funext i
  simp only [dc, real_mul, real_pure, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
    ProfileInterval.dc]

lemma offsets_le : profileLevelOffsets ≤ offsets.real := by
  rw [profileLevelOffsets, offsets, real_sub]
  have h := ProfileRowTime.levels_round
  exact ⟨sub_le_sub h.1 ProfileRoot.ref_mem.2, sub_le_sub h.2 ProfileRoot.ref_mem.1⟩

variable {vc : ℕ → ProfileRatInterval} {n : ℕ} {H Z W : ProfileRatInterval}

abbrev EvalCheck (C : ℕ → ProfileRatInterval) (n : ℕ) (H Z W : ProfileRatInterval) : Prop :=
  horner C ProfileRowTime.increments n ≤ H ∧ H + mul offsets Z ≤ W

theorem EvalCheck.corrected (h : EvalCheck vc n H Z W) :
    ProfileInterval.horner (fun i => (vc i).real) profileDH n +
      ProfileInterval.mul profileLevelOffsets Z.real ≤ W.real := by
  have hd : profileDH ≤ ProfileRowTime.increments.real :=
    coe_subset_coe.mp ProfileRowTime.increments_subset
  have hp := real_mono h.1
  rw [real_horner] at hp
  have hv := (ProfileInterval.horner_mono hd _ n).trans hp
  have hz := ProfileInterval.mul_mono offsets_le (le_refl Z.real)
  have hw := real_mono h.2
  rw [real_add, real_mul] at hw
  exact le_trans ⟨add_le_add hv.1 hz.1, add_le_add hv.2 hz.2⟩ hw

theorem EvalCheck.slope (h : EvalCheck (dc vc) 13 H Z W) :
    ProfileInterval.horner (ProfileInterval.dc (fun i => (vc i).real)) profileDH 13 +
      ProfileInterval.mul profileLevelOffsets Z.real ≤ W.real := by
  rw [← real_dc]
  exact h.corrected

def vpp (A B P D : ProfileRatInterval) : ProfileRatInterval :=
  half (mul B P) + mul (mul (mul A P) P) (recip (1 - mul P P)) +
    half (mul (P + recip P) D)

lemma real_vpp (A B P D : ProfileRatInterval) :
    (vpp A B P D).real = ProfileInterval.vpp A.real B.real P.real D.real := by
  simp only [vpp, ProfileInterval.vpp, real_add, real_mul, real_half, real_recip,
    real_sub, real_one]

abbrev BoundsCheck (A B P V D E : ProfileRatInterval) : Prop :=
  vpp A B P D ≤ E ∧ 0.0025 < V.fst ∧ D.magnitude < 0.22 ∧
  (0 < E.fst ∧ E.snd < 0.8) ∧ (0.95 < (B + D).fst ∧ (B + D).snd < 1.6) ∧
  (A + E).magnitude < 1.9

theorem BoundsCheck.bounds {A B P V D E : ProfileRatInterval} (h : BoundsCheck A B P V D E) :
    ProfileInterval.vpp A.real B.real P.real D.real ≤ E.real ∧
    0.0025 < V.real.fst ∧ D.real.magnitude < 0.22 ∧
    (0 < E.real.fst ∧ E.real.snd < 0.8) ∧
    (0.95 < (B.real + D.real).fst ∧ (B.real + D.real).snd < 1.6) ∧
    (A.real + E.real).magnitude < 1.9 := by
  rw [← real_vpp, ← real_add, ← real_add, ← cast_magnitude, ← cast_magnitude]
  refine ⟨real_mono h.1, ?_⟩
  simp only [real, ← Rat.cast_ofScientific (K := ℝ), ← Rat.cast_zero (α := ℝ), Rat.cast_lt]
  exact h.2

theorem nextV_le (h : horner vc (pure (1 / 1024)) n ≤ W) :
    ProfileInterval.horner (fun i => (vc i).real) (pure (1 / 1024)) n ≤ W.real := by
  have hw := real_mono h
  rw [real_horner, real_pure, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hw
  exact hw

theorem radius_lt (h : (W.snd - W.fst) / 2 < 1 / 10 ^ 17) :
    W.real.radius < 1 / 10 ^ 17 := by
  simpa only [ProfileInterval.radius, real, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr h

end ProfileRatInterval
end DelaunayDirect.EndRegions
