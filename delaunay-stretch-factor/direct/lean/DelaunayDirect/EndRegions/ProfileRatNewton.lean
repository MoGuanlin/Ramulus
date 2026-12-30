import DelaunayDirect.EndRegions.ProfileNewtonArithmetic
import DelaunayDirect.EndRegions.ProfileRowTrig

noncomputable section
namespace DelaunayDirect.EndRegions.ProfileRatInterval

open NonemptyInterval Set

variable {E A B P F G Q : ProfileRatInterval} {p : ℚ}

def hp (v a b p : ℚ) : ℚ :=
  let q := p * p
  let d := 1 - q
  v * (1 - 1 / q) / 2 - (1 + a) / 2 + p * (2 * b - 3 * p + p * q) / (d * d)

lemma cast_hp (v a b p : ℚ) :
    (hp v a b p : ℝ) = profileHp v a b p := by
  simp only [hp, profileHp, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, pow_succ' _ 2, pow_two]

abbrev HpCheck (E A B : ProfileRatInterval) (p : ℚ) (F : ProfileRatInterval) : Prop :=
  F.fst ≤ hp E.snd A.snd B.fst p ∧ hp E.fst A.fst B.snd p ≤ F.snd

theorem HpCheck.corners (h : HpCheck E A B p F) :
    F.real.fst ≤ profileHp E.real.snd A.real.snd B.real.fst p ∧
    profileHp E.real.fst A.real.fst B.real.snd p ≤ F.real.snd := by
  simpa only [cast_hp, real] using
    And.intro ((Rat.cast_le (K := ℝ)).mpr h.1) ((Rat.cast_le (K := ℝ)).mpr h.2)

theorem HpCheck.range (h : HpCheck E A B p F) (hl : 0 < p) (hu : p < 1) :
    profileHpRange E.real A.real B.real {(p : ℝ)} ⊆ (F.real : Set ℝ) := by
  have hm : (p : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  exact (profileHpRange_subset_Icc hm Subset.rfl Subset.rfl Subset.rfl).trans
    (Icc_subset_Icc h.corners.1 h.corners.2)

lemma real_pure (x : ℚ) : real (NonemptyInterval.pure x) = NonemptyInterval.pure (x : ℝ) := rfl

lemma real_one : (1 : ProfileRatInterval).real = 1 := by
  ext <;> simp [real]

lemma real_sub (X Y : ProfileRatInterval) : (X - Y).real = X.real - Y.real := by
  ext <;> simp [real]

def recip (X : ProfileRatInterval) : ProfileRatInterval :=
  pure (1 / X.snd) ⊔ pure (1 / X.fst)

lemma real_recip (X : ProfileRatInterval) :
    (recip X).real = ProfileInterval.recip X.real := by
  ext <;> simp [real, recip, ProfileInterval.recip, fst_sup, snd_sup]

def hpp (E B P : ProfileRatInterval) : ProfileRatInterval :=
  let q := mul P P
  let d := 1 - q
  let w := mul B (1 + mul (pure 3) q) - mul P (pure 3 + q)
  mul E (recip (mul q P)) + mul (mul (pure 2) w) (recip (mul (mul d d) d))

lemma real_hpp (E B P : ProfileRatInterval) :
    (hpp E B P).real = ProfileInterval.hpp E.real B.real P.real := by
  simp only [hpp, ProfileInterval.hpp, real_add, real_sub, real_mul, real_recip,
    real_one, real_pure, Rat.cast_ofNat]

def newtonImage (P F G : ProfileRatInterval) : ProfileRatInterval :=
  pure P.mid - mul F (recip G)

lemma real_newtonImage (P F G : ProfileRatInterval) :
    (newtonImage P F G).real = ProfileInterval.newtonImage P.real F.real G.real := by
  rw [newtonImage, real_sub, real_pure, real_mul, real_recip, ProfileInterval.newtonImage,
    real_center]

abbrev NewtonCheck (E A B P F G Q : ProfileRatInterval) : Prop :=
  0 < P.fst ∧ P.snd < 1 ∧ HpCheck E A B P.mid F ∧ hpp E B P ≤ G ∧ 0 < G.fst ∧
  Q.fst ≤ max P.fst (newtonImage P F G).fst ∧ min P.snd (newtonImage P F G).snd ≤ Q.snd

theorem NewtonCheck.round (h : NewtonCheck E A B P F G Q) :
    IsProfileNewtonRound E.real A.real B.real P.real F.real G.real Q.real := by
  obtain ⟨hl, hu, hf, hg, hp, hlo, hhi⟩ := h
  have hcurv := real_mono hg
  rw [real_hpp] at hcurv
  refine ⟨?_, ?_, ?_, ?_, hcurv, ?_, ?_, ?_⟩
  · change (0 : ℝ) < P.fst
    exact_mod_cast hl
  · change (P.snd : ℝ) < 1
    exact_mod_cast hu
  · rw [real_center]
    exact hf.corners.1
  · rw [real_center]
    exact hf.corners.2
  · change (0 : ℝ) < G.fst
    exact_mod_cast hp
  · rw [← real_newtonImage]
    simpa only [real, Rat.cast_max] using (Rat.cast_le (K := ℝ)).mpr hlo
  · rw [← real_newtonImage]
    simpa only [real, Rat.cast_min] using (Rat.cast_le (K := ℝ)).mpr hhi

theorem NewtonCheck.test (h : NewtonCheck E A B P F G Q) :
    IsProfileNewtonTest E.real A.real B.real F.real G.real
      P.real.fst P.real.snd Q.real.fst Q.real.snd :=
  h.round.test

end DelaunayDirect.EndRegions.ProfileRatInterval
