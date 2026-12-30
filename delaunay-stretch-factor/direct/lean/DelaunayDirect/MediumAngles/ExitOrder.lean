import DelaunayDirect.MediumAngles.ExitExtrema

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {A B₁ φ r t : ℝ}

def exitD (A r : ℝ) : ℝ := exitDExpr P A (exitAngle M A) r

theorem exitD_eq (A r : ℝ) :
    exitD P A r = 1 - M.C_circ * cos r + 2 * exitRatio M A * G P (exitCoord M A r) :=
  rfl

theorem exitCoord_involutive (M : MatchingRootBounds) (A : ℝ) :
    Function.Involutive (exitCoord M A) := by
  intro x
  unfold exitCoord
  ring

theorem exitOrientation_sub (M : MatchingRootBounds) (φ A y : ℝ) :
    exitOrientation M φ A - y = exitCoord M A y - φ := by
  unfold exitOrientation exitCoord exitShift
  ring

theorem exitCandidate_coord (φ u r : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    exitCandidate P φ u A (exitCoord M A r) =
      exitD P A r + rawLoss M.C_circ φ r * cot A + M.C_circ * u * sin (r - φ) := by
  have hy : exitCoord M A r - exitAngle M A = π - (A + r) := by
    unfold exitCoord exitShift
    ring
  have hr : sin r = sin (r - φ) * cos φ + cos (r - φ) * sin φ := by
    rw [← sin_add, sub_add_cancel]
  have hs := (middle_sin_pos hA).ne'
  rw [exitCandidate, exitCost, ← untiltedK_saturation, untiltedK, one_mul, sub_sub P_pi2,
    exitAngle_eq hA, hy, sin_pi_sub, sin_add A r, hr, exitOrientation_sub,
    exitCoord_involutive M A r, trialHeight, exitD_eq, exitRatio, rawLoss,
    ← cos_neg (φ - r), neg_sub, cot_eq_cos_div_sin]
  field_simp
  ring

theorem exitCandidate_eq (φ u y : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    let r := exitCoord M A y
    let θ := r - φ
    exitCandidate P φ u A y =
      exitD P A r + M.C_circ * (1 - cos θ) * sin φ * cot A + M.C_circ * u * sin θ := by
  have he := exitCandidate_coord P φ u (exitCoord M A y) hA
  rw [exitCoord_involutive M A y, rawLoss, ← cos_neg (φ - exitCoord M A y), neg_sub] at he
  exact he

theorem exitCoord_image (M : MatchingRootBounds) (A : ℝ) :
    exitCoord M A '' exitInterval M A = Icc (2 * exitAngle M A - A) (π - A) := by
  have he : exitCoord M A = fun y => π - exitShift M A - y :=
    funext fun _ => sub_right_comm ..
  rw [he, exitInterval, image_const_sub_Icc, exitShift]
  congr 1 <;> ring

theorem exitCoord_mem_iff (M : MatchingRootBounds) (A r : ℝ) :
    exitCoord M A r ∈ exitInterval M A ↔ r ∈ Icc (2 * exitAngle M A - A) (π - A) := by
  rw [← exitCoord_image]
  refine ⟨fun h => ⟨_, h, exitCoord_involutive M A r⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rwa [exitCoord_involutive M A y]

theorem exitCoord_mem (hA : A ∈ Icc (T M) (F M)) (hr : r ∈ Icc 0 (T M)) :
    exitCoord M A r ∈ exitInterval M A :=
  (exitCoord_mem_iff M A r).mpr
    (Icc_subset_Icc (sub_nonpos.mpr (two_exitAngle_lt hA).le) (le_sub_comm.mp hA.2) hr)

theorem ClampsSign.grid (H : ClampsSign P) (hA : A ∈ Icc (T M) (F M))
    (hB : B₁ ∈ Icc (T M) (F M)) (hs : π ≤ A + B₁) :
    ∃ i ∈ Icc (65 : ℕ) 100,
      let r := (i : ℝ) * T M / 100
      exitD P A r + exitD P B₁ r < 0 := by
  obtain ⟨hf, ef⟩ := exitAngle_spec hA
  obtain ⟨hg, eg⟩ := exitAngle_spec hB
  rcases le_total A B₁ with h | h
  · exact H A hA B₁ hB h hs _ hf ef _ hg eg
  obtain ⟨i, hi, hd⟩ := H B₁ hB A hA h ((add_comm A B₁) ▸ hs) _ hg eg _ hf ef
  refine ⟨i, hi, ?_⟩
  dsimp only
  rw [add_comm]
  exact hd

theorem ClampsSign.common (H : ClampsSign P) (hA : A ∈ Icc (T M) (F M))
    (hB : B₁ ∈ Icc (T M) (F M)) (hs : π ≤ A + B₁) :
    ∃ r ∈ Icc 0 (T M), exitD P A r + exitD P B₁ r < 0 := by
  obtain ⟨i, hi, hd⟩ := H.grid P hA hB hs
  refine ⟨(i : ℝ) * T M / 100, ?_, hd⟩
  have ht := (T_acute M).1
  refine ⟨by positivity, (div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr ?_⟩
  rw [mul_comm (T M)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.2) ht.le

theorem cot_add_nonpos (hA : A ∈ Icc (T M) (F M)) (hB : B₁ ∈ Icc (T M) (F M))
    (hs : π ≤ A + B₁) : cot A + cot B₁ ≤ 0 := by
  have hc := cot_antitone (middle_subset_open M (supplement_mem_middle hB))
    (middle_subset_open M hA) (sub_le_iff_le_add.mpr hs)
  rw [cot_eq_cos_div_sin (π - B₁), cos_pi_sub, sin_pi_sub, neg_div, ← cot_eq_cos_div_sin] at hc
  exact le_neg_iff_add_nonpos_right.mp hc

theorem exitCandidate_add (φ u r : ℝ) (hA : A ∈ Icc (T M) (F M))
    (hB : B₁ ∈ Icc (T M) (F M)) :
    exitCandidate P φ u A (exitCoord M A r) + exitCandidate P φ (-u) B₁ (exitCoord M B₁ r) =
      exitD P A r + exitD P B₁ r + rawLoss M.C_circ φ r * (cot A + cot B₁) := by
  rw [exitCandidate_coord P φ u r hA, exitCandidate_coord P φ (-u) r hB]
  ring

theorem exitL_add_le (hφ : φ ∈ Icc 0 π) (u : ℝ) (hA : A ∈ Icc (T M) (F M))
    (hB : B₁ ∈ Icc (T M) (F M)) (hs : π ≤ A + B₁) (hr : r ∈ Icc 0 (T M)) :
    exitL P φ u A + exitL P φ (-u) B₁ ≤ exitD P A r + exitD P B₁ r := by
  have ha := (exitL_isLeast P φ u hA).2 (mem_image_of_mem _ (exitCoord_mem hA hr))
  have hb := (exitL_isLeast P φ (-u) hB).2 (mem_image_of_mem _ (exitCoord_mem hB hr))
  refine (add_le_add ha hb).trans ?_
  rw [exitCandidate_add P φ u r hA hB]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (rawLoss_nonneg (C_pos M).le hφ r) (cot_add_nonpos hA hB hs))

theorem exitL_add_neg (H : ClampsSign P) (hφ : φ ∈ Icc 0 π) (u : ℝ)
    (hA : A ∈ Icc (T M) (F M)) (hB : B₁ ∈ Icc (T M) (F M)) (hs : π ≤ A + B₁) :
    exitL P φ u A + exitL P φ (-u) B₁ < 0 := by
  obtain ⟨r, hr, hd⟩ := H.common P hA hB hs
  exact (exitL_add_le P hφ u hA hB hs hr).trans_lt hd

theorem lowerExit_lt_upperExit (H : ClampsSign P) (hφ : φ ∈ Icc 0 π) (u : ℝ)
    (ht : t ∈ Icc (T M) (F M)) : lowerExit P φ u t < upperExit P φ u t := by
  obtain ⟨A, hA, he⟩ := (lowerExit_isGreatest P φ u ht).1
  obtain ⟨B₁, hB, hf⟩ := (upperExit_isLeast P φ u ht).1
  rw [← he, ← hf, lt_neg_iff_add_neg]
  exact exitL_add_neg P H hφ u (Icc_subset_Icc_left ht.1 hA)
    (Icc_subset_Icc_left (supplement_mem_middle ht).1 hB) (by linarith only [hA.1, hB.1])

theorem lowerExit_le_upperExit (H : ClampsSign P) (hφ : φ ∈ Icc 0 π) (u : ℝ)
    (ht : t ∈ Icc (T M) (F M)) : lowerExit P φ u t ≤ upperExit P φ u t :=
  (lowerExit_lt_upperExit P H hφ u ht).le

end

end DelaunayDirect.MediumAngles
