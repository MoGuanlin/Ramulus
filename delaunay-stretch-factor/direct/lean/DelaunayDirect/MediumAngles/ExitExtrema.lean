import DelaunayDirect.MediumAngles.ExitAngle
import DelaunayDirect.MediumAngles.EndMinimum
import DelaunayDirect.MediumAngles.TrialSupport
import DelaunayDirect.MediumAngles.CentralFace

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

def exitOrientation (M : MatchingRootBounds) (φ A : ℝ) : ℝ := π - φ - A + exitAngle M A

def exitInterval (M : MatchingRootBounds) (A : ℝ) : Set ℝ :=
  Icc (exitAngle M A) (π - exitAngle M A)

variable {M : MatchingRootBounds} (P : ProfileBounds M) {A t : ℝ}

def exitCost (φ u A y : ℝ) : ℝ :=
  k P y (exitAngle M A) + M.C_circ * trialHeight φ u A * sin (exitOrientation M φ A - y)

def exitMinimum (φ u A : ℝ) : ℝ :=
  sInf (exitCost P φ u A '' exitInterval M A)

def exitCandidate (φ u A y : ℝ) : ℝ :=
  (A - P_pi2 + M.C_circ * cos A * sin φ + exitCost P φ u A y) / sin A

def exitL (φ u A : ℝ) : ℝ :=
  (A - P_pi2 + M.C_circ * cos A * sin φ + exitMinimum P φ u A) / sin A

def lowerExit (φ u t : ℝ) : ℝ := sSup (exitL P φ u '' Icc t (F M))

def upperExit (φ u t : ℝ) : ℝ := -lowerExit P φ (-u) (π - t)

theorem supplement_mem_middle (ht : t ∈ Icc (T M) (F M)) : π - t ∈ Icc (T M) (F M) :=
  ⟨le_sub_comm.mp ht.2, sub_le_sub_left ht.1 _⟩

theorem exitAngle_lt_pi_sub (hA : A ∈ Icc (T M) (F M)) :
    exitAngle M A < π - exitAngle M A := by
  have hf := (end_acute (exitAngle_mem hA)).2
  unfold P_pi2 at hf
  linarith only [hf]

theorem exitMinimum_eq_KEnd (φ u A : ℝ) :
    exitMinimum P φ u A =
      KEnd P (exitOrientation M φ A) (exitAngle M A) (-trialHeight φ u A) := by
  unfold exitMinimum exitInterval exitCost KEnd
  simp only [mul_neg, neg_mul, sub_neg_eq_add]

theorem exitMinimum_isLeast (φ u : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    IsLeast (exitCost P φ u A '' exitInterval M A) (exitMinimum P φ u A) := by
  rw [exitMinimum_eq_KEnd]
  unfold exitCost exitInterval
  simpa only [mul_neg, neg_mul, sub_neg_eq_add] using
    KEnd_isLeast P (exitOrientation M φ A) (-trialHeight φ u A) (end_acute (exitAngle_mem hA)).2.le

theorem exitCandidate_eq_exitL_iff (φ u y : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    exitCandidate P φ u A y = exitL P φ u A ↔ exitCost P φ u A y = exitMinimum P φ u A := by
  rw [exitCandidate, exitL, div_left_inj₀ (middle_sin_pos hA).ne', add_right_inj]

theorem exitL_isLeast (φ u : ℝ) (hA : A ∈ Icc (T M) (F M)) :
    IsLeast (exitCandidate P φ u A '' exitInterval M A) (exitL P φ u A) := by
  have hm := exitMinimum_isLeast P φ u hA
  obtain ⟨y, hy, he⟩ := hm.1
  refine ⟨⟨y, hy, (exitCandidate_eq_exitL_iff P φ u y hA).mpr he⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact div_le_div_of_nonneg_right (add_le_add_right (hm.2 (mem_image_of_mem _ hz)) _)
    (middle_sin_pos hA).le

private def rescale (l r : ℝ) (q : Icc (0 : ℝ) 1) : ℝ := l + q.val * (r - l)

private theorem range_rescale {l r : ℝ} (h : l ≤ r) :
    range (rescale l r) = Icc l r := by
  rw [← segment_eq_Icc h, segment_eq_image', image_eq_range]
  rfl

private theorem rescale_image (g : ℝ → ℝ) {l r : ℝ} (h : l ≤ r) :
    (fun q => g (rescale l r q)) '' univ = g '' Icc l r := by
  rw [image_univ, range_comp' g (rescale l r), range_rescale h]

section

variable {X : Type*} [TopologicalSpace X] {φ u A t y : X → ℝ}

theorem exitCost_continuous (hφ : Continuous φ) (hu : Continuous u) (hA : Continuous A)
    (hy : Continuous y) (hm : ∀ x, A x ∈ Icc (T M) (F M)) :
    Continuous (fun x => exitCost P (φ x) (u x) (A x) (y x)) := by
  have hf := (exitAngle_continuous M).comp_continuous hA hm
  have hB := (B_continuous P).comp hy
  unfold exitCost k trialHeight exitOrientation
  fun_prop

theorem exitMinimum_continuous (hφ : Continuous φ) (hu : Continuous u) (hA : Continuous A)
    (hm : ∀ x, A x ∈ Icc (T M) (F M)) :
    Continuous (fun x => exitMinimum P (φ x) (u x) (A x)) := by
  let f := fun x => exitAngle M (A x)
  let g (x : X) (q : Icc (0 : ℝ) 1) :=
    exitCost P (φ x) (u x) (A x) (rescale (f x) (π - f x) q)
  have hf : Continuous f := (exitAngle_continuous M).comp_continuous hA hm
  have hg : Continuous ↿g := by
    refine exitCost_continuous P (hφ.comp continuous_fst) (hu.comp continuous_fst)
      (hA.comp continuous_fst) ?_ (fun x => hm x.1)
    unfold rescale
    fun_prop
  refine (isCompact_univ.continuous_sInf (f := g) hg).congr fun x => ?_
  exact congrArg sInf (rescale_image _ (exitAngle_lt_pi_sub (hm x)).le)

theorem exitL_continuous (hφ : Continuous φ) (hu : Continuous u) (hA : Continuous A)
    (hm : ∀ x, A x ∈ Icc (T M) (F M)) :
    Continuous (fun x => exitL P (φ x) (u x) (A x)) := by
  have hc := exitMinimum_continuous P hφ hu hA hm
  unfold exitL
  exact (Continuous.add (by fun_prop) hc).div (continuous_sin.comp hA)
    (fun x => (middle_sin_pos (hm x)).ne')

theorem lowerExit_continuous (hφ : Continuous φ) (hu : Continuous u) (ht : Continuous t)
    (hm : ∀ x, t x ∈ Icc (T M) (F M)) :
    Continuous (fun x => lowerExit P (φ x) (u x) (t x)) := by
  let g (x : X) (q : Icc (0 : ℝ) 1) := exitL P (φ x) (u x) (rescale (t x) (F M) q)
  have hg : Continuous ↿g := by
    refine exitL_continuous P (A := fun x : X × Icc (0 : ℝ) 1 => rescale (t x.1) (F M) x.2)
      (hφ.comp continuous_fst) (hu.comp continuous_fst) ?_ ?_
    · unfold rescale
      fun_prop
    · intro x
      apply Icc_subset_Icc_left (hm x.1).1
      rw [← range_rescale (hm x.1).2]
      exact mem_range_self _
  refine (isCompact_univ.continuous_sSup (f := g) hg).congr fun x => ?_
  exact congrArg sSup (rescale_image (exitL P (φ x) (u x)) (hm x).2)

theorem upperExit_continuous (hφ : Continuous φ) (hu : Continuous u) (ht : Continuous t)
    (hm : ∀ x, t x ∈ Icc (T M) (F M)) :
    Continuous (fun x => upperExit P (φ x) (u x) (t x)) :=
  (lowerExit_continuous P hφ hu.neg (continuous_const.sub ht)
    (fun x => supplement_mem_middle (hm x))).neg

end

theorem exitL_continuousOn (φ u : ℝ) : ContinuousOn (exitL P φ u) (Icc (T M) (F M)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact exitL_continuous P continuous_const continuous_const continuous_subtypeVal
    (fun x => x.property)

theorem lowerExit_isGreatest (φ u : ℝ) (ht : t ∈ Icc (T M) (F M)) :
    IsGreatest (exitL P φ u '' Icc t (F M)) (lowerExit P φ u t) := by
  have hc := (exitL_continuousOn P φ u).mono (Icc_subset_Icc_left ht.1)
  exact (isCompact_Icc.image_of_continuousOn hc).isGreatest_sSup
    ((nonempty_Icc.mpr ht.2).image _)

theorem upperExit_isLeast (φ u : ℝ) (ht : t ∈ Icc (T M) (F M)) :
    IsLeast ((fun A => -exitL P φ (-u) A) '' Icc (π - t) (F M)) (upperExit P φ u t) := by
  have hm := lowerExit_isGreatest P φ (-u) (supplement_mem_middle ht)
  obtain ⟨A, hA, he⟩ := hm.1
  refine ⟨⟨A, hA, congrArg Neg.neg he⟩, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  exact neg_le_neg (hm.2 (mem_image_of_mem _ hB))

theorem lowerExit_F (φ u : ℝ) : lowerExit P φ u (F M) = exitL P φ u (F M) := by
  simp [lowerExit]

theorem upperExit_T (φ u : ℝ) : upperExit P φ u (T M) = -exitL P φ (-u) (F M) :=
  congrArg Neg.neg (lowerExit_F P φ (-u))

end

end DelaunayDirect.MediumAngles
