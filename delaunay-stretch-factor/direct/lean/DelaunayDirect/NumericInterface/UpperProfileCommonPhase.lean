module

public import DelaunayDirect.NumericInterface.UpperProfileAffinePhase
public import DelaunayDirect.NumericInterface.UpperProfileDifferentialCover
public import DelaunayDirect.NumericInterface.UpperProfileNegativeDifferential
public import DelaunayDirect.NumericInterface.UpperProfilePhasesAndKnots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ProfilePositive

def weight (reflected : Bool) (b : ℝ) : ℝ := if reflected then sin b ^ 5 else 1

def weightSlope (reflected : Bool) (b : ℝ) : ℝ :=
  if reflected then 5 * sin b ^ 4 * cos b else 0

theorem hasDerivAt_weight (reflected : Bool) (b : ℝ) :
    HasDerivAt (weight reflected) (weightSlope reflected b) b := by
  cases reflected
  · exact hasDerivAt_const b 1
  · refine ((hasDerivAt_sin b).fun_pow 5).congr_deriv ?_
    norm_num [weightSlope]

theorem weight_mem (reflected : Bool) {b : ℝ} (hb : b ∈ Icc 0 π) :
    weight reflected b ∈ Icc (0 : ℝ) 1 := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hb.1 hb.2
  cases reflected
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨pow_nonneg hs _, pow_le_one₀ hs (sin_le_one b)⟩

def value (reflected : Bool) (b t q : ℝ) : ℝ := t + weight reflected b * (q - t)

theorem value_false (b t q : ℝ) : value false b t q = q := by
  simp [value, weight]

theorem value_true (b t q : ℝ) :
    value true b t q = -ProfileNegative.value (π - b) t (q - t) := by
  rw [value, ProfileNegative.value, sin_pi_sub]
  change t + sin b ^ 5 * (q - t) = _
  ring

end ProfilePositive

open ProfilePositive ProfileMatch ProfileGrid

namespace ODERootData

variable (R : ODERootData) {b t : ℝ}

def profilePosResidual (reflected : Bool) (z G b t q : ℝ) : ℝ :=
  (1 - t) * (R.U_star * sin (L b + z) - 1) - k b * G + weight reflected b * (q - t)

theorem profilePosResidual_eq_corner (reflected : Bool) (z b t q : ℝ) :
    R.profilePosResidual reflected z (R.combinedG z) b t q =
      R.profileCornerLHS b t z - (1 - value reflected b t q) := by
  unfold profilePosResidual profileCornerLHS value
  ring

def profilePosSlope (reflected : Bool) (z G b t q : ℝ) : ℝ :=
  (1 - t) * (R.U_star * cos (L b + z) * LSlope b) - kSlope b * G +
    weightSlope reflected b * (q - t)

theorem hasDerivAt_profilePosResidual (hb : b ∈ Ioo 0 π) (reflected : Bool) (z G t q : ℝ) :
    HasDerivAt (fun x => R.profilePosResidual reflected z G x t q)
      (R.profilePosSlope reflected z G b t q) b := by
  have hs := (((hasDerivAt_L hb).add_const z).sin.const_mul R.U_star).sub_const 1
  refine (((hs.const_mul (1 - t)).fun_sub ((hasDerivAt_k hb).mul_const G)).fun_add
    ((hasDerivAt_weight reflected b).mul_const (q - t))).congr_deriv ?_
  rw [profilePosSlope, mul_assoc R.U_star]

theorem concaveOn_profilePosResidual {I : Set ℝ} {Q : ℝ → ℝ} (hQ : ConcaveOn ℝ I Q)
    (hb : b ∈ Icc 0 π) (reflected : Bool) (z G : ℝ) :
    ConcaveOn ℝ I (fun t => R.profilePosResidual reflected z G b t (Q t)) := by
  refine ⟨hQ.1, ?_⟩
  intro x hx y hy u v hu hv huv
  have h := mul_le_mul_of_nonneg_left (hQ.2 hx hy hu hv huv) (weight_mem reflected hb).1
  simp only [profilePosResidual, smul_eq_mul, eq_sub_of_add_eq huv] at h ⊢
  linarith only [h]

def profilePhaseValue (reflected : Bool) (i : Fin 129) (j : Fin 65) (b : ℝ) : ℝ :=
  R.profilePosResidual reflected (R.profilePhase i) (R.profilePhaseG i) b
    (R.profileKnot j) (R.profileKnotValue j)

def profilePhaseSlope (reflected : Bool) (i : Fin 129) (j : Fin 65) (b : ℝ) : ℝ :=
  R.profilePosSlope reflected (R.profilePhase i) (R.profilePhaseG i) b
    (R.profileKnot j) (R.profileKnotValue j)

theorem hasDerivAt_profilePhaseValue (hb : b ∈ Ioo 0 π) (reflected : Bool)
    (i : Fin 129) (j : Fin 65) :
    HasDerivAt (R.profilePhaseValue reflected i j) (R.profilePhaseSlope reflected i j b) b :=
  R.hasDerivAt_profilePosResidual hb reflected _ _ _ _

variable {l h : ℝ} {n m : ℕ} {reflected : Bool} {i : Fin 129}

theorem exists_profilePhaseValue_eq (hlh : l ≤ h) (hs : cell l h n m ⊆ Ioo 0 π)
    (hb : b ∈ cell l h n m) (reflected : Bool) (i : Fin 129) (j : Fin 65) :
    ∃ x ∈ cell l h n m, R.profilePhaseValue reflected i j b =
      R.profilePhaseValue reflected i j (center l h n m) +
        (b - center l h n m) * R.profilePhaseSlope reflected i j x := by
  have hc : Convex ℝ (cell l h n m) := convex_Icc _ _
  have hm := center_mem hlh n m
  obtain ⟨x, hx, he⟩ := domain_mvt (fun y hy =>
    (R.hasDerivAt_profilePhaseValue (hs hy) reflected i j).hasFDerivAt.hasFDerivWithinAt)
    hc hm hb
  exact ⟨x, hc.segment_subset hm hb hx, sub_eq_iff_eq_add'.mp he⟩

def profilePhaseTest (reflected : Bool) (l h : ℝ) (n m : ℕ) (i : Fin 129) (j : Fin 65) : Prop :=
  ∀ x ∈ cell l h n m, ∀ u ∈ Icc (-(radius l h m)) (radius l h m),
    0.0001 < R.profilePhaseValue reflected i j (center l h n m) +
      u * R.profilePhaseSlope reflected i j x

section Knot

variable {j : Fin 65}

theorem profilePhaseTest_iff (hlh : l ≤ h) :
    R.profilePhaseTest reflected l h n m i j ↔
      ∀ x ∈ cell l h n m, 0.0001 < R.profilePhaseValue reflected i j (center l h n m) -
        radius l h m * |R.profilePhaseSlope reflected i j x| := by
  have hr := radius_nonneg hlh m
  have hrr := (neg_nonpos.mpr hr).trans hr
  constructor
  · intro hp x hx
    rcases le_total 0 (R.profilePhaseSlope reflected i j x) with hd | hd
    · rw [abs_of_nonneg hd, sub_eq_add_neg, ← neg_mul]
      exact hp x hx _ (left_mem_Icc.mpr hrr)
    · rw [abs_of_nonpos hd, mul_neg, sub_neg_eq_add]
      exact hp x hx _ (right_mem_Icc.mpr hrr)
  · intro hp x hx u hu
    refine (hp x hx).trans_le ?_
    rw [sub_eq_add_neg]
    refine add_le_add le_rfl (abs_le.mp ?_).1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg _)

theorem profilePhaseTest_of_bounds (hlh : l ≤ h) {B M : ℝ}
    (hc : B ≤ R.profilePhaseValue reflected i j (center l h n m))
    (hd : ∀ x ∈ cell l h n m, |R.profilePhaseSlope reflected i j x| ≤ M)
    (hp : 0.0001 < B - radius l h m * M) :
    R.profilePhaseTest reflected l h n m i j := by
  apply (R.profilePhaseTest_iff hlh).mpr
  exact fun x hx => hp.trans_le
    (sub_le_sub hc (mul_le_mul_of_nonneg_left (hd x hx) (radius_nonneg hlh m)))

theorem profilePhaseValue_gt (hlh : l ≤ h) (hs : cell l h n m ⊆ Ioo 0 π)
    (hp : R.profilePhaseTest reflected l h n m i j) (hb : b ∈ cell l h n m) :
    0.0001 < R.profilePhaseValue reflected i j b := by
  obtain ⟨x, hx, he⟩ := R.exists_profilePhaseValue_eq hlh hs hb reflected i j
  rw [he]
  exact hp x hx _ (abs_le.mp (abs_sub_center_le hb))

end Knot

def profileCommonPhaseTest (reflected : Bool) (l h : ℝ) (n m : ℕ) (i : Fin 129)
    (j : Fin 64) : Prop :=
  R.profilePhaseTest reflected l h n m i j.castSucc ∧
    R.profilePhaseTest reflected l h n m i j.succ

theorem profilePosResidual_gt_of_commonPhase {j : Fin 64} {Q : ℝ → ℝ}
    (hlh : l ≤ h) (hs : cell l h n m ⊆ Ioo 0 π)
    (hp : R.profileCommonPhaseTest reflected l h n m i j)
    (hQ : ConcaveOn ℝ (R.profileKnotCell j) Q)
    (h₀ : Q (R.profileKnot j.castSucc) = R.profileKnotValue j.castSucc)
    (h₁ : Q (R.profileKnot j.succ) = R.profileKnotValue j.succ)
    (hb : b ∈ cell l h n m) (ht : t ∈ R.profileKnotCell j) :
    0.0001 < R.profilePosResidual reflected (R.profilePhase i) (R.profilePhaseG i) b t (Q t) := by
  have hc := R.concaveOn_profilePosResidual hQ (Ioo_subset_Icc_self (hs hb)) reflected
    (R.profilePhase i) (R.profilePhaseG i)
  have hle := ht.1.trans ht.2
  refine lt_of_lt_of_le ?_ (hc.min_le_of_mem_Icc
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) ht)
  rw [h₀, h₁]
  exact lt_min (R.profilePhaseValue_gt hlh hs hp.1 hb) (R.profilePhaseValue_gt hlh hs hp.2 hb)

end ODERootData

namespace UpperTraceCert

variable {R : ODERootData} (T : UpperTraceCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) {b t : ℝ}
include T S H

theorem profilePosResidual_le (hb : b ∈ Ioo 0 π) (reflected : Bool) (i : Fin 129) (t q : ℝ) :
    R.profilePosResidual reflected (R.profilePhase i) (R.profilePhaseG i) b t q ≤
      R.profilePosResidual reflected (R.profilePhase i) (R.combinedG (R.profilePhase i)) b t q :=
  add_le_add (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (T.combinedG_le_profilePhaseG S H i) (k_pos hb).le)) le_rfl

theorem profileCornerLHS_of_commonPhase {reflected : Bool} {l h : ℝ} {n m : ℕ}
    {i : Fin 129} {j : Fin 64} {Q : ℝ → ℝ}
    (hlh : l ≤ h) (hs : cell l h n m ⊆ Ioo 0 π)
    (hp : R.profileCommonPhaseTest reflected l h n m i j)
    (hQ : ConcaveOn ℝ (R.profileKnotCell j) Q)
    (h₀ : Q (R.profileKnot j.castSucc) = R.profileKnotValue j.castSucc)
    (h₁ : Q (R.profileKnot j.succ) = R.profileKnotValue j.succ)
    (hb : b ∈ cell l h n m) (ht : t ∈ R.profileKnotCell j) :
    0.0001 < R.profileCornerLHS b t (R.profilePhase i) - (1 - value reflected b t (Q t)) := by
  rw [← R.profilePosResidual_eq_corner]
  exact (R.profilePosResidual_gt_of_commonPhase hlh hs hp hQ h₀ h₁ hb ht).trans_le
    (T.profilePosResidual_le S H (hs hb) reflected i t (Q t))

end UpperTraceCert

end DelaunayDirect
