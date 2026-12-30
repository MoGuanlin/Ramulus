module

public import DelaunayDirect.UpperDirect.ExactClosure
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set
open scoped ComplexConjugate

def Z (a r : ℝ) : ℂ := (cos a : ℂ) + (sin a * r : ℝ) * Complex.I

def J (w : ℝ → ℝ → ℝ) (σ a r : ℝ) : ℝ := sin a * w a (σ * r) - a

def Δ (σ τ e b : ℝ) : ℝ := τ * sin b - σ * sin e

def markDistance (δ e b r s : ℝ) : ℝ :=
  ‖Z e r - Complex.exp (↑(-δ) * Complex.I) * Z b s‖

structure AdmissiblePair (σ τ e b : ℝ) : Prop where
  nonneg : 0 ≤ e
  lt : e < b
  le_pi : b ≤ π
  left_sign : |σ| = 1
  right_sign : |τ| = 1
  gap : |Δ σ τ e b| ≤ b - e

def PairComparison (V : ℝ) (w : ℝ → ℝ → ℝ) (σ τ e b : ℝ) : Prop :=
  ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
    J w σ e r - J w τ b s ≤ V * markDistance (Δ σ τ e b) e b r s

def LocalComparison (V : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃σ τ e b : ℝ⦄, AdmissiblePair σ τ e b → PairComparison V w σ τ e b

variable {V σ τ a e b r s : ℝ} {w : ℝ → ℝ → ℝ}

@[simp] theorem J_zero (w : ℝ → ℝ → ℝ) (σ r : ℝ) : J w σ 0 r = 0 := by simp [J]
@[simp] theorem J_pi (w : ℝ → ℝ → ℝ) (σ r : ℝ) : J w σ π r = -π := by simp [J]

theorem pairComparison_zero_iff :
    PairComparison V w σ τ 0 b ↔ PairComparison V w τ τ 0 b := by
  simp only [PairComparison, J_zero, Δ, sin_zero, mul_zero]

theorem pairComparison_pi_iff :
    PairComparison V w σ τ e π ↔ PairComparison V w σ σ e π := by
  simp only [PairComparison, J_pi, Δ, sin_pi, mul_zero]

theorem conj_Z (a r : ℝ) : conj (Z a r) = Z a (-r) := by
  simp only [Z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.ofReal_neg, neg_mul]

theorem Δ_neg (σ τ e b : ℝ) : Δ (-σ) (-τ) e b = -Δ σ τ e b := by
  simp only [Δ, neg_mul, neg_sub_neg, neg_sub]

theorem AdmissiblePair.neg (h : AdmissiblePair σ τ e b) : AdmissiblePair (-σ) (-τ) e b :=
  ⟨h.nonneg, h.lt, h.le_pi, (abs_neg σ).trans h.left_sign, (abs_neg τ).trans h.right_sign,
    by rw [Δ_neg, abs_neg]; exact h.gap⟩

theorem markDistance_neg (δ e b r s : ℝ) :
    markDistance (-δ) e b r s = markDistance δ e b (-r) (-s) := by
  unfold markDistance
  rw [← Complex.norm_conj, map_sub, map_mul, conj_Z, conj_Z, ← Complex.exp_conj, neg_neg,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

theorem PairComparison.neg (h : PairComparison V w σ τ e b) :
    PairComparison V w (-σ) (-τ) e b := by
  have hn {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : -t ∈ Icc (-1 : ℝ) 1 :=
    ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  intro r hr s hs
  rw [Δ_neg, markDistance_neg]
  simpa only [J, mul_neg, neg_mul] using h (-r) (hn hr) (-s) (hn hs)

theorem AdmissiblePair.pos_pos (he : 0 ≤ e) (heb : e < b) (hb : b ≤ π) :
    AdmissiblePair 1 1 e b := by
  refine ⟨he, heb, hb, abs_one, abs_one, ?_⟩
  simpa only [Δ, one_mul, abs_of_nonneg (sub_nonneg.mpr heb.le)] using abs_sin_sub_sin_le b e

theorem Δ_neg_pos (e b : ℝ) : Δ (-1) 1 e b = sin e + sin b := by
  rw [Δ, one_mul, neg_one_mul, sub_neg_eq_add, add_comm]

theorem admissiblePair_neg_pos_iff (he : 0 ≤ e) (heb : e < b) (hb : b ≤ π) :
    AdmissiblePair (-1) 1 e b ↔ sin e + sin b ≤ b - e := by
  have hp := add_nonneg (sin_nonneg_of_mem_Icc ⟨he, heb.le.trans hb⟩)
    (sin_nonneg_of_mem_Icc ⟨he.trans heb.le, hb⟩)
  have h : |Δ (-1) 1 e b| = sin e + sin b := by rw [Δ_neg_pos, abs_of_nonneg hp]
  exact ⟨fun p => h ▸ p.gap, fun hg =>
    ⟨he, heb, hb, (abs_neg _).trans abs_one, abs_one, h.trans_le hg⟩⟩

theorem localComparison_iff_signs :
    LocalComparison V w ↔
      (∀ ⦃e b : ℝ⦄, 0 ≤ e → e < b → b ≤ π → PairComparison V w 1 1 e b) ∧
      (∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → sin e + sin b ≤ b - e →
        PairComparison V w (-1) 1 e b) := by
  constructor
  · intro h
    exact ⟨fun _ _ he heb hb => h (.pos_pos he heb hb),
      fun _ _ he heb hb hg => h ((admissiblePair_neg_pos_iff he.le heb hb.le).mpr hg)⟩
  rintro ⟨hpp, hmp⟩
  have aux {σ e b : ℝ} (h : AdmissiblePair σ 1 e b) : PairComparison V w σ 1 e b := by
    have hp := hpp h.nonneg h.lt h.le_pi
    rcases (abs_eq zero_le_one).mp h.left_sign with rfl | rfl
    · exact hp
    rcases h.nonneg.eq_or_lt with he | he
    · subst e
      exact pairComparison_zero_iff.mpr hp
    rcases h.le_pi.eq_or_lt with hb | hb
    · subst b
      exact pairComparison_pi_iff.mpr hp.neg
    exact hmp he h.lt hb ((admissiblePair_neg_pos_iff he.le h.lt hb.le).mp h)
  intro σ τ e b h
  rcases (abs_eq zero_le_one).mp h.right_sign with rfl | rfl
  · exact aux h
  have hn := h.neg
  rw [neg_neg] at hn
  simpa only [neg_neg] using (aux hn).neg

theorem markDistance_self (a r s : ℝ) :
    markDistance 0 a a r s = |sin a| * |r - s| := by
  have h : Z a r - Z a s = ((sin a * (r - s) : ℝ) : ℂ) * Complex.I := by
    rw [Z, Z, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, ← mul_sub]
  rw [markDistance, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]

theorem Candidate.abs_sub_le (hw : Candidate V w) (ha : a ∈ Ioo 0 π)
    (hr : r ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    |w a r - w a s| ≤ V * |r - s| := by
  have h := mul_le_mul_of_nonneg_left ((hw.2.2.2 a ha).2.2 s hs r hr) (abs_nonneg (r - s))
  rw [← abs_mul, ← smul_eq_mul, sub_smul_slope, vsub_eq_sub, mul_comm _ V] at h
  exact h

theorem Z_eq_exp_sub (a r : ℝ) :
    Z a r = Complex.exp (a * Complex.I) - (sin a * (1 - r) : ℝ) * Complex.I := by
  rw [Z, Complex.exp_ofReal_mul_I, mul_sub, mul_one, Complex.ofReal_sub]
  ring

theorem markDistance_rotate (δ e b r s : ℝ) :
    markDistance δ e b r s = ‖Complex.exp (δ * Complex.I) * Z e r - Z b s‖ := by
  have h : Complex.exp (δ * Complex.I) * Complex.exp (↑(-δ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  calc
    _ = ‖Complex.exp (δ * Complex.I) *
        (Z e r - Complex.exp (↑(-δ) * Complex.I) * Z b s)‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, markDistance]
    _ = _ := by rw [mul_sub, ← mul_assoc, h, one_mul]

theorem rotated_sub_eq (e b r s : ℝ) :
    Complex.exp (↑(b - e) * Complex.I) * Z e r - Z b s =
      (((sin b * (1 - s) : ℝ) : ℂ) -
        (sin e * (1 - r) : ℝ) * Complex.exp (↑(b - e) * Complex.I)) * Complex.I := by
  rw [Z_eq_exp_sub, Z_eq_exp_sub, mul_sub, ← Complex.exp_add, ← add_mul,
    ← Complex.ofReal_add, sub_add_cancel]
  ring

theorem markDistance_span (e b r s : ℝ) :
    markDistance (b - e) e b r s = ProfileMatch.cornerDistance e b (-r) s := by
  rw [markDistance_rotate, rotated_sub_eq, norm_mul, Complex.norm_I, mul_one,
    ProfileMatch.cornerDistance, ← sub_eq_add_neg]

theorem Δ_match (hm : b - sin b = e + sin e) : Δ (-1) 1 e b = b - e := by
  rw [Δ_neg_pos]
  linarith only [hm]

theorem AdmissiblePair.matched (he : e ∈ Ioo 0 π) (hb : b ∈ Ioo e π)
    (hm : b - sin b = e + sin e) : AdmissiblePair (-1) 1 e b := by
  apply (admissiblePair_neg_pos_iff he.1.le hb.1 hb.2.le).mpr
  exact ((Δ_neg_pos e b).symm.trans (Δ_match hm)).le

theorem J_sub_J_match (w : ℝ → ℝ → ℝ) (hm : b - sin b = e + sin e) (r s : ℝ) :
    J w (-1) e r - J w 1 b s = ProfileMatch.cornerValue w e b (-r) s := by
  rw [J, J, neg_one_mul, one_mul, ProfileMatch.cornerValue]
  linarith only [hm]

theorem markDistance_match (hm : b - sin b = e + sin e) (r s : ℝ) :
    markDistance (Δ (-1) 1 e b) e b r s = √(ProfileMatch.cornerRadicand e b r s) := by
  rw [Δ_match hm, markDistance_span, ProfileMatch.cornerDistance_eq_sqrt]

theorem pairComparison_match_iff (hm : b - sin b = e + sin e) :
    PairComparison V w (-1) 1 e b ↔
      ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
        sin e * (1 + w e (-r)) + sin b * (1 - w b s) ≤
          V * √(ProfileMatch.cornerRadicand e b r s) := by
  simp only [PairComparison, J_sub_J_match w hm, ProfileMatch.cornerValue, markDistance_match hm]

theorem Corner.matched (h : Corner V w) (he : e ∈ Ioo 0 π) (hb : b ∈ Ioo e π)
    (hm : b - sin b = e + sin e) : PairComparison V w (-1) 1 e b :=
  (pairComparison_match_iff hm).mpr (h e he b hb hm)

theorem LocalComparison.corner (h : LocalComparison V w) : Corner V w :=
  fun _ he _ hb hm => (pairComparison_match_iff hm).mp (h (.matched he hb hm))

theorem localComparison_iff_corner :
    LocalComparison V w ↔
      Corner V w ∧
      (∀ ⦃e b : ℝ⦄, 0 ≤ e → e < b → b ≤ π → PairComparison V w 1 1 e b) ∧
      (∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → sin e + sin b < b - e →
        PairComparison V w (-1) 1 e b) := by
  constructor
  · intro h
    obtain ⟨hp, hn⟩ := localComparison_iff_signs.mp h
    exact ⟨h.corner, hp, fun _ _ he heb hb hg => hn he heb hb hg.le⟩
  rintro ⟨hc, hp, hn⟩
  refine localComparison_iff_signs.mpr ⟨hp, ?_⟩
  intro e b he heb hb hg
  rcases hg.lt_or_eq with h | h
  · exact hn he heb hb h
  · exact hc.matched ⟨he, heb.trans hb⟩ ⟨heb, hb⟩ (by linarith only [h])

end DelaunayDirect.SaturatedPrice
