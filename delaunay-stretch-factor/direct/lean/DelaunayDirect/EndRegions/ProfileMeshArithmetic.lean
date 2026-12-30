import DelaunayDirect.EndRegions.ProfileDerivatives
import Mathlib.Algebra.Order.Interval.Basic

noncomputable section
namespace DelaunayDirect.EndRegions

open Real

abbrev ProfileInterval := NonemptyInterval ℝ

structure ProfileMeshData where
  vt : ProfileInterval
  cosine : ProfileInterval
  sine : ProfileInterval
  a : ProfileInterval
  b : ProfileInterval
  pt : ProfileInterval
  ht : ProfileInterval
  z : ProfileInterval
  zz : ProfileInterval
  zp : ProfileInterval

namespace ProfileInterval

open NonemptyInterval

variable {X Y W : ProfileInterval} {x y : ℝ}

lemma widen (h : X ≤ Y) (hx : x ∈ X) : x ∈ Y :=
  ⟨h.1.trans hx.1, hx.2.trans h.2⟩

lemma mem_add (hx : x ∈ X) (hy : y ∈ Y) : x + y ∈ X + Y :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

def magnitude (X : ProfileInterval) : ℝ := max (-X.fst) X.snd

lemma abs_le_magnitude (hx : x ∈ X) : |x| ≤ magnitude X :=
  abs_le.mpr ⟨neg_le.mp ((neg_le_neg hx.1).trans (le_max_left _ _)),
    hx.2.trans (le_max_right _ _)⟩

lemma magnitude_nonneg (X : ProfileInterval) : 0 ≤ magnitude X :=
  (abs_nonneg X.fst).trans (abs_le_magnitude (X := X) ⟨le_rfl, X.fst_le_snd⟩)

def mul (X Y : ProfileInterval) : ProfileInterval :=
  (pure (X.fst * Y.fst) ⊔ pure (X.fst * Y.snd)) ⊔
  (pure (X.snd * Y.fst) ⊔ pure (X.snd * Y.snd))

private lemma between_mul (hy : y ∈ Y) (hl : x * Y.fst ∈ W) (hu : x * Y.snd ∈ W) :
    x * y ∈ W := by
  rcases le_total 0 x with h | h
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left hy.1 h),
      (mul_le_mul_of_nonneg_left hy.2 h).trans hu.2⟩
  · exact ⟨hu.1.trans (mul_le_mul_of_nonpos_left hy.2 h),
      (mul_le_mul_of_nonpos_left hy.1 h).trans hl.2⟩

theorem mem_mul (hx : x ∈ X) (hy : y ∈ Y) : x * y ∈ mul X Y := by
  have row (s : ℝ) : s * y ∈ pure (s * Y.fst) ⊔ pure (s * Y.snd) :=
    between_mul hy (widen le_sup_left (mem_pure_self _)) (widen le_sup_right (mem_pure_self _))
  rw [mul_comm]
  apply between_mul hx
  · rw [mul_comm]
    exact widen le_sup_left (row X.fst)
  · rw [mul_comm]
    exact widen le_sup_right (row X.snd)

def recip (X : ProfileInterval) : ProfileInterval :=
  pure (1 / X.snd) ⊔ pure (1 / X.fst)

lemma mem_recip (hx : x ∈ X) (h : 0 < X.fst) : 1 / x ∈ recip X :=
  ⟨(min_le_left _ _).trans (one_div_le_one_div_of_le (h.trans_le hx.1) hx.2),
    (one_div_le_one_div_of_le h hx.1).trans (le_max_right _ _)⟩

lemma mem_quot (hx : x ∈ X) (hy : y ∈ Y) (h : 0 < Y.fst) : x / y ∈ mul X (recip Y) := by
  simpa only [← mul_div_assoc, mul_one] using mem_mul hx (mem_recip hy h)

def half (X : ProfileInterval) : ProfileInterval :=
  ⟨(X.fst / 2, X.snd / 2), div_le_div_of_nonneg_right X.fst_le_snd zero_le_two⟩

lemma mem_half (hx : x ∈ X) : x / 2 ∈ half X :=
  ⟨div_le_div_of_nonneg_right hx.1 zero_le_two, div_le_div_of_nonneg_right hx.2 zero_le_two⟩

variable {V A B P Co Si Z : ProfileInterval} {v a b p r z : ℝ}

theorem denom_pos (hl : 0 < P.fst) (hu : P.snd < 1) : 0 < (1 - mul P P).fst := by
  have h := P.fst_le_snd
  rw [fst_sub, fst_one, sub_pos]
  simp only [mul, snd_sup, pure_snd, sup_lt_iff]
  exact ⟨⟨(mul_lt_of_lt_one_right hl (h.trans_lt hu)).trans (h.trans_lt hu),
    (mul_lt_of_lt_one_right hl hu).trans (h.trans_lt hu)⟩,
    ⟨(mul_lt_of_lt_one_right (hl.trans_le h) (h.trans_lt hu)).trans hu,
    (mul_lt_of_lt_one_right (hl.trans_le h) hu).trans hu⟩⟩

def obj (V A B P : ProfileInterval) : ProfileInterval :=
  let q := mul P P
  half (mul V (P + recip P)) - half (mul P (1 + A)) +
    mul (mul q (B - P)) (recip (1 - q))

theorem mem_obj (hv : v ∈ V) (ha : a ∈ A) (hb : b ∈ B) (hp : p ∈ P)
    (hl : 0 < P.fst) (hu : P.snd < 1) : profileH v a b p ∈ obj V A B P := by
  have hq := mem_mul hp hp
  have h₁ := mem_half (mem_mul hv (mem_add hp (mem_recip hp hl)))
  have h₂ := mem_half (mem_mul hp (mem_add one_mem_one ha))
  rw [profileH, pow_two]
  exact mem_add (sub_mem_sub _ _ h₁ h₂) (mem_quot (mem_mul hq (sub_mem_sub _ _ hb hp))
    (sub_mem_sub _ _ one_mem_one hq) (denom_pos hl hu))

def sensitivity (P Co Si Z : ProfileInterval) : ProfileInterval :=
  let q := mul P P
  let hv := half (P + recip P)
  let hc := half (mul (-P) Co) + mul (mul q Si) (recip (1 - q))
  mul hv Z + hc

theorem mem_sensitivity (hp : p ∈ P) (hc : cos r ∈ Co) (hs : sin r ∈ Si) (hz : z ∈ Z)
    (hl : 0 < P.fst) (hu : P.snd < 1) :
    profileHv p * z + profileHc r p ∈ sensitivity P Co Si Z := by
  have hq := mem_mul hp hp
  have hv := mem_half (mem_add hp (mem_recip hp hl))
  have h₁ := mem_half (mem_mul (neg_mem_neg P p hp) hc)
  rw [profileHv, profileHc, pow_two]
  exact mem_add (mem_mul hv hz) (mem_add h₁ (mem_quot (mem_mul hq hs)
    (sub_mem_sub _ _ one_mem_one hq) (denom_pos hl hu)))

end ProfileInterval

open Set

structure IsProfileTrigBounds (t u : ℝ) (Co Si : ProfileInterval) : Prop where
  start : 0 ≤ t
  stop : u ≤ π
  cosLo : Co.fst ≤ cos u
  cosHi : cos t ≤ Co.snd
  sinLeft : sin t ∈ Si
  sinRight : sin u ∈ Si
  peak : π / 2 ∈ Icc t u → 1 ≤ Si.snd

variable {t u : ℝ} {Co Si : ProfileInterval}

lemma IsProfileTrigBounds.cosine (h : IsProfileTrigBounds t u Co Si) :
    cos '' Icc t u ⊆ (Co : Set ℝ) := by
  rintro _ ⟨r, ⟨hl, hu⟩, rfl⟩
  exact ⟨h.cosLo.trans (cos_le_cos_of_nonneg_of_le_pi (h.start.trans hl) h.stop hu),
    (cos_le_cos_of_nonneg_of_le_pi h.start (hu.trans h.stop) hl).trans h.cosHi⟩

lemma IsProfileTrigBounds.sine (h : IsProfileTrigBounds t u Co Si) :
    sin '' Icc t u ⊆ (Si : Set ℝ) := by
  rintro _ ⟨r, ⟨hl, hu⟩, rfl⟩
  have left {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π / 2) (hxy : x ≤ y) : sin x ≤ sin y :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy hxy
  have right {x y : ℝ} (hx : π / 2 ≤ x) (hy : y ≤ π) (hxy : x ≤ y) : sin y ≤ sin x := by
    rw [← sin_pi_sub x, ← sin_pi_sub y]
    exact left (by linarith) (by linarith) (by linarith)
  constructor
  · rcases le_total r (π / 2) with hr | hr
    · exact h.sinLeft.1.trans (left h.start hr hl)
    · exact h.sinRight.1.trans (right hr h.stop hu)
  · rcases le_total (π / 2) t with ht | ht
    · exact (right ht (hu.trans h.stop) hl).trans h.sinLeft.2
    rcases le_total u (π / 2) with he | he
    · exact (left (h.start.trans hl) he hu).trans h.sinRight.2
    exact (sin_le_one r).trans (h.peak ⟨ht, he⟩)

end DelaunayDirect.EndRegions
