import DelaunayDirect.EndRegions.ProfileTaylorCurvature

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Real Set
open scoped Pointwise

variable {v a b p l u l' u' : ℝ} {E A B P F G : Set ℝ}

def profileHpRange (E A B P : Set ℝ) : Set ℝ :=
  let q := P * P
  let d := {1} - q
  E * ({1} - {1} / q) / {2} - ({1} + A) / {2} +
    P * ({2} * B - {3} * P + P * q) / (d * d)

theorem profileHp_mem (hv : v ∈ E) (ha : a ∈ A) (hb : b ∈ B) (hp : p ∈ P) :
    profileHp v a b p ∈ profileHpRange E A B P := by
  have h₁ := mem_singleton (1 : ℝ)
  have h₂ := mem_singleton (2 : ℝ)
  have hq := Set.mul_mem_mul hp hp
  have hd := Set.sub_mem_sub h₁ hq
  have hw := Set.add_mem_add (Set.sub_mem_sub (Set.mul_mem_mul h₂ hb)
    (Set.mul_mem_mul (mem_singleton (3 : ℝ)) hp)) (Set.mul_mem_mul hp hq)
  simp only [profileHp, pow_succ' _ 2, pow_two]
  exact Set.add_mem_add (Set.sub_mem_sub
    (Set.div_mem_div (Set.mul_mem_mul hv (Set.sub_mem_sub h₁ (Set.div_mem_div h₁ hq))) h₂)
    (Set.div_mem_div (Set.add_mem_add h₁ ha) h₂))
    (Set.div_mem_div (Set.mul_mem_mul hp hw) (Set.mul_mem_mul hd hd))

theorem profileHp_denominators (hP : P ⊆ Ioo (0 : ℝ) 1) :
    let q := P * P
    let d := {1} - q
    q ⊆ Ioi 0 ∧ d * d ⊆ Ioi 0 := by
  have hd : ({1} : Set ℝ) - P * P ⊆ Ioi 0 := by
    rintro _ ⟨_, rfl, _, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact sub_pos.mpr ((mul_lt_of_lt_one_right (hP hx).1 (hP hy).2).trans (hP hx).2)
  constructor
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mul_pos (hP hx).1 (hP hy).1
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    change 0 < x * y
    exact mul_pos (hd hx) (hd hy)

lemma profileHp_le {v' a' b' : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hv : v' ≤ v) (ha : a' ≤ a) (hb : b ≤ b') :
    profileHp v a b p ≤ profileHp v' a' b' p := by
  have hp₀ := hp.1
  have hq : 1 - 1 / p ^ 2 ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith [profile_denom_pos hp]))
  have hv' := mul_le_mul_of_nonpos_right hv hq
  unfold profileHp
  gcongr

theorem profileHpRange_subset_Icc {v₀ v₁ a₀ a₁ b₀ b₁ : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hE : E ⊆ Icc v₀ v₁) (hA : A ⊆ Icc a₀ a₁) (hB : B ⊆ Icc b₀ b₁) :
    profileHpRange E A B {p} ⊆ Icc (profileHp v₁ a₁ b₀ p) (profileHp v₀ a₀ b₁ p) := by
  simp only [profileHpRange, singleton_mul_singleton, singleton_div_singleton,
    singleton_sub_singleton]
  simp only [div_singleton, mul_singleton, singleton_add, singleton_mul, sub_singleton,
    add_singleton, image_image]
  rintro _ ⟨_, ⟨_, ⟨v, hv, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  have lo := profileHp_le hp (hE hv).2 (hA ha).2 (hB hb).1
  have hi := profileHp_le hp (hE hv).1 (hA ha).1 (hB hb).2
  simpa only [profileHp, pow_succ' _ 2, pow_two] using mem_Icc.mpr ⟨lo, hi⟩

inductive IsProfileBisection (E A B : Set ℝ) (Z : ℕ → Set ℝ) : ℕ → ℝ → ℝ → Prop
  | start (lo : profileHpRange E A B {1 / 16} ⊆ Iio 0)
      (hi : profileHpRange E A B {3 / 4} ⊆ Ioi 0) :
      IsProfileBisection E A B Z 0 (1 / 16) (3 / 4)
  | lower {n : ℕ} {l u : ℝ} (prev : IsProfileBisection E A B Z n l u)
      (round : profileHpRange E A B {(l + u) / 2} ⊆ Z n) (neg : Z n ⊆ Iio 0) :
      IsProfileBisection E A B Z (n + 1) ((l + u) / 2) u
  | upper {n : ℕ} {l u : ℝ} (prev : IsProfileBisection E A B Z n l u)
      (round : profileHpRange E A B {(l + u) / 2} ⊆ Z n) (pos : Z n ⊆ Ioi 0) :
      IsProfileBisection E A B Z (n + 1) l ((l + u) / 2)

variable {Z : ℕ → Set ℝ} {n : ℕ}

theorem IsProfileBisection.signs (h : IsProfileBisection E A B Z n l u) :
    0 < l ∧ l < u ∧ u < 1 ∧
      profileHpRange E A B {l} ⊆ Iio 0 ∧ profileHpRange E A B {u} ⊆ Ioi 0 := by
  induction h with
  | start lo hi => exact ⟨by norm_num, by norm_num, by norm_num, lo, hi⟩
  | lower _ round neg ih =>
    obtain ⟨hl, hlu, hu, _, hi⟩ := ih
    exact ⟨by linarith, by linarith, hu, round.trans neg, hi⟩
  | upper _ round pos ih =>
    obtain ⟨hl, hlu, hu, lo, _⟩ := ih
    exact ⟨hl, by linarith, by linarith, lo, round.trans pos⟩

theorem IsProfileBisection.width (h : IsProfileBisection E A B Z n l u) :
    u - l = (11 / 16) / 2 ^ n := by
  induction h with
  | start => norm_num
  | lower _ _ _ ih | upper _ _ _ ih =>
    rw [pow_succ, div_mul_eq_div_div, ← ih]
    ring

theorem IsProfileBisection.mem (h : IsProfileBisection E A B Z n l u)
    (hv : v ∈ E) (ha : a ∈ A) (hb : b ∈ B) (hv₀ : 0 < v) (hb₀ : 1 < b) :
    profileP v a b ∈ Ioo l u := by
  obtain ⟨hl, hlu, hu, lo, hi⟩ := h.signs
  apply (profileP_mem_Ioo_iff hv₀ hb₀ ⟨hl, hlu.trans hu⟩ ⟨hl.trans hlu, hu⟩).mpr
  exact ⟨lo (profileHp_mem hv ha hb (mem_singleton _)),
    hi (profileHp_mem hv ha hb (mem_singleton _))⟩

structure IsProfileNewtonTest (E A B F G : Set ℝ) (l u l' u' : ℝ) : Prop where
  domain : Icc l u ⊆ Ioo (0 : ℝ) 1
  numerator : profileHpRange E A B {(l + u) / 2} ⊆ F
  curvature : profileHppRange E B (Icc l u) ⊆ G
  pos : G ⊆ Ioi 0
  update : Icc l u ∩ ({(l + u) / 2} - F / G) ⊆ Icc l' u'

namespace IsProfileNewtonTest

variable (h : IsProfileNewtonTest E A B F G l u l' u')

include h

lemma image {q : ℝ} (hv : v ∈ E) (ha : a ∈ A) (hb : b ∈ B) (hq : q ∈ Icc l u) :
    let m := (l + u) / 2
    let g := profileHpp v b q
    0 < g ∧ m - profileHp v a b m / g ∈ ({m} - F / G) := by
  have hg := h.curvature (profileHpp_mem hv hb hq)
  have hf := h.numerator (profileHp_mem hv ha hb (mem_singleton _))
  exact ⟨h.pos hg, Set.sub_mem_sub (mem_singleton _) (Set.div_mem_div hf hg)⟩

theorem mem (hv : v ∈ E) (ha : a ∈ A) (hb : b ∈ B) (hv₀ : 0 < v) (hb₀ : 1 < b)
    (hp : profileP v a b ∈ Icc l u) : profileP v a b ∈ Icc l' u' := by
  have hm : (l + u) / 2 ∈ Icc l u := by
    constructor <;> linarith only [hp.1, hp.2]
  obtain ⟨hold, q, hq, he⟩ := profileP_mem_newton hv₀ hb₀ h.domain hp hm
  refine h.update ⟨hold, ?_⟩
  rw [← he]
  exact (h.image hv ha hb hq).2

end IsProfileNewtonTest

variable {t : ℝ} {L U : ℕ → ℝ}

structure IsProfileEntryIsolation (t : ℝ) (E A B : Set ℝ) (Z : ℕ → Set ℝ)
    (L U : ℕ → ℝ) : Prop where
  cos_mem : profileRef * cos t ∈ A
  sin_mem : profileRef * sin t ∈ B
  pos : E ⊆ Ioi 0
  regular : B ⊆ Ioi 1
  bisect : ∃ n l u, n ≤ 10 ∧ IsProfileBisection E A B Z n l u ∧
    (n < 10 → profileHpRange E A B {(l + u) / 2} ⊆ Z n ∧ 0 ∈ Z n) ∧
    Icc l u ⊆ Icc (L 0) (U 0)
  newton : ∀ i < 6, ∃ F G, IsProfileNewtonTest E A B F G (L i) (U i) (L (i + 1)) (U (i + 1))

theorem IsProfileEntryIsolation.mapsTo (h : IsProfileEntryIsolation t E A B Z L U) :
    MapsTo (odeP profileRef t) E (Icc (L 6) (U 6)) := by
  intro v hv
  have hv₀ : 0 < v := h.pos hv
  have hb₀ : 1 < profileRef * sin t := h.regular h.sin_mem
  suffices ∀ i ≤ 6, odeP profileRef t v ∈ Icc (L i) (U i) from this 6 le_rfl
  intro i hi
  induction i with
  | zero =>
    obtain ⟨_, _, _, _, hs, _, h₀⟩ := h.bisect
    exact h₀ (Ioo_subset_Icc_self (hs.mem hv h.cos_mem h.sin_mem hv₀ hb₀))
  | succ i ih =>
    obtain ⟨_, _, hn⟩ := h.newton i hi
    exact hn.mem hv h.cos_mem h.sin_mem hv₀ hb₀ (ih (Nat.le_of_succ_le hi))

end DelaunayDirect.EndRegions
