import DelaunayDirect.EndRegions.ProfileSeriesObjective

noncomputable section
namespace DelaunayDirect.EndRegions

open Real Set
open scoped Pointwise

variable {c r b x y l u : ℝ} {J W B Q D : Set ℝ}

def profileHppRange (W B Q : Set ℝ) : Set ℝ :=
  let q := Q * Q
  let d := {1} - q
  W / (q * Q) + {2} * (B * ({1} + {3} * q) - Q * ({3} + q)) / (d * d * d)

theorem profileHpp_mem (hx : x ∈ W) (hb : b ∈ B) (hy : y ∈ Q) :
    profileHpp x b y ∈ profileHppRange W B Q := by
  have h₁ := mem_singleton (1 : ℝ)
  have h₃ := mem_singleton (3 : ℝ)
  have hq := Set.mul_mem_mul hy hy
  have hd := Set.sub_mem_sub h₁ hq
  have hn := Set.sub_mem_sub (Set.mul_mem_mul hb (Set.add_mem_add h₁ (Set.mul_mem_mul h₃ hq)))
    (Set.mul_mem_mul hy (Set.add_mem_add h₃ hq))
  rw [profileHpp, show b * (1 + 3 * y ^ 2) - 3 * y - y ^ 3 =
    b * (1 + 3 * y ^ 2) - y * (3 + y ^ 2) by ring]
  simp only [pow_succ _ 2, pow_two]
  exact Set.add_mem_add (Set.div_mem_div hx (Set.mul_mem_mul hq hy))
    (Set.div_mem_div (Set.mul_mem_mul (mem_singleton _) hn)
      (Set.mul_mem_mul (Set.mul_mem_mul hd hd) hd))

theorem profileHpp_denominators (hQ : Q ⊆ Ioo (0 : ℝ) 1) :
    let q := Q * Q
    let d := {1} - q
    q * Q ⊆ Ioi 0 ∧ d * d * d ⊆ Ioi 0 := by
  have mul {S T : Set ℝ} (hs : S ⊆ Ioi 0) (ht : T ⊆ Ioi 0) : S * T ⊆ Ioi 0 := by
    rintro _ ⟨s, hs', t, ht', rfl⟩
    change 0 < s * t
    exact mul_pos (hs hs') (ht ht')
  have hp : Q ⊆ Ioi 0 := fun _ hx => (hQ hx).1
  have hd : ({1} : Set ℝ) - Q * Q ⊆ Ioi 0 := by
    rintro _ ⟨_, rfl, _, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact sub_pos.mpr ((mul_lt_of_lt_one_right (hQ hs).1 (hQ ht).2).trans (hQ hs).2)
  exact ⟨mul (mul hp hp) hp, mul (mul hd hd) hd⟩

private lemma curvature_gap (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) (hw : u - l ≤ 0.025) :
    u * (3 + u ^ 2) < 1.1 * (1 + 3 * l ^ 2) := by
  have hu₀ := hl.trans_le hlu
  have h : u ≤ l + 0.025 := by linarith only [hw]
  refine lt_of_le_of_lt (b := (l + 0.025) * (3 + (l + 0.025) ^ 2)) (by gcongr) ?_
  have hl₁ := hlu.trans_lt hu
  have hc := pow_pos (sub_pos.mpr hl₁) 3
  ring_nf at hc ⊢
  linarith only [hc, hl₁, sq_nonneg l]

private lemma curvature_numerator (hb : B ⊆ Ioi 1.1) (hQ : Q ⊆ Icc l u)
    (hl : 0 < l) (hu : u < 1) (hw : u - l ≤ 0.025) :
    let q := Q * Q
    B * ({1} + {3} * q) - Q * ({3} + q) ⊆ Ioi 0 := by
  have hq : Q * Q ⊆ Icc (l ^ 2) (u ^ 2) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨h₁, h₂⟩ := hQ hx
    obtain ⟨h₃, h₄⟩ := hQ hy
    rw [sq, sq]
    exact ⟨mul_le_mul h₁ h₃ hl.le (hl.le.trans h₁),
      mul_le_mul h₂ h₄ (hl.le.trans h₃) (hl.le.trans (h₁.trans h₂))⟩
  rintro q _ ⟨_, ⟨b, hb', _, ⟨_, rfl, _, ⟨_, rfl, x, hx, rfl⟩, rfl⟩, rfl⟩,
    _, ⟨p, hp, _, ⟨_, rfl, y, hy, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨hpl, hpu⟩ := hQ hp
  have hu₀ := hl.trans_le (hpl.trans hpu)
  have hxb := (hq hx).1
  have hyb := (hq hy).2
  have hb₀ : 1.1 < b := hb hb'
  change 0 < b * (1 + 3 * x) - p * (3 + y)
  rw [sub_pos]
  refine lt_of_le_of_lt ?_ ((curvature_gap hl (hpl.trans hpu) hu hw).trans_le ?_)
  · have hy₀ := (sq_nonneg l).trans (hq hy).1
    gcongr
  · gcongr

theorem profileHppRange_pos (hv : W ⊆ Ioi 0) (hb : B ⊆ Ioi 1.1) (hQ : Q ⊆ Icc l u)
    (hl : 0 < l) (hu : u < 1) (hw : u - l ≤ 0.025) :
    profileHppRange W B Q ⊆ Ioi 0 := by
  obtain ⟨h₁, h₂⟩ := profileHpp_denominators (hQ.trans (Icc_subset_Ioo hl hu))
  have hn := curvature_numerator hb hQ hl hu hw
  rintro _ ⟨_, ⟨x, hx, m, hm, rfl⟩, _, ⟨_, ⟨_, rfl, y, hy, rfl⟩, d, hd, rfl⟩, rfl⟩
  change 0 < x / m + 2 * y / d
  exact add_pos (div_pos (hv hx) (h₁ hm)) (div_pos (mul_pos two_pos (hn hy)) (h₂ hd))

structure IsProfileTaylorTest (c : ℝ) (J W Q D : Set ℝ) : Prop where
  domain : Q ⊆ Ioo (0 : ℝ) 1
  deriv : profileHppRange W (profileSeriesB c J 0) Q ⊆ D
  pos : D ⊆ Ioi 0

theorem IsProfileTaylorTest.divisor (h : IsProfileTaylorTest c J W Q D)
    (hr : r ∈ J) (hx : x ∈ W) (hy : y ∈ Q) :
    profileHpp x (c * sin r) y ∈ D ∧ 0 ∉ D := by
  have hb : c * sin r ∈ profileSeriesB c J 0 :=
    Set.mul_mem_mul (mem_singleton _) (mem_image_of_mem sin hr)
  exact ⟨h.deriv (profileHpp_mem hx hb hy), fun hz => (lt_irrefl (0 : ℝ)) (h.pos hz)⟩

theorem IsProfileTaylorTest.of_bracket (hv : W ⊆ Ioi 0) (hb : ∀ r ∈ J, 1.1 < c * sin r)
    (hQ : Q ⊆ Icc l u) (hl : 0 < l) (hu : u < 1) (hw : u - l ≤ 0.025) :
    IsProfileTaylorTest c J W Q (profileHppRange W (profileSeriesB c J 0) Q) := by
  refine ⟨hQ.trans (Icc_subset_Ioo hl hu), Subset.rfl, profileHppRange_pos hv ?_ hQ hl hu hw⟩
  rintro _ ⟨_, rfl, _, ⟨s, hs, rfl⟩, rfl⟩
  exact hb s hs

end DelaunayDirect.EndRegions
