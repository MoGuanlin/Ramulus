import DelaunayDirect.EndRegions.ProfileRowTimes

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set ProfileRatInterval

lemma IsProfileTrigBounds.restrict {l r t u : ℝ} {Co Si : ProfileInterval}
    (h : IsProfileTrigBounds l r Co Si) (ht : t ∈ Icc l r) (hu : u ∈ Icc l r) :
    IsProfileTrigBounds t u Co Si :=
  ⟨h.start.trans ht.1, hu.2.trans h.stop, (h.cosine (mem_image_of_mem cos hu)).1,
    (h.cosine (mem_image_of_mem cos ht)).2, h.sine (mem_image_of_mem sin ht),
    h.sine (mem_image_of_mem sin hu), fun hp => h.peak (Icc_subset_Icc ht.1 hu.2 hp)⟩

namespace ProfileRatInterval

variable {T Co Si : ProfileRatInterval} {peak : Prop}

abbrev TrigCheck (T Co Si : ProfileRatInterval) (peak : Prop) : Prop :=
  Co.fst ≤ cosLo T.snd ∧ cosHi T.fst ≤ Co.snd ∧
  Si.fst ≤ sinLo T.fst ∧ sinHi T.fst ≤ Si.snd ∧
  Si.fst ≤ sinLo T.snd ∧ sinHi T.snd ≤ Si.snd ∧ (peak → 1 ≤ Si.snd)

theorem TrigCheck.bounds (h : TrigCheck T Co Si peak) (hd : 0 < T.fst ∧ T.snd ≤ 3)
    (hp : π / 2 ∈ T.real → peak) :
    IsProfileTrigBounds T.real.fst T.real.snd Co.real Si.real := by
  obtain ⟨hc, hc', hl, hl', hu, hu', h₁⟩ := h
  obtain ⟨hx, hy⟩ := endpoints hd.1 hd.2
  have co (x : ℝ) (h : x ∈ T.real) : cos x ∈ Co.real := cos_mem h ⟨hd.1, hd.2, hc, hc'⟩
  have si (x : ℚ) (h : 0 < x) (lo : Si.fst ≤ sinLo x) (hi : sinHi x ≤ Si.snd) :
      sin (x : ℝ) ∈ Si.real :=
    ⟨(Rat.cast_le.mpr lo).trans (sin_bounds h).1, (sin_bounds h).2.trans (Rat.cast_le.mpr hi)⟩
  refine ⟨hx.1, hy.2, (co _ ⟨T.real.fst_le_snd, le_rfl⟩).1,
    (co _ ⟨le_rfl, T.real.fst_le_snd⟩).2, si _ hd.1 hl hl',
    si _ (hd.1.trans_le T.fst_le_snd) hu hu', ?_⟩
  intro hm
  simpa only [real, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (h₁ (hp hm))

def outward (bits : ℕ) (l u : ℚ) : ProfileRatInterval :=
  let d := (2 : ℚ) ^ bits
  NonemptyInterval.pure ((⌊l * d⌋ : ℚ) / d) ⊔ NonemptyInterval.pure ((⌈u * d⌉ : ℚ) / d)

lemma outward_bounds (bits : ℕ) (l u : ℚ) :
    (outward bits l u).fst ≤ l ∧ u ≤ (outward bits l u).snd := by
  have hd : 0 < (2 : ℚ) ^ bits := by positivity
  exact ⟨(min_le_left _ _).trans ((div_le_iff₀ hd).mpr (Int.floor_le _)),
    ((le_div_iff₀ hd).mpr (Int.le_ceil _)).trans (le_max_right _ _)⟩

def cosRange (bits : ℕ) (T : ProfileRatInterval) :=
  outward bits (cosLo T.snd) (cosHi T.fst)

def sinRange (bits : ℕ) (T : ProfileRatInterval) (peak : Prop) [Decidable peak] :=
  let u := max (sinHi T.fst) (sinHi T.snd)
  outward bits (min (sinLo T.fst) (sinLo T.snd)) (if peak then max 1 u else u)

theorem trigCheck (bits : ℕ) (T : ProfileRatInterval) (peak : Prop) [Decidable peak] :
    TrigCheck T (cosRange bits T) (sinRange bits T peak) peak := by
  obtain ⟨hc, hc'⟩ := outward_bounds bits (cosLo T.snd) (cosHi T.fst)
  let u := max (sinHi T.fst) (sinHi T.snd)
  obtain ⟨hl, hu⟩ := outward_bounds bits (min (sinLo T.fst) (sinLo T.snd))
    (if peak then max 1 u else u)
  have he : u ≤ (sinRange bits T peak).snd := by
    apply le_trans _ hu
    split
    · exact le_max_right _ _
    · exact le_rfl
  refine ⟨hc, hc', hl.trans (min_le_left _ _), (le_max_left _ _).trans he,
    hl.trans (min_le_right _ _), (le_max_right _ _).trans he, fun h => ?_⟩
  apply le_trans _ hu
  rw [ite_eq_left h]
  exact le_max_left _ _

def mul (X Y : ProfileRatInterval) : ProfileRatInterval :=
  (NonemptyInterval.pure (X.fst * Y.fst) ⊔ NonemptyInterval.pure (X.fst * Y.snd)) ⊔
  (NonemptyInterval.pure (X.snd * Y.fst) ⊔ NonemptyInterval.pure (X.snd * Y.snd))

lemma real_mul (X Y : ProfileRatInterval) :
    (mul X Y).real = ProfileInterval.mul X.real Y.real := by
  ext <;> simp [mul, real, ProfileInterval.mul, NonemptyInterval.fst_sup, NonemptyInterval.snd_sup]

end ProfileRatInterval

lemma ProfileInterval.mul_mono {C D X Y : ProfileInterval} (hc : C ≤ D) (hx : X ≤ Y) :
    ProfileInterval.mul C X ≤ ProfileInterval.mul D Y := by
  have corner {c x : ℝ} (h : c ∈ C) (k : x ∈ X) :
      NonemptyInterval.pure (c * x) ≤ ProfileInterval.mul D Y :=
    ProfileInterval.mem_mul (ProfileInterval.widen hc h) (ProfileInterval.widen hx k)
  have row {c : ℝ} (h : c ∈ C) :=
    sup_le (corner h (show X.fst ∈ X from ⟨le_rfl, X.fst_le_snd⟩))
      (corner h (show X.snd ∈ X from ⟨X.fst_le_snd, le_rfl⟩))
  exact sup_le (row ⟨le_rfl, C.fst_le_snd⟩) (row ⟨C.fst_le_snd, le_rfl⟩)

namespace ProfileRowTime

open ProfileRoot

variable {a : ℝ} {i : ℕ} {Co Si A B : ProfileRatInterval}

theorem entry_trig (ha : IsCosineRoot a) (hi : i < 1238)
    (h : TrigCheck (entry i) Co Si False) :
    cos (profileTime a i) ∈ Co.real ∧ sin (profileTime a i) ∈ Si.real := by
  have hb := h.bounds (entry_domain hi) (entry_no_peak i)
  exact ⟨hb.cosine (mem_image_of_mem cos (mem_entry ha i)),
    hb.sine (mem_image_of_mem sin (mem_entry ha i))⟩

theorem cell_trig (ha : IsCosineRoot a) (hi : i < 1238)
    (h : TrigCheck (cell i) Co Si (i = 756)) :
    IsProfileTrigTest (profileTime a i) Co.real Si.real := by
  have hb := h.bounds (cell_domain hi) (cell_peak i).mp
  have hs := cell_subset ha i
  have hδ : profileTime a i ≤ profileTime a i + 1 / 1024 := le_add_of_nonneg_right (by norm_num)
  exact hb.restrict (hs ⟨le_rfl, hδ⟩) (hs ⟨hδ, le_rfl⟩)

theorem trig_ranges (ha : IsCosineRoot a) (hi : i < 1238) (e d : ℕ) :
    cos (profileTime a i) ∈ (cosRange e (entry i)).real ∧
    sin (profileTime a i) ∈ (sinRange e (entry i) False).real ∧
    IsProfileTrigTest (profileTime a i)
      (cosRange d (cell i)).real (sinRange d (cell i) (i = 756)).real := by
  obtain ⟨hc, hs⟩ := entry_trig ha hi (trigCheck e _ False)
  exact ⟨hc, hs, cell_trig ha hi (trigCheck d _ (i = 756))⟩

def levels := ball 1164450410146004861774000443396527676303458043603 159 360287971 56

theorem levels_round : profileLevels ≤ levels.real := by
  have h : levels.fst ≤ 159349860 / 10 ^ 8 ∧ 159349861 / 10 ^ 8 ≤ levels.snd := by
    decide +kernel
  simpa only [NonemptyInterval.le_def, profileLevels, real, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat] using
    And.intro ((Rat.cast_le (K := ℝ)).mpr h.1) ((Rat.cast_le (K := ℝ)).mpr h.2)

theorem entry_products (ha : IsCosineRoot a) (hi : i < 1238)
    (h : TrigCheck (entry i) Co Si False) (hc : mul cs Co ≤ A) (hs : mul cs Si ≤ B) :
    profileRef * cos (profileTime a i) ∈ A.real ∧
    profileRef * sin (profileTime a i) ∈ B.real := by
  obtain ⟨hco, hsi⟩ := entry_trig ha hi h
  have he := real_mono hc
  have hf := real_mono hs
  rw [real_mul] at he hf
  exact ⟨ProfileInterval.widen he (ProfileInterval.mem_mul ref_mem hco),
    ProfileInterval.widen hf (ProfileInterval.mem_mul ref_mem hsi)⟩

theorem cell_products (ha : IsCosineRoot a) (hi : i < 1238)
    (h : TrigCheck (cell i) Co Si (i = 756)) (hc : mul levels Co ≤ A) (hs : mul levels Si ≤ B) :
    IsProfileTrigTest (profileTime a i) Co.real Si.real ∧
    ProfileInterval.mul profileLevels Co.real ≤ A.real ∧
    ProfileInterval.mul profileLevels Si.real ≤ B.real := by
  have he := real_mono hc
  have hf := real_mono hs
  rw [real_mul] at he hf
  exact ⟨cell_trig ha hi h, (ProfileInterval.mul_mono levels_round le_rfl).trans he,
    (ProfileInterval.mul_mono levels_round le_rfl).trans hf⟩

theorem peak_entry (ha : IsCosineRoot a) :
    let A := ball 239637001454125385115076117556774980633698283559 167 160787385 185
    let B := ball 1164450031591009302107916069971961519990537173733 159 756620863 187
    profileRef * cos (profileTime a 756) ∈ A.real ∧
    profileRef * sin (profileTime a 756) ∈ B.real := by
  apply entry_products
    (Co := ball 601536772423870583850405062002664517663657787347 169 806617091 188)
    (Si := ball 1461501165099124896145581639781718746567371211955 160 551616513 189)
    ha (by decide) <;> decide +kernel

theorem peak_cell (ha : IsCosineRoot a) :
    let Co := ball 5821827889816415 64 268435945 39
    let Si := ball 4503598899782235 52 365891283 51
    let A := ball 752645709544827395709988988113880035564153004683 170 106938077 37
    let B := ball 36389069438151065644899943124195706297293906747 154 594306251 51
    IsProfileTrigTest (profileTime a 756) Co.real Si.real ∧
    ProfileInterval.mul profileLevels Co.real ≤ A.real ∧
    ProfileInterval.mul profileLevels Si.real ≤ B.real := by
  apply cell_products ha (by decide) <;> decide +kernel

end ProfileRowTime
end DelaunayDirect.EndRegions
