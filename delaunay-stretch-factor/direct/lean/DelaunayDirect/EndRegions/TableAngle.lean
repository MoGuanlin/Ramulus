import DelaunayDirect.EndRegions.ProfileRatNewton

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

namespace ProfileRatInterval

variable {E A B : ProfileRatInterval} {l u p q : ℚ} {c r v : ℝ}

abbrev AngleCheck (E A B : ProfileRatInterval) (p q l u : ℚ) : Prop :=
  0 < E.fst ∧ 1 < B.fst ∧
  (0 < p ∧ p < 1) ∧ (0 < q ∧ q < 1) ∧
  hp E.fst A.fst B.snd p < 0 ∧ 0 < hp E.snd A.snd B.fst q ∧
  (0 < l ∧ l ≤ 3) ∧ (0 < u ∧ u ≤ 3) ∧
  sinHi (l / 2) < p * cosLo (l / 2) ∧ q * cosHi (u / 2) < sinLo (u / 2)

private lemma half_mem {x : ℚ} (hx : 0 < x ∧ x ≤ 3) :
    ((x / 2 : ℚ) : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := by
  have hl : (0 : ℝ) < x := by exact_mod_cast hx.1
  have hu : (x : ℝ) ≤ 3 := by exact_mod_cast hx.2
  rw [Rat.cast_div, Rat.cast_ofNat]
  constructor <;> linarith [pi_gt_three]

theorem AngleCheck.bounds (h : AngleCheck E A B p q l u)
    (hv : v ∈ E.real) (ha : c * cos r ∈ A.real) (hb : c * sin r ∈ B.real) :
    odeAngle c r v ∈ Ioo (l : ℝ) (u : ℝ) := by
  obtain ⟨hv₀, hb₁, hp, hq, hn, hg, hl, hu, ht, ht'⟩ := h
  have hv' : 0 < v := lt_of_lt_of_le (by exact_mod_cast hv₀ : (0 : ℝ) < E.fst) hv.1
  have hb' : 1 < c * sin r := lt_of_lt_of_le (by exact_mod_cast hb₁ : (1 : ℝ) < B.fst) hb.1
  have hp' : (p : ℝ) ∈ Ioo (0 : ℝ) 1 := by rw [mem_Ioo]; exact_mod_cast hp
  have hq' : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := by rw [mem_Ioo]; exact_mod_cast hq
  have hroot : odeP c r v ∈ Ioo (p : ℝ) (q : ℝ) := by
    apply (profileP_mem_Ioo_iff hv' hb' hp' hq').mpr
    refine ⟨(profileHp_le hp' hv.1 ha.1 hb.2).trans_lt ?_,
      lt_of_lt_of_le ?_ (profileHp_le hq' hv.2 ha.2 hb.1)⟩
    · simpa only [real, cast_hp, Rat.cast_zero] using (Rat.cast_lt (K := ℝ)).mpr hn
    · simpa only [real, cast_hp, Rat.cast_zero] using (Rat.cast_lt (K := ℝ)).mpr hg
  have ht₁ : tan ((l / 2 : ℚ) : ℝ) < p := by
    have hl' := half_pos hl.1
    rw [tan_eq_sin_div_cos, div_lt_iff₀ (cos_pos_of_mem_Ioo (half_mem hl))]
    exact (sin_bounds hl').2.trans_lt
      (lt_of_lt_of_le (by exact_mod_cast ht) (mul_le_mul_of_nonneg_left
        (cos_bounds hl').1 hp'.1.le))
  have ht₂ : (q : ℝ) < tan ((u / 2 : ℚ) : ℝ) := by
    have hu' := half_pos hu.1
    rw [tan_eq_sin_div_cos, lt_div_iff₀ (cos_pos_of_mem_Ioo (half_mem hu))]
    exact (mul_le_mul_of_nonneg_left (cos_bounds hu').2 hq'.1.le).trans_lt
      (lt_of_lt_of_le (by exact_mod_cast ht') (sin_bounds hu').1)
  have h₁ := arctan_strictMono (ht₁.trans hroot.1)
  have h₂ := arctan_strictMono (hroot.2.trans ht₂)
  rw [arctan_tan (half_mem hl).1 (half_mem hl).2, Rat.cast_div, Rat.cast_ofNat] at h₁
  rw [arctan_tan (half_mem hu).1 (half_mem hu).2, Rat.cast_div, Rat.cast_ofNat] at h₂
  unfold odeAngle
  constructor <;> linarith only [h₁, h₂]

end ProfileRatInterval

open ProfileRatInterval ProfileRowTime

theorem odeAngle_initial_bounds {a c : ℝ} (ha : IsCosineRoot a) (hc : c ∈ boxI) :
    odeAngle c (r0_of a) (c * cos (r0_of a) - 1) ∈ Ioo 1.0692 1.0693 := by
  let A := mul levels ProfileRoot.z
  let B := mul levels (ProfileRoot.bracket 7)
  have h : AngleCheck (A - 1) A B 0.59212 0.59217 1.0692 1.0693 := by decide +kernel
  have hc' := ProfileInterval.widen levels_round hc
  have hx : c * cos (r0_of a) ∈ A.real := by
    unfold A
    rw [real_mul]
    exact ProfileInterval.mem_mul hc' (ProfileRoot.initialZ ha)
  have hy : c * sin (r0_of a) ∈ B.real := by
    have he : sin (r0_of a) = a := (sin_pi_div_two_sub a).trans ha.2.2
    unfold B
    rw [he, real_mul]
    exact ProfileInterval.mem_mul hc' (ProfileRoot.mem_bracket ha 7 le_rfl)
  have hv : c * cos (r0_of a) - 1 ∈ (A - 1).real := by
    rw [real_sub, real_one]
    exact NonemptyInterval.sub_mem_sub _ _ hx ⟨le_rfl, le_rfl⟩
  simpa only [Rat.cast_ofScientific] using h.bounds hv hx hy

end DelaunayDirect.EndRegions
