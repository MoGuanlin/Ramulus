import DelaunayDirect.EndRegions.ProfileRatNewton

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Set

namespace ProfileRatInterval

open NonemptyInterval

def magnitude (X : ProfileRatInterval) : ℚ := max (-X.fst) X.snd

lemma cast_magnitude (X : ProfileRatInterval) :
    (X.magnitude : ℝ) = X.real.magnitude := by
  simp [magnitude, ProfileInterval.magnitude, real]

def half (X : ProfileRatInterval) : ProfileRatInterval :=
  ⟨(X.fst / 2, X.snd / 2), div_le_div_of_nonneg_right X.fst_le_snd zero_le_two⟩

lemma real_half (X : ProfileRatInterval) :
    (half X).real = ProfileInterval.half X.real := by
  ext <;> simp [half, ProfileInterval.half, real]

lemma real_negate (X : ProfileRatInterval) : (-X).real = -X.real := by
  ext <;> simp [real]

def obj (V A B P : ProfileRatInterval) : ProfileRatInterval :=
  let q := mul P P
  half (mul V (P + recip P)) - half (mul P (1 + A)) +
    mul (mul q (B - P)) (recip (1 - q))

lemma real_obj (V A B P : ProfileRatInterval) :
    (obj V A B P).real = ProfileInterval.obj V.real A.real B.real P.real := by
  simp only [obj, ProfileInterval.obj, real_add, real_sub, real_mul, real_half, real_one,
    real_recip]

def sensitivity (P Co Si Z : ProfileRatInterval) : ProfileRatInterval :=
  let q := mul P P
  let hv := half (P + recip P)
  let hc := half (mul (-P) Co) + mul (mul q Si) (recip (1 - q))
  mul hv Z + hc

lemma real_sensitivity (P Co Si Z : ProfileRatInterval) :
    (sensitivity P Co Si Z).real =
      ProfileInterval.sensitivity P.real Co.real Si.real Z.real := by
  simp only [sensitivity, ProfileInterval.sensitivity, real_add, real_sub, real_mul,
    real_negate, real_half, real_one, real_recip]

variable {V W H Z ZZ D : ProfileRatInterval}

lemma state_bounds (hl : W.fst ≤ V.fst - 0.0009) (hu : V.snd + 0.0009 ≤ W.snd) :
    W.real.fst ≤ V.real.center - (V.real.radius + 0.0009) ∧
    V.real.center + (V.real.radius + 0.0009) ≤ W.real.snd := by
  have h₁ : W.real.fst ≤ V.real.fst - 0.0009 := by
    simpa only [real, Rat.cast_sub, Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr hl
  have h₂ : V.real.snd + 0.0009 ≤ W.real.snd := by
    simpa only [real, Rat.cast_add, Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr hu
  unfold ProfileInterval.center ProfileInterval.radius
  constructor <;> linarith only [h₁, h₂]

def offsets := ProfileRowTime.levels - ProfileRoot.cs

theorem state_margin (h : H.magnitude * (1 / 1024) + 40 * offsets.magnitude < 0.0009) :
    H.real.magnitude * (1 / 1024) + 40 * 0.00000000815382 < 0.0009 := by
  have hd : 0.00000000815382 ≤ offsets.magnitude := by decide +kernel
  have h' := lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd
    (by norm_num : (0 : ℚ) ≤ 40))) h
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_ofScientific, cast_magnitude] using (Rat.cast_lt (K := ℝ)).mpr h'

def zEnlargement (Z : ProfileRatInterval) : ProfileRatInterval :=
  let r := (Z.magnitude + 1) * (1 / 1024) * 8
  have hz : 0 ≤ Z.magnitude := by
    rw [← Rat.cast_nonneg (K := ℝ), cast_magnitude]
    exact ProfileInterval.magnitude_nonneg _
  Z + ⟨(-r, r), neg_le_self (by unfold r; positivity)⟩

lemma real_zEnlargement (Z : ProfileRatInterval) :
    (zEnlargement Z).real = profileZEnlargement Z.real := by
  ext <;> simp [zEnlargement, profileZEnlargement, real, magnitude, ProfileInterval.magnitude]

def zStep (Z D : ProfileRatInterval) := Z + mul ProfileRowTime.increments D

lemma zStep_subset (Z D : ProfileRatInterval) :
    profileZStep Z.real D.real ≤ (zStep Z D).real := by
  have hd : profileDH ≤ ProfileRowTime.increments.real :=
    coe_subset_coe.mp ProfileRowTime.increments_subset
  have hm := ProfileInterval.mul_mono hd (le_refl D.real)
  rw [zStep, real_add, real_mul]
  exact ⟨add_le_add le_rfl hm.1, add_le_add le_rfl hm.2⟩

theorem sensitivity_margin (hl : ZZ.fst < (zStep Z D).fst) (hu : (zStep Z D).snd < ZZ.snd) :
    ZZ.real.fst < (profileZStep Z.real D.real).fst ∧
    (profileZStep Z.real D.real).snd < ZZ.real.snd :=
  ⟨(Rat.cast_lt.mpr hl).trans_le (zStep_subset Z D).1,
    (zStep_subset Z D).2.trans_lt (Rat.cast_lt.mpr hu)⟩

open scoped Pointwise

lemma offsets_subset : boxI - {profileRef} ⊆ (offsets.real : Set ℝ) := by
  rintro _ ⟨_, hc, _, rfl, rfl⟩
  rw [offsets, real_sub]
  exact sub_mem_sub _ _ (ProfileInterval.widen ProfileRowTime.levels_round hc) ProfileRoot.ref_mem

def narrow (V H Z : ProfileRatInterval) :=
  V + mul ProfileRowTime.increments H + mul offsets Z

theorem narrow_subset (h : narrow V H Z ≤ W) :
    profileNarrowTube V.real.center V.real.radius H.real Z.real ⊆ (W.real : Set ℝ) := by
  have hw := real_mono h
  rw [narrow, real_add, real_add, real_mul, real_mul] at hw
  rw [profileNarrowTube, ← ProfileInterval.coe_closedBall]
  refine Subset.trans ?_ (coe_subset_coe.mpr hw)
  exact ProfileInterval.add_subset (ProfileInterval.add_subset Subset.rfl
    (ProfileInterval.mul_subset ProfileRowTime.increments_subset Subset.rfl))
    (ProfileInterval.mul_subset offsets_subset Subset.rfl)

theorem nextZ_le (h : Z + mul (pure (1 / 1024)) D ≤ W) :
    Z.real + ProfileInterval.mul (pure (1 / 1024)) D.real ≤ W.real := by
  simpa only [real_add, real_mul, real_pure, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    real_mono h

end ProfileRatInterval

structure ProfileRatMesh where
  vt : ProfileRatInterval
  cosine : ProfileRatInterval
  sine : ProfileRatInterval
  a : ProfileRatInterval
  b : ProfileRatInterval
  pl : ProfileRatInterval
  ph : ProfileRatInterval
  fpLo : ProfileRatInterval
  fpHi : ProfileRatInterval
  pt : ProfileRatInterval
  ht : ProfileRatInterval
  z : ProfileRatInterval
  zz : ProfileRatInterval
  zp : ProfileRatInterval

namespace ProfileRatMesh

open ProfileRatInterval

def real (D : ProfileRatMesh) : ProfileMeshData :=
  ⟨D.vt.real, D.cosine.real, D.sine.real, D.a.real, D.b.real, D.pt.real, D.ht.real,
    D.z.real, D.zz.real, D.zp.real⟩

abbrev BracketCheck (D : ProfileRatMesh) (P : ProfileRatInterval) : Prop :=
  NonemptyInterval.pure (P.mid - 0.012) ≤ D.pl ∧ NonemptyInterval.pure (P.mid + 0.012) ≤ D.ph ∧
  0.05 < D.pl.fst ∧ D.ph.snd < 0.8 ∧
  HpCheck D.vt D.a D.b (P.mid - 0.012) D.fpLo ∧ D.fpLo.snd < 0 ∧
  HpCheck D.vt D.a D.b (P.mid + 0.012) D.fpHi ∧ 0 < D.fpHi.fst ∧
  D.pl ⊔ D.ph ≤ D.pt ∧ 0 < D.pt.fst ∧ D.pt.snd < 1

abbrev FieldCheck (D : ProfileRatMesh) : Prop :=
  obj D.vt D.a D.b D.pt ≤ D.ht ∧
  D.ht.magnitude * (1 / 1024) + 40 * offsets.magnitude < 0.0009 ∧
  zEnlargement D.z ≤ D.zz ∧ sensitivity D.pt D.cosine D.sine D.zz ≤ D.zp ∧
  D.zz.fst < (zStep D.z D.zp).fst ∧ (zStep D.z D.zp).snd < D.zz.snd ∧ D.zz.magnitude < 40

abbrev Check (D : ProfileRatMesh) (i : ℕ) (V P : ProfileRatInterval) : Prop :=
  D.vt.fst ≤ V.fst - 0.0009 ∧ V.snd + 0.0009 ≤ D.vt.snd ∧
  TrigCheck (ProfileRowTime.cell i) D.cosine D.sine (i = 756) ∧
  mul ProfileRowTime.levels D.cosine ≤ D.a ∧ mul ProfileRowTime.levels D.sine ≤ D.b ∧
  0 < D.vt.fst ∧ 1.1 < D.b.fst ∧ D.BracketCheck P ∧ D.FieldCheck

variable {D : ProfileRatMesh} {V P : ProfileRatInterval} {a : ℝ} {i : ℕ}

theorem BracketCheck.signs (h : D.BracketCheck P) :
    0.05 < P.real.center - 0.012 ∧ P.real.center + 0.012 < 0.8 ∧
    profileHp D.vt.real.fst D.a.real.fst D.b.real.snd (P.real.center - 0.012) < 0 ∧
    0 < profileHp D.vt.real.snd D.a.real.snd D.b.real.fst (P.real.center + 0.012) ∧
    (D.pt.real.fst ≤ P.real.center - 0.012 ∧ P.real.center + 0.012 ≤ D.pt.real.snd) ∧
    (0 < D.pt.real.fst ∧ D.pt.real.snd < 1) := by
  obtain ⟨hl, hu, hlo, hhi, hfl, hn, hfu, hp, hull, h₀, h₁⟩ := h
  have hq : NonemptyInterval.pure (P.mid - 0.012) ≤ D.pt :=
    hl.trans (le_sup_left.trans hull)
  have hr : NonemptyInterval.pure (P.mid + 0.012) ≤ D.pt :=
    hu.trans (le_sup_right.trans hull)
  have hf := hfl.corners.2.trans_lt (show D.fpLo.real.snd < 0 by
    change (D.fpLo.snd : ℝ) < 0
    exact_mod_cast hn)
  have hg := (show 0 < D.fpHi.real.fst by
    change (0 : ℝ) < D.fpHi.fst
    exact_mod_cast hp).trans_le hfu.corners.1
  rw [real_center]
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_ofScientific] at hf hg
  refine ⟨?_, ?_, hf, hg, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [NonemptyInterval.pure_fst, Rat.cast_sub, Rat.cast_ofScientific] using
      (Rat.cast_lt (K := ℝ)).mpr (hlo.trans_le hl.1)
  · simpa only [NonemptyInterval.pure_snd, Rat.cast_add, Rat.cast_ofScientific] using
      (Rat.cast_lt (K := ℝ)).mpr (hu.2.trans_lt hhi)
  · simpa only [ProfileRatInterval.real, NonemptyInterval.pure_fst, Rat.cast_sub,
      Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr hq.1
  · simpa only [ProfileRatInterval.real, NonemptyInterval.pure_snd, Rat.cast_add,
      Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr hr.2
  · change (0 : ℝ) < D.pt.fst
    exact_mod_cast h₀
  · change (D.pt.snd : ℝ) < 1
    exact_mod_cast h₁

theorem Check.test (h : D.Check i V P) (ha : IsCosineRoot a) (hi : i < 1238) :
    IsProfileMeshTest (profileTime a i) V.real.center V.real.radius P.real.center D.real := by
  obtain ⟨hl, hu, trig, hc, hs, hv, hb, bracket, fields⟩ := h
  obtain ⟨h₁, h₂⟩ := state_bounds hl hu
  obtain ⟨ht, hA, hB⟩ := ProfileRowTime.cell_products ha hi trig hc hs
  obtain ⟨hlo, hhi, hn, hp, hull, domain⟩ := bracket.signs
  obtain ⟨hobj, hm, hzz, hfield, hzl, hzu, hbound⟩ := fields
  refine ⟨h₁, h₂, ht, hA, hB, ?_, ?_, hlo, hhi, hn, hp, hull, domain, ?_, state_margin hm,
    ?_, ?_, sensitivity_margin hzl hzu, ?_⟩
  · change (0 : ℝ) < D.vt.fst
    exact_mod_cast hv
  · simpa only [real, ProfileRatInterval.real, Rat.cast_ofScientific] using
      (Rat.cast_lt (K := ℝ)).mpr hb
  · simpa only [real, real_obj] using real_mono hobj
  · simpa only [real, real_zEnlargement] using real_mono hzz
  · simpa only [real, real_sensitivity] using real_mono hfield
  · simpa only [real, cast_magnitude, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hbound

end ProfileRatMesh
end DelaunayDirect.EndRegions
