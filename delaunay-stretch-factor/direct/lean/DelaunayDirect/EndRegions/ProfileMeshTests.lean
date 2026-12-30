import DelaunayDirect.EndRegions.ProfileEntryIsolation
import DelaunayDirect.EndRegions.ProfileMeshArithmetic
import DelaunayDirect.EndRegions.ProfileStateTube

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Real Set ProfileInterval
open scoped Pointwise

variable {t m ρ q c r v p : ℝ}

def profileLevels : ProfileInterval :=
  ⟨(159349860 / 10 ^ 8, 159349861 / 10 ^ 8), by norm_num⟩

theorem profile_mesh_margin_iff (K : ℝ) :
    (∀ c ∈ boxI, K * (1 / 1024) + 40 * |c - profileRef| < 0.0009) ↔
      K * (1 / 1024) + 40 * 0.00000000815382 < 0.0009 := by
  constructor
  · intro h
    have he := h (159349861 / 10 ^ 8) (by norm_num [boxI])
    norm_num [profileRef] at he ⊢
    exact he
  · rintro h c ⟨hl, hu⟩
    have hc : |c - profileRef| ≤ 0.00000000815382 := by
      rw [abs_le, profileRef]
      constructor <;> linarith
    linarith

def profileZEnlargement (z : ProfileInterval) : ProfileInterval :=
  let R := (z.magnitude + 1) * (1 / 1024) * 8
  z + ⟨(-R, R), neg_le_self (by have := z.magnitude_nonneg; unfold R; positivity)⟩

theorem profileZEnlargement_mem {z : ProfileInterval} {y w ξ : ℝ}
    (hy : y ∈ z) (hw : w ∈ z) (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    y + ξ * (|w| + 1) * (1 / 1024) * 8 ∈ profileZEnlargement z := by
  apply ProfileInterval.mem_add hy
  apply abs_le.mp
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < |w| + 1),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1024), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hs := mul_le_mul_of_nonneg_right (abs_le.mpr hξ) (by positivity : 0 ≤ |w| + 1)
  linarith only [hs, abs_le_magnitude hw]

def profileZStep (z zp : ProfileInterval) : ProfileInterval :=
  z + mul ⟨(0, 1 / 1024), by norm_num⟩ zp

variable {Co Si : ProfileInterval}

abbrev IsProfileTrigTest (t : ℝ) (Co Si : ProfileInterval) :=
  IsProfileTrigBounds t (t + 1 / 1024) Co Si

lemma IsProfileTrigTest.cosine (h : IsProfileTrigTest t Co Si) :
    cos '' profileCell t ⊆ (Co : Set ℝ) := IsProfileTrigBounds.cosine h

lemma IsProfileTrigTest.sine (h : IsProfileTrigTest t Co Si) :
    sin '' profileCell t ⊆ (Si : Set ℝ) := IsProfileTrigBounds.sine h

structure IsProfileMeshTest (t m ρ q : ℝ) (D : ProfileMeshData) : Prop where
  lower : D.vt.fst ≤ m - (ρ + 0.0009)
  upper : m + (ρ + 0.0009) ≤ D.vt.snd
  trig : IsProfileTrigTest t D.cosine D.sine
  a : mul profileLevels D.cosine ≤ D.a
  b : mul profileLevels D.sine ≤ D.b
  pos : 0 < D.vt.fst
  regular : 1.1 < D.b.fst
  lo : 0.05 < q - 0.012
  hi : q + 0.012 < 0.8
  loSign : profileHp D.vt.fst D.a.fst D.b.snd (q - 0.012) < 0
  hiSign : 0 < profileHp D.vt.snd D.a.snd D.b.fst (q + 0.012)
  union : D.pt.fst ≤ q - 0.012 ∧ q + 0.012 ≤ D.pt.snd
  domain : 0 < D.pt.fst ∧ D.pt.snd < 1
  obj : ProfileInterval.obj D.vt D.a D.b D.pt ≤ D.ht
  margin : D.ht.magnitude * (1 / 1024) + 40 * 0.00000000815382 < 0.0009
  enlarge : profileZEnlargement D.z ≤ D.zz
  field : sensitivity D.pt D.cosine D.sine D.zz ≤ D.zp
  inside : D.zz.fst < (profileZStep D.z D.zp).fst ∧ (profileZStep D.z D.zp).snd < D.zz.snd
  bound : D.zz.magnitude < 40

namespace IsProfileMeshTest

variable {D : ProfileMeshData} (h : IsProfileMeshTest t m ρ q D)
include h

lemma state (hv : v ∈ closedBall m (ρ + 0.0009)) : v ∈ D.vt := by
  rw [Real.closedBall_eq_Icc] at hv
  exact ⟨h.lower.trans hv.1, hv.2.trans h.upper⟩

lemma products :
    boxI * (cos '' profileCell t) ⊆ (D.a : Set ℝ) ∧
    boxI * (sin '' profileCell t) ⊆ (D.b : Set ℝ) := by
  constructor
  · rintro _ ⟨c, hc, x, hx, rfl⟩
    exact widen h.a (ProfileInterval.mem_mul hc (h.trig.cosine hx))
  · rintro _ ⟨c, hc, x, hx, rfl⟩
    exact widen h.b (ProfileInterval.mem_mul hc (h.trig.sine hx))

lemma coord (hp : p ∈ Icc (q - 0.012) (q + 0.012)) : p ∈ D.pt :=
  ⟨h.union.1.trans hp.1, hp.2.trans h.union.2⟩

theorem fieldRange : IsProfileFieldRange t m ρ (q - 0.012) (q + 0.012) D.ht := by
  intro c hc r hr v hv p hp
  have ha := h.products.1 (Set.mul_mem_mul hc (mem_image_of_mem cos hr))
  have hb := h.products.2 (Set.mul_mem_mul hc (mem_image_of_mem sin hr))
  exact widen h.obj (mem_obj (h.state hv) ha hb (h.coord hp) h.domain.1 h.domain.2)

theorem meshBox :
    IsProfileMeshBox t m ρ (q - 0.012) (q + 0.012) D.ht.magnitude := by
  refine ⟨fun _ hv => h.pos.trans_le (h.state hv).1, h.lo, by linarith, h.hi, ?_,
    magnitude_nonneg _, fun c hc r hr v hv p hp =>
      abs_le_magnitude (h.fieldRange c hc r hr v hv p hp),
    (profile_mesh_margin_iff _).mpr h.margin⟩
  intro c hc r hr v hv
  have ha := h.products.1 (Set.mul_mem_mul hc (mem_image_of_mem cos hr))
  have hb := h.products.2 (Set.mul_mem_mul hc (mem_image_of_mem sin hr))
  have corner (p : ℝ) (hp : p ∈ Icc (q - 0.012) (q + 0.012)) :=
    profileHpRange_subset_Icc (show p ∈ Ioo (0 : ℝ) 1 from
      ⟨h.domain.1.trans_le (h.coord hp).1, (h.coord hp).2.trans_lt h.domain.2⟩)
      Subset.rfl Subset.rfl Subset.rfl
      (profileHp_mem (h.state hv) ha hb (mem_singleton p))
  have ordered : q - 0.012 ≤ q + 0.012 := by linarith
  exact ⟨(corner _ (left_mem_Icc.mpr ordered)).2.trans_lt h.loSign,
    h.hiSign.trans_le (corner _ (right_mem_Icc.mpr ordered)).1⟩

theorem bracket (hc : c ∈ boxI) (hr : r ∈ profileCell t) (hv : v ∈ closedBall m (ρ + 0.0009)) :
    1.1 < c * sin r ∧ odeP c r v ∈ Ioo (q - 0.012) (q + 0.012) := by
  have hb := h.regular.trans_le (h.products.2 (Set.mul_mem_mul hc (mem_image_of_mem sin hr))).1
  have hl : q - 0.012 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [h.lo, h.hi]
  have hu : q + 0.012 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [h.lo, h.hi]
  exact ⟨hb, (profileP_mem_Ioo_iff (h.meshBox.pos v hv) (lt_trans (by norm_num) hb) hl hu).mpr
    (h.meshBox.signs c hc r hr v hv)⟩

lemma enlarged : (D.z : Set ℝ) ⊆ (D.zz : Set ℝ) := by
  intro y hy
  exact widen h.enlarge (by simpa using profileZEnlargement_mem hy hy (ξ := 0) (by norm_num))

lemma entry_bound (y : ℝ) (hy : y ∈ D.z) : |y| < 40 :=
  (abs_le_magnitude (h.enlarged hy)).trans_lt h.bound

theorem sensitivityBox :
    IsProfileSensitivityBox t (q - 0.012) (q + 0.012) D.z D.zz D.zp := by
  refine ⟨h.enlarged, isClosed_Icc, ?_, ?_, fun _ hy => (abs_le_magnitude hy).trans_lt h.bound⟩
  · intro r hr p hp y hy
    exact widen h.field (mem_sensitivity (h.coord hp) (h.trig.cosine (mem_image_of_mem cos hr))
      (h.trig.sine (mem_image_of_mem sin hr)) hy h.domain.1 h.domain.2)
  · rintro _ ⟨y, hy, _, ⟨d, hd, w, hw, rfl⟩, rfl⟩
    have hm : y + d * w ∈ profileZStep D.z D.zp :=
      ProfileInterval.mem_add hy (ProfileInterval.mem_mul hd hw)
    rw [NonemptyInterval.coe_def, interior_Icc]
    exact ⟨h.inside.1.trans_le hm.1, hm.2.trans_lt h.inside.2⟩

theorem narrow_subset : profileNarrowTube m ρ D.ht D.z ⊆ ball m (ρ + 0.0009) :=
  h.meshBox.narrow_subset (fun _ hy => abs_le_magnitude hy) (fun y hy => (h.entry_bound y hy).le)

end IsProfileMeshTest

end DelaunayDirect.EndRegions
