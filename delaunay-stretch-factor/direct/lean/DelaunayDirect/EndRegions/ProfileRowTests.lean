import DelaunayDirect.EndRegions.ProfileCellBounds
import DelaunayDirect.EndRegions.ProfileMeshTests
import DelaunayDirect.EndRegions.ProfileTaylorRanges

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Real Set ProfileInterval
open scoped Pointwise

variable {a t m ρ q : ℝ} {v z v' z' : ProfileInterval} {x Z : ℝ → ℝ}
    {V Y : ℝ → ℝ → ℝ}

theorem IsProfileNewtonTest.meshStep {E A B F G J : Set ℝ} {l u l' u' : ℝ}
    (h : IsProfileNewtonTest E A B F G l u l' u')
    (ha : boxI * (cos '' J) ⊆ A) (hb : boxI * (sin '' J) ⊆ B) :
    IsProfileNewtonStep J E l u l' u' := by
  refine ⟨h.domain, ?_⟩
  intro c hc r hr v hv q hq _ m y hy
  have ha' := ha (Set.mul_mem_mul hc (mem_image_of_mem cos hr))
  have hb' := hb (Set.mul_mem_mul hc (mem_image_of_mem sin hr))
  exact h.update ⟨hy, (h.image hv ha' hb' hq).2⟩

theorem IsProfileEntryIsolation.coeffs_subset {l u K : ℝ} {A B H z zz zp Q : Set ℝ}
    {Z : ℕ → Set ℝ} {L U : ℕ → ℝ}
    (h : IsProfileEntryIsolation t (closedBall m ρ) A B Z L U)
    (hbox : IsProfileMeshBox t m ρ l u K) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hs : IsProfileSensitivityBox t l u z zz zp) (hH : ∀ y ∈ H, |y| ≤ K)
    (hr : U 6 - L 6 ≤ 0.024) (hl : l ≤ (L 6 + U 6) / 2 - 0.012)
    (hu : (L 6 + U 6) / 2 + 0.012 ≤ u) (hw : u - l ≤ 0.025) (hQ : Q ⊆ Icc l u) :
    let E := closedBall m ρ
    let W := profileNarrowTube m ρ H z
    let R := Icc (L 6) (U 6)
    ∀ i ≤ 14, profileCellCoeffs t E W Q i ⊆ profileCellTaylorRanges t E R W Q i := by
  have hR : Icc (L 6) (U 6) ⊆ Icc l u :=
    Icc_subset_Icc (by linarith only [hl, hr]) (by linarith only [hu, hr])
  exact hbox.coeffs_subset ha ht hs hH h.mapsTo hR hQ hw

theorem IsProfileMeshTest.coeffs_subset {D : ProfileMeshData} {A B Q : Set ℝ}
    {Z : ℕ → Set ℝ} {L U : ℕ → ℝ}
    (h : IsProfileMeshTest t m ρ ((L 6 + U 6) / 2) D)
    (he : IsProfileEntryIsolation t (closedBall m ρ) A B Z L U)
    (ha : IsCosineRoot a) (ht : t ∈ domExt a) (hr : U 6 - L 6 ≤ 0.024)
    (hQ : Q ⊆ Icc ((L 6 + U 6) / 2 - 0.012) ((L 6 + U 6) / 2 + 0.012)) :
    let E := closedBall m ρ
    let W := profileNarrowTube m ρ D.ht D.z
    let R := Icc (L 6) (U 6)
    ∀ i ≤ 14, profileCellCoeffs t E W Q i ⊆ profileCellTaylorRanges t E R W Q i :=
  he.coeffs_subset h.meshBox ha ht h.sensitivityBox (fun _ hy => abs_le_magnitude hy)
    hr le_rfl le_rfl (by linarith) hQ

lemma IsProfileEntry.initial (hv : profileRef * cos (r0_of a) - 1 ∈ v)
    (hz : cos (r0_of a) ∈ z) :
    IsProfileEntry (fun c => c * cos (r0_of a) - 1) (fun _ => cos (r0_of a)) v z :=
  ⟨hv, fun c _ => (((hasDerivWithinAt_id c boxI).mul_const _).sub_const 1).congr_deriv
    (one_mul _), fun _ _ => hz⟩

def IsProfileNewtonPass (D : ProfileMeshData) (W : Set ℝ) (P : ℕ → ProfileInterval) : Prop :=
  ∀ i < 3, ∃ F G : ProfileInterval, IsProfileNewtonTest W D.a D.b F G
    (P i).fst (P i).snd (P (i + 1)).fst (P (i + 1)).snd

theorem IsProfileNewtonPass.steps {D : ProfileMeshData} {W E : Set ℝ} {P : ℕ → ProfileInterval}
    (h : IsProfileNewtonPass D W P) (hm : IsProfileMeshTest t m ρ q D) (he : E ⊆ W) :
    ∀ i < 3, IsProfileNewtonStep (profileCell t) E
      (P i).fst (P i).snd (P (i + 1)).fst (P (i + 1)).snd := by
  intro i hi
  obtain ⟨_, _, hn⟩ := h i hi
  have hs := hn.meshStep hm.products.1 hm.products.2
  exact ⟨hs.domain, fun c hc r hr w hw => hs.update c hc r hr w (he hw)⟩

def ProfileRowData.narrow (R : ProfileRowData) : Set ℝ :=
  profileNarrowTube R.v.center R.v.radius R.mesh.ht R.mesh.z

def profileLevelOffsets : ProfileInterval := profileLevels - NonemptyInterval.pure profileRef

lemma profileLevelOffsets_subset : boxI - {profileRef} ⊆ (profileLevelOffsets : Set ℝ) := by
  rintro _ ⟨_, hc, _, rfl, rfl⟩
  exact NonemptyInterval.sub_mem_sub _ _ hc (NonemptyInterval.mem_pure_self _)

structure IsProfileRowTest (t : ℝ) (R : ProfileRowData) (v' z' : ProfileInterval) : Prop where
  isolate : ∃ A B : ProfileInterval, ∃ S : ℕ → ProfileInterval,
    IsProfileEntryIsolation t R.v A B (fun i => S i) (fun i => (R.p i).fst) (fun i => (R.p i).snd)
  entryWidth : (R.p 6).snd - (R.p 6).fst ≤ 0.024
  mesh : IsProfileMeshTest t R.v.center R.v.radius (R.p 6).center R.mesh
  start : R.pt 0 = R.mesh.pt
  first : IsProfileNewtonPass R.mesh R.narrow R.pt
  tightened : (R.pt 3 : Set ℝ) ⊆ Icc ((R.p 6).center - 0.012) ((R.p 6).center + 0.012)
  round : ∀ i ≤ 14, profileCellTaylorRanges t R.v (R.p 6) R.narrow (R.pt 3) i ⊆ R.coeff i
  state : horner R.vc profileDH 14 + mul profileLevelOffsets R.mesh.zz ≤ R.vm
  slope : horner (dc R.vc) profileDH 13 + mul profileLevelOffsets R.mesh.zp ≤ R.vp
  last : IsProfileNewtonPass R.mesh R.vm (fun i => R.pt (3 + i))
  domain : 0 < (R.pt 6).fst ∧ (R.pt 6).snd < 1
  curvature : vpp R.mesh.a R.mesh.b (R.pt 6) R.vp ≤ R.vpp
  stateLo : 0.0025 < R.vm.fst
  slopeBound : R.vp.magnitude < 0.22
  second : 0 < R.vpp.fst ∧ R.vpp.snd < 0.8
  gSlope : 0.95 < (R.mesh.b + R.vp).fst ∧ (R.mesh.b + R.vp).snd < 1.6
  gSecond : (R.mesh.a + R.vpp).magnitude < 1.9
  nextV : horner R.vc (NonemptyInterval.pure (1 / 1024)) 14 ≤ v'
  nextZ : R.mesh.z + mul (NonemptyInterval.pure (1 / 1024)) R.mesh.zp ≤ z'
  width : v'.radius < 1 / 10 ^ 17

namespace IsProfileRowTest

variable {R : ProfileRowData} (h : IsProfileRowTest t R v' z')
include h

theorem coeffs_subset (ha : IsCosineRoot a) (ht : t ∈ domExt a) :
    ∀ i ≤ 14, profileCellCoeffs t (closedBall R.v.center R.v.radius) R.narrow (R.pt 3) i ⊆
      R.coeff i := by
  obtain ⟨_, _, _, he⟩ := h.isolate
  have hr := h.round
  rw [coe_closedBall R.v] at he hr
  intro i hi
  exact (h.mesh.coeffs_subset he ha ht h.entryWidth h.tightened i hi).trans (hr i hi)

lemma state_subset : profileCellStateRange R.coeff R.mesh.zz ⊆ (R.vm : Set ℝ) := by
  refine Subset.trans ?_ (NonemptyInterval.coe_subset_coe.mpr h.state)
  exact add_subset (horner_subset (fun _ _ => Subset.rfl) Subset.rfl)
    (mul_subset profileLevelOffsets_subset Subset.rfl)

lemma slope_subset : profileCellSlopeRange R.coeff R.mesh.zp ⊆ (R.vp : Set ℝ) := by
  refine Subset.trans ?_ (NonemptyInterval.coe_subset_coe.mpr h.slope)
  exact add_subset (ProfileInterval.slope_subset (fun _ _ => Subset.rfl) Subset.rfl)
    (mul_subset profileLevelOffsets_subset Subset.rfl)

theorem cellTest :
    IsProfileCellTest t R.coeff R.mesh.zz R.mesh.zp R.vpp (R.pt 6) := by
  have ha := h.mesh.products.1
  have hb := h.mesh.products.2
  refine ⟨(vpp_subset ha hb h.slope_subset h.domain.1 h.domain.2).trans
      (NonemptyInterval.coe_subset_coe.mpr h.curvature),
    fun _ hv => h.stateLo.trans_le (h.state_subset hv).1,
    fun _ hd => (abs_le_magnitude (h.slope_subset hd)).trans_lt h.slopeBound,
    fun _ hd => ⟨h.second.1.trans_le hd.1, hd.2.trans_lt h.second.2⟩, ?_, ?_⟩
  · intro _ hd
    have hg := add_subset hb h.slope_subset hd
    exact ⟨h.gSlope.1.trans_le hg.1, hg.2.trans_lt h.gSlope.2⟩
  · intro _ hd
    exact (abs_le_magnitude (add_subset ha (Subset.rfl (s := (R.vpp : Set ℝ))) hd)).trans_lt
      h.gSecond

theorem exists_row (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (he : IsProfileEntry x Z R.v R.mesh.z) :
    ∃ V Y : ℝ → ℝ → ℝ, (∀ c ∈ boxI, V c t = x c) ∧ (∀ c ∈ boxI, Y c t = Z c) ∧
      IsProfileRow V Y t R.coeff R.mesh.z R.mesh.zz R.mesh.zp R.vpp (R.pt 6) := by
  have h₀ : Icc ((R.p 6).center - 0.012) ((R.p 6).center + 0.012) ⊆ (R.pt 0 : Set ℝ) := by
    rw [h.start]
    exact fun _ hp => h.mesh.coord hp
  exact h.mesh.meshBox.exists_bounded_step
    (L := fun i => (R.pt i).fst) (U := fun i => (R.pt i).snd) ha ht
    (dist_le_radius he.reference) he.level h.mesh.sensitivityBox he.sensitivity
    h.mesh.fieldRange h₀ (h.first.steps h.mesh Subset.rfl) (h.coeffs_subset ha ht)
    (h.last.steps h.mesh h.state_subset) h.cellTest

theorem next_entry (hr : IsProfileRow V Y t R.coeff R.mesh.z R.mesh.zz R.mesh.zp R.vpp (R.pt 6)) :
    let s := t + 1 / 1024
    IsProfileEntry (fun c => V c s) (fun c => Y c s) v' z' ∧
    dist (V profileRef s) v'.center < 1 / 10 ^ 17 := by
  have hδ := singleton_subset_iff.mpr (NonemptyInterval.mem_pure_self (1 / 1024 : ℝ))
  have hv : profileHorner R.coeff {1 / 1024} 14 ⊆ closedBall v'.center v'.radius := by
    rw [← coe_closedBall]
    exact (horner_subset (vc := R.vc) (fun _ _ => Subset.rfl) hδ).trans
      (NonemptyInterval.coe_subset_coe.mpr h.nextV)
  have hz : (R.mesh.z : Set ℝ) + {1 / 1024} * (R.mesh.zp : Set ℝ) ⊆ (z' : Set ℝ) := by
    refine Subset.trans ?_ (NonemptyInterval.coe_subset_coe.mpr h.nextZ)
    exact add_subset Subset.rfl (mul_subset hδ Subset.rfl)
  obtain ⟨hd, hlevel, hZ⟩ := hr.polynomial.next_entry hr.sensitivity hv hz
  refine ⟨⟨?_, hlevel, hZ⟩, hd.trans_lt h.width⟩
  rw [← SetLike.mem_coe, coe_closedBall]
  exact mem_closedBall.mpr hd

theorem exists_step (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (he : IsProfileEntry x Z R.v R.mesh.z) :
    ∃ V Y : ℝ → ℝ → ℝ, (∀ c ∈ boxI, V c t = x c) ∧ (∀ c ∈ boxI, Y c t = Z c) ∧
      IsProfileRow V Y t R.coeff R.mesh.z R.mesh.zz R.mesh.zp R.vpp (R.pt 6) ∧
      IsProfileEntry (fun c => V c (t + 1 / 1024)) (fun c => Y c (t + 1 / 1024)) v' z' ∧
      dist (V profileRef (t + 1 / 1024)) v'.center < 1 / 10 ^ 17 := by
  obtain ⟨V, Y, hx, hZ, hr⟩ := h.exists_row ha ht he
  exact ⟨V, Y, hx, hZ, hr, h.next_entry hr⟩

end IsProfileRowTest
end DelaunayDirect.EndRegions
