import DelaunayDirect.EndRegions.ProfileMeshNewton
import DelaunayDirect.EndRegions.ProfileTable

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Real Set
open scoped Pointwise

variable {a c r t v y m ρ l u B : ℝ} {P D₂ H z zz zp : Set ℝ}
    {A : ℕ → Set ℝ} {L U : ℕ → ℝ} {V Y : ℝ → ℝ → ℝ}

structure IsProfileCellTest (t : ℝ) (A : ℕ → Set ℝ) (zz zp D₂ P : Set ℝ) : Prop where
  enclose : profileVppRange boxI (profileCell t) P (profileCellSlopeRange A zp) ⊆ D₂
  state : profileCellStateRange A zz ⊆ Ioi 0.0025
  slope : ∀ d ∈ profileCellSlopeRange A zp, |d| < 0.22
  second : D₂ ⊆ Ioo 0 0.8
  gSlope : boxI * (sin '' profileCell t) + profileCellSlopeRange A zp ⊆ Ioo 0.95 1.6
  gSecond : ∀ d ∈ boxI * (cos '' profileCell t) + D₂, |d| < 1.9

theorem IsProfileCellTest.bounds (h : IsProfileCellTest t A zz zp D₂ P)
    (hc : c ∈ boxI) (hr : r ∈ profileCell t) (hb : 1.1 < c * sin r)
    (hp₀ : odeP c r v ∈ Ioo (0.05 : ℝ) 0.8) (hy : |y| < 40)
    (hv : v ∈ profileCellStateRange A zz) (hd : odeRHS c r v ∈ profileCellSlopeRange A zp)
    (hp : odeP c r v ∈ P) : profileVpp c r v ∈ D₂ ∧ ProfileBoundsAt c r v y := by
  have hd₂ := h.enclose (profileVpp_mem hc hr hp hd)
  exact ⟨hd₂, hb, hp₀, h.state hv, h.slope _ hd, h.second hd₂, hy,
    h.gSlope (Set.add_mem_add (Set.mul_mem_mul hc (mem_image_of_mem sin hr)) hd),
    h.gSecond _ (Set.add_mem_add (Set.mul_mem_mul hc (mem_image_of_mem cos hr)) hd₂)⟩

theorem IsProfileSensitivity.congr {W Z : ℝ → ℝ → ℝ}
    (h : IsProfileSensitivity V Y t z zz zp)
    (hv : ∀ c ∈ boxI, EqOn (W c) (V c) (profileCell t))
    (hy : ∀ c ∈ boxI, EqOn (Z c) (Y c) (profileCell t)) :
    IsProfileSensitivity W Z t z zz zp where
  level c hc r hr := by
    rw [hy c hc hr]
    exact (h.level c hc r hr).congr_of_mem (fun d hd => hv d hd hr) hc
  equation c hc r hr := by
    dsimp only
    rw [hv c hc hr, hy c hc hr]
    exact (h.equation c hc r hr).congr_of_mem (fun _ hs => hy c hc hs) hr
  mem c hc r hr := by rw [hy c hc hr]; exact h.mem c hc r hr
  slope c hc r hr := by rw [hv c hc hr, hy c hc hr]; exact h.slope c hc r hr
  bound c hc r hr := by rw [hy c hc hr]; exact h.bound c hc r hr
  endpoint c hc := by
    rw [hy c hc (right_mem_Icc.mpr (by linarith))]
    exact h.endpoint c hc

theorem IsProfileRow.congr {W Z : ℝ → ℝ → ℝ} (h : IsProfileRow V Y t A z zz zp D₂ P)
    (hv : ∀ c ∈ boxI, EqOn (W c) (V c) (profileCell t))
    (hy : ∀ c ∈ boxI, EqOn (Z c) (Y c) (profileCell t)) :
    IsProfileRow W Z t A z zz zp D₂ P where
  equation c hc r hr := by
    rw [hv c hc hr]
    exact (h.equation c hc r hr).congr_of_mem (fun _ hs => hv c hc hs) hr
  polynomial r hr D hd := by
    rw [hv _ profileRef_mem hr]
    exact h.polynomial r hr D hd
  sensitivity := h.sensitivity.congr hv hy
  coord c hc r hr := by rw [hv c hc hr]; exact h.coord c hc r hr
  second c hc r hr := by rw [hv c hc hr]; exact h.second c hc r hr
  bounds c hc r hr := by rw [hv c hc hr, hy c hc hr]; exact h.bounds c hc r hr

theorem IsProfileRow.ranges (h : IsProfileRow V Y t A z zz zp D₂ P)
    (hc : c ∈ boxI) (hr : r ∈ profileCell t) :
    let J := profileCell t
    V c r ∈ profileCellStateRange A zz ∧ derivWithin (V c) J r ∈ profileCellSlopeRange A zp ∧
    Y c r ∈ zz ∧ derivWithin (Y c) J r ∈ zp ∧ derivWithin (derivWithin (V c) J) J r ∈ D₂ ∧
    odeP c r (V c r) ∈ P := by
  have hJ : UniqueDiffOn ℝ (profileCell t) := uniqueDiffOn_Icc (by linarith)
  have hb (d : ℝ) (hd : d ∈ boxI) := h.bounds d hd r hr
  obtain ⟨hv, hd⟩ := h.polynomial.level_bounds h.sensitivity hc hr
    (fun d h => (hb d h).pos) (fun d h => (hb d h).regular)
  have h₂ := profile_second_within (h.equation c hc) hJ hr (hb c hc).pos (hb c hc).regular
  dsimp only
  rw [(h.equation c hc r hr).derivWithin (hJ r hr),
    (h.sensitivity.equation c hc r hr).derivWithin (hJ r hr), h₂.derivWithin (hJ r hr)]
  exact ⟨hv, hd, interior_subset (h.sensitivity.mem c hc r hr), h.sensitivity.slope c hc r hr,
    h.second c hc r hr, h.coord c hc r hr⟩

theorem IsProfileMeshBox.exists_bounded_step {x Z : ℝ → ℝ}
    (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hx : dist (x profileRef) m ≤ ρ) (hdx : ∀ d ∈ boxI, HasDerivWithinAt x (Z d) boxI d)
    (hs : IsProfileSensitivityBox t l u z zz zp) (hz : MapsTo Z boxI z)
    (hH : IsProfileFieldRange t m ρ l u H) (h₀ : Icc l u ⊆ Icc (L 0) (U 0))
    (hn : ∀ i < 3, IsProfileNewtonStep (profileCell t) (profileNarrowTube m ρ H z)
      (L i) (U i) (L (i + 1)) (U (i + 1)))
    (hA : ∀ i ≤ 14, profileCellCoeffs t (closedBall m ρ) (profileNarrowTube m ρ H z)
      (Icc (L 3) (U 3)) i ⊆ A i)
    (hn' : ∀ i < 3, IsProfileNewtonStep (profileCell t) (profileCellStateRange A zz)
      (L (3 + i)) (U (3 + i)) (L (3 + (i + 1))) (U (3 + (i + 1))))
    (htest : IsProfileCellTest t A zz zp D₂ (Icc (L 6) (U 6))) :
    ∃ V Y : ℝ → ℝ → ℝ, (∀ c ∈ boxI, V c t = x c) ∧ (∀ c ∈ boxI, Y c t = Z c) ∧
      IsProfileRow V Y t A z zz zp D₂ (Icc (L 6) (U 6)) := by
  obtain ⟨V, Y, he, hV, hY, hs', hpoly, hmem⟩ :=
    h.exists_polynomial_step ha ht hx hdx hs hz hH h₀ hn hA
  have step (c : ℝ) (hc : c ∈ boxI) (r : ℝ) (hr : r ∈ profileCell t) :
      odeP c r (V c r) ∈ Icc (L 6) (U 6) ∧ profileVpp c r (V c r) ∈ D₂ ∧
      ProfileBoundsAt c r (V c r) (Y c r) := by
    obtain ⟨hv, hp, hw, hd⟩ := hmem c hc r hr
    have hp' := odeP_mem_newton_steps (L := fun i => L (3 + i)) (U := fun i => U (3 + i))
      hn' hc hr hw hv (regular ha ht hc hr) hp
    have hb := profile_b_lower ha hc ⟨ht.1.trans hr.1, hr.2.trans (add_le_add_left ht.2 _)⟩
    have hp₀ := (h.solution_mem_bracket ha ht hx hdx he hV (hs.entry_bound hz) hc hr).2
    exact ⟨hp', htest.bounds hc hr hb ⟨h.lo.trans_le hp₀.1, hp₀.2.trans_lt h.hi⟩
      (hs'.bound c hc r hr) hw hd hp'⟩
  exact ⟨V, Y, he, hY, hV, hpoly, hs', fun c hc r hr => (step c hc r hr).1,
    fun c hc r hr => (step c hc r hr).2.1, fun c hc r hr => (step c hc r hr).2.2⟩

end DelaunayDirect.EndRegions
