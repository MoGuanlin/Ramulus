import DelaunayDirect.EndRegions.ProfileSensitivity
import DelaunayDirect.EndRegions.ProfileStateTube
import DelaunayDirect.EndRegions.ProfileMeshPolynomial

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Real Set

variable {a c r v t m ρ l u l' u' B : ℝ} {J W H z zz zp : Set ℝ} {L U : ℕ → ℝ}

structure IsProfileNewtonStep (J W : Set ℝ) (l u l' u' : ℝ) : Prop where
  domain : Icc l u ⊆ Ioo (0 : ℝ) 1
  update : ∀ c ∈ boxI, ∀ r ∈ J, ∀ v ∈ W, ∀ q ∈ Icc l u, 0 < profileHpp v (c * sin r) q →
    let p := (l + u) / 2
    let y := p - profileHp v (c * cos r) (c * sin r) p / profileHpp v (c * sin r) q
    y ∈ Icc l u → y ∈ Icc l' u'

theorem IsProfileNewtonStep.mem (h : IsProfileNewtonStep J W l u l' u')
    (hc : c ∈ boxI) (hr : r ∈ J) (hv : v ∈ W) (hv₀ : 0 < v) (hb : 1 < c * sin r)
    (hp : odeP c r v ∈ Icc l u) : odeP c r v ∈ Icc l' u' := by
  have hm : (l + u) / 2 ∈ Icc l u := by
    constructor <;> linarith only [hp.1, hp.2]
  obtain ⟨hold, q, hq, he⟩ := profileP_mem_newton (a := c * cos r) hv₀ hb h.domain hp hm
  have hg := profileHpp_pos hv₀ hb (h.domain hq)
  unfold odeP
  rw [← he] at hold ⊢
  exact h.update c hc r hr v hv q hq hg hold

theorem odeP_mem_newton_steps {n : ℕ}
    (hn : ∀ i < n, IsProfileNewtonStep J W (L i) (U i) (L (i + 1)) (U (i + 1)))
    (hc : c ∈ boxI) (hr : r ∈ J) (hv : v ∈ W) (hv₀ : 0 < v) (hb : 1 < c * sin r)
    (hp : odeP c r v ∈ Icc (L 0) (U 0)) : odeP c r v ∈ Icc (L n) (U n) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    exact (hn n (Nat.lt_succ_self n)).mem hc hr hv hv₀ hb
      (ih fun i hi => hn i (Nat.lt_succ_of_lt hi))

theorem IsProfileMeshBox.exists_enclosed_step {x Z : ℝ → ℝ}
    (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hx : dist (x profileRef) m ≤ ρ) (hdx : ∀ d ∈ boxI, HasDerivWithinAt x (Z d) boxI d)
    (hs : IsProfileSensitivityBox t l u z zz zp) (hz : MapsTo Z boxI z)
    (hH : IsProfileFieldRange t m ρ l u H) (h₀ : Icc l u ⊆ Icc (L 0) (U 0))
    (hn : ∀ i < 3, IsProfileNewtonStep (profileCell t) (profileNarrowTube m ρ H z)
      (L i) (U i) (L (i + 1)) (U (i + 1))) :
    ∃ V Y : ℝ → ℝ → ℝ, (∀ d ∈ boxI, V d t = x d) ∧
      (∀ d ∈ boxI, IsIntegralCurveOn (V d) (odeRHS d) (profileCell t)) ∧
      (∀ d ∈ boxI, Y d t = Z d) ∧ IsProfileSensitivity V Y t z zz zp ∧
      ∀ c ∈ boxI, ∀ r ∈ profileCell t, 0 < V c r ∧ V c r ∈ profileNarrowTube m ρ H z ∧
        odeP c r (V c r) ∈ Icc (L 3) (U 3) := by
  obtain ⟨V, hstep⟩ := h.exists_step ha ht hx hdx (hs.entry_bound hz)
  have he (d : ℝ) (hd : d ∈ boxI) := (hstep d hd).1
  have hV (d : ℝ) (hd : d ∈ boxI) := (hstep d hd).2.1
  obtain ⟨Y, hY, hb⟩ := h.exists_sensitivity_bounds ha ht hx hdx he hV hs hz
  refine ⟨V, Y, he, hV, hY, hb, fun c hc r hr => ?_⟩
  obtain ⟨hv, _, _, hp⟩ := (hstep c hc).2.2.2.1 r hr
  have hw := h.solution_mem_narrow ha ht hx hdx he hV hs hz hH hc hr
  exact ⟨hv, hw, odeP_mem_newton_steps hn hc hr hw hv (regular ha ht hc hr)
    (h₀ (Ioo_subset_Icc_self hp))⟩

open scoped ContDiff

theorem IsProfileMeshBox.exists_taylor_step {x Z : ℝ → ℝ}
    (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hx : dist (x profileRef) m ≤ ρ) (hdx : ∀ d ∈ boxI, HasDerivWithinAt x (Z d) boxI d)
    (hs : IsProfileSensitivityBox t l u z zz zp) (hz : MapsTo Z boxI z)
    (hH : IsProfileFieldRange t m ρ l u H) (h₀ : Icc l u ⊆ Icc (L 0) (U 0))
    (hn : ∀ i < 3, IsProfileNewtonStep (profileCell t) (profileNarrowTube m ρ H z)
      (L i) (U i) (L (i + 1)) (U (i + 1))) :
    ∃ V Y : ℝ → ℝ → ℝ, (∀ d ∈ boxI, V d t = x d) ∧
      (∀ d ∈ boxI, IsIntegralCurveOn (V d) (odeRHS d) (profileCell t)) ∧
      (∀ d ∈ boxI, Y d t = Z d) ∧ IsProfileSensitivity V Y t z zz zp ∧
      (∀ c ∈ boxI, ∀ r ∈ profileCell t, 0 < V c r ∧ V c r ∈ profileNarrowTube m ρ H z ∧
        odeP c r (V c r) ∈ Icc (L 3) (U 3)) ∧
      let W := V profileRef
      let P := fun r => odeP profileRef r (W r)
      ContDiffOn ℝ ∞ W (profileCell t) ∧ ContDiffOn ℝ ∞ P (profileCell t) ∧
      ∀ r ∈ profileCell t, IsProfileTaylor profileRef r
        (profileCoeff (profileCell t) r W) (profileCoeff (profileCell t) r P) 14 := by
  obtain ⟨V, Y, he, hV, hY, hs', hb⟩ := h.exists_enclosed_step ha ht hx hdx hs hz hH h₀ hn
  have hJ : UniqueDiffOn ℝ (profileCell t) := uniqueDiffOn_Icc (by linarith)
  obtain ⟨hw, hp, hcoeff⟩ := profile_solution_taylor hJ (hV profileRef profileRef_mem)
    (fun r hr => (hb profileRef profileRef_mem r hr).1)
    (fun _ hr => regular ha ht profileRef_mem hr)
  exact ⟨V, Y, he, hV, hY, hs', hb, hw, hp, fun r hr => hcoeff r hr 14⟩

open scoped Pointwise

variable {A : ℕ → Set ℝ} {V Y : ℝ → ℝ → ℝ}

theorem IsProfilePolynomial.next_entry {z' : Set ℝ} (h : IsProfilePolynomial (V profileRef) t A)
    (hs : IsProfileSensitivity V Y t z zz zp)
    (hv : profileHorner A {1 / 1024} 14 ⊆ closedBall m ρ) (hz : z + {1 / 1024} * zp ⊆ z') :
    let s := t + 1 / 1024
    dist (V profileRef s) m ≤ ρ ∧
    (∀ c ∈ boxI, HasDerivWithinAt (fun d => V d s) (Y c s) boxI c) ∧
    MapsTo (fun c => Y c s) boxI z' :=
  ⟨mem_closedBall.mp (hv h.endpoint), hs.next_entry hz⟩

def profileCellStateRange (A : ℕ → Set ℝ) (zz : Set ℝ) : Set ℝ :=
  profileHorner A (Icc 0 (1 / 1024)) 14 + (boxI - {profileRef}) * zz

def profileCellSlopeRange (A : ℕ → Set ℝ) (zp : Set ℝ) : Set ℝ :=
  profileHorner (profileSlopeRange A) (Icc 0 (1 / 1024)) 13 + (boxI - {profileRef}) * zp

theorem IsProfilePolynomial.level_bounds (h : IsProfilePolynomial (V profileRef) t A)
    (hs : IsProfileSensitivity V Y t z zz zp) (hc : c ∈ boxI) (hr : r ∈ profileCell t)
    (hv : ∀ d ∈ boxI, 0 < V d r) (hb : ∀ d ∈ boxI, 1 < d * sin r) :
    V c r ∈ profileCellStateRange A zz ∧ odeRHS c r (V c r) ∈ profileCellSlopeRange A zp := by
  obtain ⟨hv₀, hp₀⟩ := h r hr _ (profileCell_offset hr)
  obtain ⟨hdv, hdp⟩ := hs.level_increments hr hv hb hc
  exact ⟨by simpa only [profileCellStateRange, add_sub_cancel] using Set.add_mem_add hv₀ hdv,
    by simpa only [profileCellSlopeRange, add_sub_cancel] using Set.add_mem_add hp₀ hdp⟩

theorem IsProfileMeshBox.exists_polynomial_step {x Z : ℝ → ℝ}
    (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hx : dist (x profileRef) m ≤ ρ) (hdx : ∀ d ∈ boxI, HasDerivWithinAt x (Z d) boxI d)
    (hs : IsProfileSensitivityBox t l u z zz zp) (hz : MapsTo Z boxI z)
    (hH : IsProfileFieldRange t m ρ l u H) (h₀ : Icc l u ⊆ Icc (L 0) (U 0))
    (hn : ∀ i < 3, IsProfileNewtonStep (profileCell t) (profileNarrowTube m ρ H z)
      (L i) (U i) (L (i + 1)) (U (i + 1)))
    (hA : ∀ i ≤ 14, profileCellCoeffs t (closedBall m ρ) (profileNarrowTube m ρ H z)
      (Icc (L 3) (U 3)) i ⊆ A i) :
    ∃ V Y : ℝ → ℝ → ℝ, (∀ d ∈ boxI, V d t = x d) ∧
      (∀ d ∈ boxI, IsIntegralCurveOn (V d) (odeRHS d) (profileCell t)) ∧
      (∀ d ∈ boxI, Y d t = Z d) ∧ IsProfileSensitivity V Y t z zz zp ∧
      IsProfilePolynomial (V profileRef) t A ∧
      ∀ c ∈ boxI, ∀ r ∈ profileCell t, 0 < V c r ∧ odeP c r (V c r) ∈ Icc (L 3) (U 3) ∧
        V c r ∈ profileCellStateRange A zz ∧ odeRHS c r (V c r) ∈ profileCellSlopeRange A zp := by
  obtain ⟨V, Y, he, hV, hY, hs', hb, hf, _, hc⟩ := h.exists_taylor_step ha ht hx hdx hs hz hH h₀ hn
  have he₀ : V profileRef t ∈ closedBall m ρ := by
    rw [he profileRef profileRef_mem]
    exact mem_closedBall.mpr hx
  have hp := (IsProfilePolynomial.of_taylor (hV profileRef profileRef_mem) hf he₀
    (fun r hr => (hb profileRef profileRef_mem r hr).2) hc).mono hA
  refine ⟨V, Y, he, hV, hY, hs', hp, fun c hc r hr => ?_⟩
  exact ⟨(hb c hc r hr).1, (hb c hc r hr).2.2, hp.level_bounds hs' hc hr
    (fun d hd => (hb d hd r hr).1) (fun _ hd => regular ha ht hd hr)⟩

end DelaunayDirect.EndRegions
