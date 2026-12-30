import DelaunayDirect.EndRegions.ProfileMeshPolynomial
import DelaunayDirect.EndRegions.ProfileStateTube
import DelaunayDirect.EndRegions.ProfileTaylorCurvature

noncomputable section
namespace DelaunayDirect.EndRegions

open Function Real Set
open scoped Pointwise

variable {c r : ℝ} {J W Q D : Set ℝ} {V P : ℕ → Set ℝ}
    {v p : ℕ → ℝ} {k N : ℕ}

def profileTaylorState (c : ℝ) (J : Set ℝ) (V P : ℕ → Set ℝ) (k : ℕ) : ℕ → Set ℝ :=
  let rhs := profileSeriesHRange V (profileSeriesA c J) (profileSeriesB c J) P
  update V (k + 1) (rhs k / {(k + 1 : ℝ)})

def profileTaylorCoord (c : ℝ) (J D : Set ℝ) (V P : ℕ → Set ℝ) (k : ℕ) : ℕ → Set ℝ :=
  let stat := profileSeriesHpRange V (profileSeriesA c J) (profileSeriesB c J)
    (profileSeriesPrefix P k)
  update P (k + 1) (-(stat (k + 1)) / D)

private lemma mem_append (hv : ∀ i ≤ k, v i ∈ V i) (hx : v (k + 1) ∈ W) :
    ∀ i ≤ k + 1, v i ∈ update V (k + 1) W i := by
  intro i hi
  rcases hi.eq_or_lt with rfl | h
  · rwa [update_self]
  rw [update_of_ne h.ne]
  exact hv i (Nat.le_of_lt_succ h)

lemma IsProfileTaylor.state_mem (h : IsProfileTaylor c r v p N) (hk : k < N)
    (hr : r ∈ J) (hv : ∀ i ≤ k, v i ∈ V i) (hp : ∀ i ≤ k, p i ∈ P i)
    (hP : P 0 ⊆ Ioo (0 : ℝ) 1) :
    ∀ i ≤ k + 1, v i ∈ profileTaylorState c J V P k i := by
  refine mem_append hv ?_
  rw [h.state k hk]
  exact Set.div_mem_div (profileTimeH_coeff_mem c hr hv hp hP) (mem_singleton _)

lemma IsProfileTaylor.coord_mem (h : IsProfileTaylor c r v p N) (hk : k + 1 < N)
    (hr : r ∈ J) (hv : ∀ i ≤ k + 1, v i ∈ V i) (hp : ∀ i ≤ k, p i ∈ P i)
    (hP : P 0 ⊆ Ioo (0 : ℝ) 1) (hd : profileHpp (v 0) (c * sin r) (p 0) ∈ D) :
    ∀ i ≤ k + 1, p i ∈ profileTaylorCoord c J D V P k i := by
  refine mem_append hp ?_
  rw [h.coord k hk]
  have hn := profileTimeHp_coeff_mem (n := k + 1) (k := k) c hr hv hp hP
  exact Set.div_mem_div (Set.neg_mem_neg.mpr hn) hd

def profileTaylorRanges (c : ℝ) (J W Q D : Set ℝ) : ℕ → (ℕ → Set ℝ) × (ℕ → Set ℝ)
  | 0 =>
    let V := fun i : ℕ => if i = 0 then W else {0}
    let P := fun i : ℕ => if i = 0 then Q else {0}
    (profileTaylorState c J V P 0, P)
  | k + 1 =>
    let prev := profileTaylorRanges c J W Q D k
    let P := profileTaylorCoord c J D prev.1 prev.2 k
    (profileTaylorState c J prev.1 P (k + 1), P)

@[simp] lemma profileTaylorRanges_coord_zero (c : ℝ) (J W Q D : Set ℝ) (k : ℕ) :
    (profileTaylorRanges c J W Q D k).2 0 = Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [profileTaylorRanges, profileTaylorCoord, update_of_ne (Nat.succ_ne_zero k).symm, ih]

theorem IsProfileTaylor.ranges (h : IsProfileTaylor c r v p N)
    (ht : IsProfileTaylorTest c J W Q D) (hr : r ∈ J) (hv : v 0 ∈ W) (hp : p 0 ∈ Q)
    (hk : k < N) :
    let out := profileTaylorRanges c J W Q D k
    (∀ i ≤ k + 1, v i ∈ out.1 i) ∧ (∀ i ≤ k, p i ∈ out.2 i) := by
  induction k with
  | zero =>
    let V := fun i : ℕ => if i = 0 then W else {0}
    let P := fun i : ℕ => if i = 0 then Q else {0}
    have hV (i : ℕ) (hi : i ≤ 0) : v i ∈ V i := by simpa [V, Nat.eq_zero_of_le_zero hi] using hv
    have hP (i : ℕ) (hi : i ≤ 0) : p i ∈ P i := by simpa [P, Nat.eq_zero_of_le_zero hi] using hp
    exact ⟨h.state_mem hk hr hV hP ht.domain, hP⟩
  | succ k ih =>
    let prev := profileTaylorRanges c J W Q D k
    obtain ⟨hV, hP⟩ := ih (Nat.lt_of_succ_lt hk)
    have h₀ : prev.2 0 ⊆ Ioo (0 : ℝ) 1 := by
      rw [profileTaylorRanges_coord_zero]
      exact ht.domain
    have hP' := h.coord_mem hk hr hV hP h₀ (ht.divisor hr hv hp).1
    have h₀' : profileTaylorCoord c J D prev.1 prev.2 k 0 ⊆ Ioo (0 : ℝ) 1 := by
      simpa only [profileTaylorCoord, update_of_ne (Nat.succ_ne_zero k).symm] using h₀
    exact ⟨h.state_mem hk hr hV hP' h₀', hP'⟩

variable {t : ℝ} {J₀ E R D₀ : Set ℝ}

def profileTaylorVC (J W Q D : Set ℝ) : ℕ → Set ℝ :=
  (profileTaylorRanges profileRef J W Q D 13).1

theorem IsProfileTaylorTest.range_subset (h : IsProfileTaylorTest profileRef J W Q D)
    (hr : J₀ ⊆ J) (hv : E ⊆ W) (hp : R ⊆ Q) :
    ∀ i ≤ 14, profileTaylorRange J₀ E R i ⊆ profileTaylorVC J W Q D i := by
  rintro i hi _ ⟨s, hs, v, p, hv₀, hp₀, hrec, rfl⟩
  exact (hrec.ranges h (hr hs) (hv hv₀) (hp hp₀) (k := 13) (by decide)).1 i hi

def profileTaylorSplice (entry tube : ℕ → Set ℝ) (i : ℕ) : Set ℝ :=
  if i < 14 then entry i else tube i

theorem profileCellCoeffs_subset_ranges (hp : MapsTo (odeP profileRef t) E R)
    (ht : t ∈ J₀) (he : IsProfileTaylorTest profileRef J₀ E R D₀)
    (hcell : profileCell t ⊆ J) (hc : IsProfileTaylorTest profileRef J W Q D) :
    ∀ i ≤ 14, profileCellCoeffs t E W Q i ⊆
      profileTaylorSplice (profileTaylorVC J₀ E R D₀) (profileTaylorVC J W Q D) i := by
  refine profileCellCoeffs_subset hp ?_ ?_
  · intro i hi
    rw [profileTaylorSplice, ite_eq_left hi]
    exact he.range_subset (singleton_subset_iff.mpr ht) Subset.rfl Subset.rfl i hi.le
  · rw [profileTaylorSplice, ite_eq_right (lt_irrefl 14)]
    exact hc.range_subset hcell Subset.rfl Subset.rfl 14 le_rfl

open DirectModel Metric

def profileCellTaylorRanges (t : ℝ) (E R W Q : Set ℝ) : ℕ → Set ℝ :=
  let coeff := fun J V P =>
    profileTaylorVC J V P (profileHppRange V (profileSeriesB profileRef J 0) P)
  profileTaylorSplice (coeff {t} E R) (coeff (profileCell t) W Q)

theorem IsProfileMeshBox.coeffs_subset {a m ρ l u B : ℝ} {H z zz zp : Set ℝ}
    (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hs : IsProfileSensitivityBox t l u z zz zp) (hH : ∀ y ∈ H, |y| ≤ B)
    (hp : MapsTo (odeP profileRef t) (closedBall m ρ) R)
    (hR : R ⊆ Icc l u) (hQ : Q ⊆ Icc l u) (hw : u - l ≤ 0.025) :
    let E := closedBall m ρ
    let W := profileNarrowTube m ρ H z
    ∀ i ≤ 14, profileCellCoeffs t E W Q i ⊆ profileCellTaylorRanges t E R W Q i := by
  have hl : 0 < l := lt_trans (by norm_num) h.lo
  have hu : u < 1 := h.hi.trans (by norm_num)
  have hb (r : ℝ) (hr : r ∈ profileCell t) : 1.1 < profileRef * sin r :=
    profile_b_lower ha profileRef_mem ⟨ht.1.trans hr.1, hr.2.trans (add_le_add_left ht.2 _)⟩
  have ht₀ : t ∈ profileCell t := left_mem_Icc.mpr (by linarith)
  have he : closedBall m ρ ⊆ Ioi 0 :=
    fun x hx => h.pos x (closedBall_subset_closedBall (by linarith) hx)
  have hz (y : ℝ) (hy : y ∈ z) : |y| ≤ 40 := (hs.bound y (hs.enlarged hy)).le
  have hn : profileNarrowTube m ρ H z ⊆ Ioi 0 :=
    fun x hx => h.pos x (ball_subset_closedBall (h.narrow_subset hH hz hx))
  have hb₀ (r : ℝ) (hr : r ∈ ({t} : Set ℝ)) := hb r (singleton_subset_iff.mpr ht₀ hr)
  exact profileCellCoeffs_subset_ranges hp (mem_singleton _)
    (.of_bracket he hb₀ hR hl hu hw) Subset.rfl (.of_bracket hn hb hQ hl hu hw)

end DelaunayDirect.EndRegions
