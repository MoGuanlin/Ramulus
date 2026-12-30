import DelaunayDirect.EndRegions.ProfileContinuation
import DelaunayDirect.EndRegions.ProfileRowTests

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {a : ℝ} {n : ℕ} {R : ℕ → ProfileRowData} {V Y : ℝ → ℝ → ℝ}

structure IsProfileTableTest (a : ℝ) (n : ℕ) (R : ℕ → ProfileRowData) : Prop where
  initialV : profileRef * cos (r0_of a) - 1 ∈ (R 0).v
  initialZ : cos (r0_of a) ∈ (R 0).mesh.z
  step : ∀ i < n, IsProfileRowTest (profileTime a i) (R i) (R (i + 1)).v (R (i + 1)).mesh.z

theorem IsProfileTable.exists_append (h : IsProfileTable a n R V Y)
    (ha : IsCosineRoot a) (ht : profileTime a n ∈ domExt a)
    (hs : IsProfileRowTest (profileTime a n) (R n) (R (n + 1)).v (R (n + 1)).mesh.z) :
    ∃ W Z, IsProfileTable a (n + 1) R W Z := by
  obtain ⟨W, Z, hv, hy, hr, he, herr⟩ := hs.exists_step ha ht h.entry
  have hlt : profileTime a n < profileTime a n + 1 / 1024 :=
    lt_add_of_pos_right _ (by norm_num)
  refine ⟨fun c => joinCurve (profileTime a n) (V c) (W c),
    fun c => joinCurve (profileTime a n) (Y c) (Z c), Nat.succ_pos _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [profileTime_succ]
    exact regularODE_join ht.1 hlt.le (h.regular c hc) (hr.equation c hc)
      (fun r hmem => (hr.bounds c hc r hmem).pos) (hv c hc).symm
  · exact fun c hc => (joinCurve_left ht.1).trans (h.initial c hc)
  · intro c hc
    rw [profileTime_succ]
    exact profileZp_join ht.1 hlt.le (h.sensitivity c hc) (hr.sensitivity.equation c hc)
      (hv c hc).symm (hy c hc).symm
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with hi' | hi'
    · exact (h.row i hi').congr (fun _ _ _ hx => joinCurve_left (profileCell_subset hi' hx).2)
        (fun _ _ _ hx => joinCurve_left (profileCell_subset hi' hx).2)
    · subst i
      exact hr.congr (fun c hc _ hx => joinCurve_right (hv c hc).symm hx.1)
        (fun c hc _ hx => joinCurve_right (hy c hc).symm hx.1)
  · simpa only [profileTime_succ, joinCurve, ite_eq_right hlt.not_ge] using he
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with hi' | hi'
    · rw [joinCurve_left ((profileTime_strictMono a).monotone (show i + 1 ≤ n from hi'))]
      exact h.accurate i hi'
    · subst i
      rw [profileTime_succ, joinCurve, ite_eq_right hlt.not_ge]
      exact herr

theorem IsProfileTableTest.assemble (h : IsProfileTableTest a n R) (ha : IsCosineRoot a)
    (hn : 1 ≤ n) (hstop : n ≤ 1238) : ∃ V Y, IsProfileTable a n R V Y := by
  induction n, hn using Nat.le_induction with
  | base =>
    have ht := (profileTime_mem_iff (i := 0) ha).mpr (by decide)
    have hs := h.step 0 (by decide)
    rw [profileTime_zero] at hs ht
    obtain ⟨V, Y, hv, hy, hr, he, herr⟩ :=
      hs.exists_step ha ht (IsProfileEntry.initial h.initialV h.initialZ)
    have h₁ : profileTime a 1 = r0_of a + 1 / 1024 := by simp [profileTime]
    refine ⟨V, Y, by decide, ?_, hy, ?_, ?_, ?_, ?_⟩
    · rw [h₁]
      exact fun c hc => ⟨hv c hc, fun r hmem =>
        ⟨(hr.bounds c hc r hmem).pos, hr.equation c hc r hmem⟩⟩
    · rw [h₁]
      exact hr.sensitivity.equation
    · intro i hi
      rw [Nat.lt_one_iff.mp hi, profileTime_zero]
      exact hr
    · rw [h₁]
      exact he
    · intro i hi
      rw [Nat.lt_one_iff.mp hi, zero_add, h₁]
      exact herr
  | succ n hn ih =>
    have hprev : IsProfileTableTest a n R :=
      ⟨h.initialV, h.initialZ, fun i hi => h.step i (Nat.lt_succ_of_lt hi)⟩
    obtain ⟨V, Y, hT⟩ := ih hprev (Nat.le_of_succ_le hstop)
    exact hT.exists_append ha ((profileTime_mem_iff ha).mpr hstop) (h.step n (Nat.lt_succ_self _))

theorem IsProfileTableTest.exists_profile (h : IsProfileTableTest a 1238 R) (ha : IsCosineRoot a) :
    ∃ V Y, IsProfileTable a 1238 R V Y ∧ ∀ c ∈ boxI,
      IsRegularODE a c (domExt a) (V c) ∧
      (∀ W, IsRegularODE a c (domExt a) W → EqOn (V c) W (domExt a)) ∧
      ∀ r ∈ domExt a, HasDerivWithinAt (fun d => V d r) (Y c r) boxI c ∧
        ProfileBoundsAt c r (V c r) (Y c r) := by
  obtain ⟨V, Y, ht⟩ := h.assemble ha (by decide) le_rfl
  have hsub : domExt a ⊆ Icc (r0_of a) (profileTime a 1238) :=
    Icc_subset_Icc le_rfl (profileTime_last ha).2.le
  refine ⟨V, Y, ht, fun c hc => ?_⟩
  have hv := ht.regular c hc
  have he : IsRegularODE a c (domExt a) (V c) := by
    refine ⟨hv.1, fun r hr => ?_⟩
    obtain ⟨hpos, hd⟩ := hv.2 r (hsub hr)
    exact ⟨hpos, hd.mono hsub⟩
  exact ⟨he, fun _ hw => regularODE_unique ha hc (b := 204 / 100) (by norm_num) he hw,
    fun _ hr => ⟨ht.level hc (hsub hr), ht.bounds hc (hsub hr)⟩⟩

end DelaunayDirect.EndRegions
