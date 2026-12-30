import DelaunayDirect.SignChanges.ProfileCrossing
import DelaunayDirect.SignChanges.ProfileMiddle
import DelaunayDirect.SignChanges.ProfileStart

namespace DelaunayDirect.SignChanges

open DirectModel Real Set Filter
open scoped Topology

noncomputable section

theorem deriv_image_of_param {x k : ℝ → ℝ} {r p u : ℝ} {J : Set ℝ}
    (hJ : IsCompact J) (hc : ContinuousOn x J) (hi : InjOn x J) (hr : r ∈ J)
    (hu : 0 < u) (hx : HasDerivWithinAt x u J r)
    (hk : HasDerivWithinAt (fun t => k (x t)) (p * u) J r) :
    HasDerivWithinAt k p (x '' J) (x r) := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hx hk ⊢
  have ht := hk.div hx hu.ne'
  rw [mul_div_cancel_right₀ _ hu.ne'] at ht
  intro U hU
  obtain ⟨W, ho, hw, hsub⟩ := mem_nhdsWithin.mp (mem_map.mp (ht hU))
  have hclosed := ((hJ.diff ho).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  refine mem_map.mpr (mem_nhdsWithin.mpr ⟨_, hclosed.isOpen_compl, ?_, ?_⟩)
  · rintro ⟨t, ht, he⟩
    exact ht.2 ((hi ht.1 hr he).symm ▸ hw)
  · rintro _ ⟨hout, ⟨t, ht, rfl⟩, hne⟩
    have htw : t ∈ W := by
      by_contra hn
      exact hout ⟨t, ⟨ht, hn⟩, rfl⟩
    have htr : t ≠ r := fun he => hne (congrArg x he)
    simpa only [mem_preimage, Pi.div_apply, slope_def_field,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr htr)] using hsub ⟨htw, ht, htr⟩

theorem Parametrizes.deriv_on_piece {D : Candidates} {T v a b r p : ℝ} {x : ℝ → ℝ}
    (h : Parametrizes D T v x) (hr : r ∈ Icc T (π - T))
    (hJ : Icc a b ⊆ Icc T (π - T))
    (hd : r ∈ Icc a b → ∃ u, 0 < u ∧ HasDerivWithinAt x u (Icc a b) r ∧
      HasDerivWithinAt (fun t => D.k v (x t)) (p * u) (Icc a b) r) :
    HasDerivWithinAt (D.k v) p (x '' Icc a b) (x r) := by
  have hc := h.continuous.mono hJ
  by_cases hj : r ∈ Icc a b
  · obtain ⟨u, hu, hx, hk⟩ := hd hj
    exact deriv_image_of_param isCompact_Icc hc (h.increasing.injOn.mono hJ) hj hu hx hk
  · apply HasFDerivWithinAt.of_notMem_closure
    rw [(isCompact_Icc.image_of_continuousOn hc).isClosed.closure_eq]
    rintro ⟨t, ht, he⟩
    exact hj (h.increasing.injOn (hJ ht) hr he ▸ ht)

namespace ProfileGrid

variable {M : MatchingRootBounds} {P : ProfileBounds M} {D : Candidates}
  {r₁ v r : ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ
local notation "β" => P.beta_ext
local notation "b" => β T
local notation "X" => frozenX β T r₁ v
local notation "dₛ" => (fun t => min v (frozenD β T r₁ t))

variable (P r₁ v) in
def FrozenPrice (k : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc T F, k (X t) = rawK C (profileB P) (dₛ t) t

theorem IsCrossing.free_subset_clock (h : IsCrossing P r₁) :
    Icc T r₁ ⊆ Icc T (knot M.a0 1788) := by
  have hl : (104 : ℝ) / 100 ≤ (ExitInterval.rat 104 100).hi := by
    simpa using (ExitInterval.mem_rat 104 100).2
  exact Icc_subset_Icc le_rfl (h.domain.2.trans (hl.trans (clock_end M.ha0_root).1.le))

theorem IsCrossing.cut_lt_start (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks) :
    T < b := by
  have ht : T < r₁ := M.hr0_bounds.2.trans (lt_trans (by norm_num) h.bracket.1)
  have ha := (clock_monotonicity P hs hc).1.mono h.free_subset_clock
  exact h.eq.symm.trans_lt (ha (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht)

theorem IsCrossing.angle_pieces (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    (hv : T ≤ v) :
    ∃ m ∈ Icc T r₁, β m = min v b ∧ (v = T → m = r₁) ∧ (b ≤ v → m = T) ∧
      EqOn dₛ (fun _ => min v b) (Icc T m) ∧ EqOn dₛ β (Icc m r₁) ∧
      EqOn dₛ (fun _ => T) (Icc r₁ F) := by
  have ha := ((clock_monotonicity P hs hc).1.mono h.free_subset_clock).antitoneOn
  have ht := left_mem_Icc.mpr h.domain.1
  have hu := right_mem_Icc.mpr h.domain.1
  have hb := (h.cut_lt_start hs hc).le
  obtain ⟨m, ⟨hm, he⟩, unique⟩ := h.existsUnique_level hs hc
    ⟨le_min hv hb, min_le_right v b⟩
  refine ⟨m, hm, he, ?_, ?_, ?_, ?_, ?_⟩
  · intro hvT
    exact (unique r₁ ⟨hu, by rw [hvT, min_eq_left hb, h.eq]⟩).symm
  · intro hvb
    exact (unique T ⟨ht, (min_eq_right hvb).symm⟩).symm
  · intro t htm
    have hj : t ∈ Icc T r₁ := ⟨htm.1, htm.2.trans hm.2⟩
    simp only [frozenD, hj.2, ↓reduceIte]
    exact le_antisymm (min_le_min le_rfl (ha ht hj hj.1))
      (le_min (min_le_left _ _) (he.ge.trans (ha hj hm htm.2)))
  · intro t hmt
    have hj : t ∈ Icc T r₁ := ⟨hm.1.trans hmt.1, hmt.2⟩
    simp only [frozenD, hj.2, ↓reduceIte]
    exact min_eq_right ((ha hm hj hmt.1).trans (he.le.trans (min_le_left _ _)))
  · intro t hrt
    rcases hrt.1.eq_or_lt with rfl | hl
    · simp [frozenD, h.eq, min_eq_right hv]
    · simp [frozenD, hl.not_ge, min_eq_right hv]

namespace FrozenPrice

variable (hk : FrozenPrice P r₁ v (D.k v))
  (hx : Parametrizes D (r0_of M.a0) v (frozenX P.beta_ext (r0_of M.a0) r₁ v))
include hk hx

theorem fixed_piece {l u a : ℝ} (hr : r ∈ Icc T F) (hj : Icc l u ⊆ Icc T F)
    (ha : EqOn dₛ (fun _ => a) (Icc l u)) :
    HasDerivWithinAt (D.k v) (derivWithin (rawK C (profileB P) (dₛ r)) (Icc T F) r)
      (X '' Icc l u) (X r) := by
  apply hx.deriv_on_piece hr hj
  intro h
  have he : EqOn X (fun t => t + sin a) (Icc l u) :=
    fun t ht => congrArg (fun d => t + sin d) (ha ht)
  have hp := rawK_partial C a (dProfileB P hr)
  have hu := uniqueDiffOn_Icc ((start_lt_root P).trans (root_bounds P).1) r hr
  refine ⟨1, one_pos, ?_, ?_⟩
  · exact ((hasDerivAt_id' r).add_const (sin a)).hasDerivWithinAt.congr_of_mem he h
  · rw [ha h, hp.derivWithin hu, mul_one]
    exact (hp.mono hj).congr_of_mem (fun t ht => by rw [hk t (hj ht), ha ht]) h

theorem free_piece (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    {m : ℝ} (hm : m ∈ Icc T r₁) (hr : r ∈ Icc T F) (ha : EqOn dₛ β (Icc m r₁)) :
    HasDerivWithinAt (D.k v) (derivWithin (rawK C (profileB P) (dₛ r)) (Icc T F) r)
      (X '' Icc m r₁) (X r) := by
  have hR := h.domain.2.trans (le_trans (by norm_num) P.hR_bounds.1.le)
  have hj : Icc m r₁ ⊆ Icc T F := Icc_subset_Icc hm.1 (hR.trans (root_bounds P).1.le)
  apply hx.deriv_on_piece hr hj
  intro hmem
  have hrS : r ∈ domExt M.a0 := ⟨hr.1, hmem.2.trans (h.domain.2.trans (by norm_num))⟩
  have hrR : r ∈ Icc T P.R_zero := ⟨hr.1, hmem.2.trans hR⟩
  have hz : rawDerivative C r (β r) (profileB P r) (middleSlope P r) = 0 := by
    rw [profileB_profile P hrR, middleSlope, ite_eq_left hrR.2,
      ← ProfileRoot.slope_eq_deriv P hrS]
    exact rawDerivative_beta P hrS
  have sub : Icc m r₁ ⊆ domExt M.a0 := Icc_subset_Icc hm.1 (h.domain.2.trans (by norm_num))
  have hb := (diffBeta P r hrS).hasDerivWithinAt.mono sub
  have hv := (clock_on_prefix P hs hc (h.free_subset_clock ⟨hr.1, hmem.2⟩)).2
  have he : EqOn X (fun t => t + sin (β t)) (Icc m r₁) :=
    fun t ht => congrArg (fun d => t + sin d) (ha ht)
  refine ⟨_, lt_trans (by norm_num) hv, ?_, ?_⟩
  · exact ((hasDerivAt_id' r).hasDerivWithinAt.add hb.sin).congr_of_mem he hmem
  · have hp := rawK_partial C (β r) (dProfileB P hr)
    have hu := uniqueDiffOn_Icc ((start_lt_root P).trans (root_bounds P).1) r hr
    rw [ha hmem, hp.derivWithin hu]
    exact (rawK_along ((dProfileB P hr).mono hj) hb hz).congr_of_mem
      (fun t ht => by rw [hk t (hj ht), ha ht]) hmem

theorem inward_partial (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks) (hv : T ≤ v)
    (r : ℝ) (hr : r ∈ Icc T F) :
    HasDerivWithinAt (D.k v) (derivWithin (rawK C (profileB P) (dₛ r)) (Icc T F) r)
      (D.X v) (X r) := by
  obtain ⟨m, hm, _, _, _, hl, hb, hu⟩ := h.angle_pieces hs hc hv
  have hf : r₁ ≤ F := by linarith only [h.domain.2, M.hr0_bounds.2, pi_gt_three]
  have hleft := hk.fixed_piece hx hr (Icc_subset_Icc le_rfl (hm.2.trans hf)) hl
  have hfree := hk.free_piece hx h hs hc hm hr hb
  have hright := hk.fixed_piece hx hr (Icc_subset_Icc h.domain.1 le_rfl) hu
  have hd := (hleft.union hfree).union hright
  rwa [← image_union, ← image_union, Icc_union_Icc_eq_Icc hm.1 hm.2,
    Icc_union_Icc_eq_Icc h.domain.1 hf, hx.image] at hd

theorem inward_slopes (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks) (hv : T ≤ v) :
    let k' := derivWithin (D.k v) (D.X v)
    (∀ z ∈ D.X v, HasDerivWithinAt (D.k v) (k' z) (D.X v) z) ∧
    ∀ t ∈ Icc T F, k' (X t) = -C * cos (t + dₛ t) +
      2 * sin (dₛ t) * derivWithin (profileB P) (Icc T F) t :=
  hx.inward_slopes ((start_lt_root P).trans (root_bounds P).1)
    (fun _ ht => (dProfileB P ht).differentiableWithinAt.hasDerivWithinAt)
    (hk.inward_partial hx h hs hc hv)

theorem exists_min (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks) (hv : T ≤ v)
    (φ u : ℝ) : ∃ t ∈ Icc T F, IsMinOn (D.W C φ u v) (D.X v) (X t) := by
  have ht := (start_lt_root P).trans (root_bounds P).1
  obtain ⟨z, hz, hm⟩ := hx.exists_min ht.le C φ u (hk.inward_slopes hx h hs hc hv).1
  rw [← hx.image] at hz
  obtain ⟨t, hj, rfl⟩ := hz
  exact ⟨t, hj, hm⟩

end FrozenPrice

end ProfileGrid

end

end DelaunayDirect.SignChanges
