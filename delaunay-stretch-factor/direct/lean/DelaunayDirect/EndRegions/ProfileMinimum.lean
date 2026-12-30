import DelaunayDirect.EndRegions.ProfileObjective
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Filter Real Set Topology

variable {v a b p c r j : ℝ}

lemma profileH_tendsto_atTop_at_zero (a b : ℝ) (hv : 0 < v) :
    Tendsto (profileH v a b) (𝓝[>] 0) atTop := by
  have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have h := ((hi.add_atTop tendsto_inv_nhdsGT_zero).const_mul_atTop hv).atTop_div_const two_pos
  have hr : ContinuousAt (fun p : ℝ => -(p * (1 + a) / 2) + p ^ 2 * (b - p) / (1 - p ^ 2)) 0 := by
    fun_prop (disch := norm_num)
  unfold profileH
  simpa only [one_div, sub_eq_add_neg, add_assoc] using
    h.atTop_add (tendsto_nhdsWithin_of_tendsto_nhds hr.tendsto)

lemma profileH_tendsto_atTop_at_one (v a : ℝ) (hb : 1 < b) :
    Tendsto (profileH v a b) (𝓝[<] 1) atTop := by
  have hi : Tendsto (fun p : ℝ => p) (𝓝[<] 1) (𝓝 1) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hd : Tendsto (fun p : ℝ => 1 - p ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (hi.pow 2).const_sub 1
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with p hp
      exact profile_denom_pos hp
  have hn : Tendsto (fun p : ℝ => p ^ 2 * (b - p)) (𝓝[<] 1) (𝓝 (b - 1)) := by
    simpa using (hi.pow 2).mul (hi.const_sub b)
  have hr : ContinuousAt (fun p : ℝ => v * (p + 1 / p) / 2 - p * (1 + a) / 2) 1 := by
    fun_prop (disch := norm_num)
  have h := hn.pos_mul_atTop (sub_pos.mpr hb) hd.inv_tendsto_nhdsGT_zero
  unfold profileH
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    (tendsto_nhdsWithin_of_tendsto_nhds hr.tendsto).add_atTop h

theorem profileH_existsUnique_min (a : ℝ) (hv : 0 < v) (hb : 1 < b) :
    ∃! p, p ∈ Ioo (0 : ℝ) 1 ∧ IsMinOn (profileH v a b) (Ioo 0 1) p := by
  have hl : (0 : ℝ) < 1 / 2 := by norm_num
  have hu : (1 : ℝ) / 2 < 1 := by norm_num
  let m := profileH v a b (1 / 2)
  obtain ⟨l, hleft, h₀⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hl).mp
    (profileH_tendsto_atTop_at_zero a b hv (Ici_mem_atTop m))
  obtain ⟨u, hright, h₁⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hu).mp
    (profileH_tendsto_atTop_at_one v a hb (Ici_mem_atTop m))
  have hmid : (1 : ℝ) / 2 ∈ Icc l u := ⟨hleft.2, hright.1⟩
  have hs : Icc l u ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo hleft.1 hright.2
  obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, hmid⟩
    (fun _ hq => (profileH_hasDerivAt v a b (hs hq)).continuousAt.continuousWithinAt)
  have hm : IsMinOn (profileH v a b) (Ioo 0 1) p := by
    intro q hq
    have hpm : profileH v a b p ≤ m := hmin hmid
    rcases lt_or_ge q l with h | h
    · exact hpm.trans (h₀ ⟨hq.1, h⟩)
    rcases lt_or_ge u q with h' | h'
    · exact hpm.trans (h₁ ⟨h', hq.2⟩)
    exact hmin ⟨h, h'⟩
  exact ⟨p, ⟨hs hp, hm⟩, fun _ hq =>
    (profileH_strictConvexOn a hv hb).eq_of_isMinOn hq.2 hm hq.1 (hs hp)⟩

def profileP (v a b : ℝ) : ℝ :=
  Classical.epsilon fun p => p ∈ Ioo (0 : ℝ) 1 ∧ IsMinOn (profileH v a b) (Ioo 0 1) p

lemma profileP_spec (a : ℝ) (hv : 0 < v) (hb : 1 < b) :
    profileP v a b ∈ Ioo (0 : ℝ) 1 ∧ IsMinOn (profileH v a b) (Ioo 0 1) (profileP v a b) :=
  Classical.epsilon_spec (profileH_existsUnique_min a hv hb).exists

lemma profileP_stationary (a : ℝ) (hv : 0 < v) (hb : 1 < b) :
    profileHp v a b (profileP v a b) = 0 := by
  obtain ⟨hp, hm⟩ := profileP_spec a hv hb
  exact (hm.isLocalMin (isOpen_Ioo.mem_nhds hp)).hasDerivAt_eq_zero (profileH_hasDerivAt v a b hp)

theorem profileHp_eq_zero_iff (hv : 0 < v) (hb : 1 < b) (hp : p ∈ Ioo (0 : ℝ) 1) :
    profileHp v a b p = 0 ↔ p = profileP v a b := by
  rw [← profileP_stationary a hv hb]
  exact (profileHp_strictMonoOn a hv hb).injOn.eq_iff hp (profileP_spec a hv hb).1

lemma profileP_mem_Ioo_iff {l u : ℝ} (hv : 0 < v) (hb : 1 < b)
    (hl : l ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    profileP v a b ∈ Ioo l u ↔ profileHp v a b l < 0 ∧ 0 < profileHp v a b u := by
  have h := profileHp_strictMonoOn a hv hb
  have hp := (profileP_spec a hv hb).1
  simpa only [mem_Ioo, profileP_stationary a hv hb] using
    and_congr (h.lt_iff_lt hl hp).symm (h.lt_iff_lt hp hu).symm

theorem profileP_mem_newton {l u m : ℝ} (hv : 0 < v) (hb : 1 < b)
    (hs : Icc l u ⊆ Ioo (0 : ℝ) 1) (hp : profileP v a b ∈ Icc l u) (hm : m ∈ Icc l u) :
    profileP v a b ∈ Icc l u ∩ (fun q => m - profileHp v a b m / profileHpp v b q) '' Icc l u := by
  let p := profileP v a b
  let f := fun t : ℝ => p + t * (m - p)
  have hmem (t : ℝ) (ht : t ∈ Icc 0 1) : f t ∈ Icc l u :=
    (convex_Icc _ _).add_smul_sub_mem hp hm ht
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (profileHp v a b ∘ f) (profileHpp v b (f t) * (m - p)) t := by
    have df : HasDerivAt f (m - p) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (m - p)).const_add p
    exact (profileHp_hasDerivAt v a b (hs (hmem t ht))).comp t df
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (profileHp v a b ∘ f)
    (fun t => profileHpp v b (f t) * (m - p)) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hq := hmem t (Ioo_subset_Icc_self ht)
  have hpos := profileHpp_pos hv hb (hs hq)
  have hstep : profileHpp v b (f t) * (m - p) = profileHp v a b m := by
    simpa [f, p, profileP_stationary a hv hb] using he
  refine ⟨hp, f t, hq, ?_⟩
  change m - profileHp v a b m / profileHpp v b (f t) = p
  rw [← hstep, mul_div_cancel_left₀ _ hpos.ne', sub_sub_cancel]

lemma odeObj_isMinOn_iff (c r v : ℝ) (hj : j ∈ Ioo 0 P_pi2) :
    IsMinOn (odeObj c r v) (Ioo 0 P_pi2) j ↔
      IsMinOn (profileH v (c * cos r) (c * sin r)) (Ioo 0 1) (tan (j / 2)) := by
  rw [isMinOn_iff, isMinOn_iff, odeObj_eq_profileH c r v hj]
  constructor
  · intro h p hp
    obtain ⟨k, hk, rfl⟩ := tan_half_bijOn.surjOn hp
    rw [← odeObj_eq_profileH c r v hk]
    exact h k hk
  · intro h k hk
    rw [odeObj_eq_profileH c r v hk]
    exact h _ (tan_half_mem hk)

theorem odeObj_existsUnique_min (hv : 0 < v) (hb : 1 < c * sin r) :
    ∃! j, j ∈ Ioo 0 P_pi2 ∧ IsMinOn (odeObj c r v) (Ioo 0 P_pi2) j := by
  obtain ⟨p, ⟨hp, hm⟩, hu⟩ := profileH_existsUnique_min (c * cos r) hv hb
  obtain ⟨j, hj, rfl⟩ := tan_half_bijOn.surjOn hp
  refine ⟨j, ⟨hj, (odeObj_isMinOn_iff c r v hj).mpr hm⟩, ?_⟩
  rintro k ⟨hk, hmin⟩
  exact tan_half_bijOn.injOn hk hj (hu _ ⟨tan_half_mem hk, (odeObj_isMinOn_iff c r v hk).mp hmin⟩)

theorem odeRHS_eq_profileH (hv : 0 < v) (hb : 1 < c * sin r) :
    odeRHS c r v = profileH v (c * cos r) (c * sin r) (profileP v (c * cos r) (c * sin r)) := by
  obtain ⟨hp, hm⟩ := profileP_spec (c * cos r) hv hb
  obtain ⟨j, hj, he⟩ := tan_half_bijOn.surjOn hp
  apply IsLeast.csInf_eq
  refine ⟨⟨j, hj, ?_⟩, ?_⟩
  · rw [odeObj_eq_profileH c r v hj, ← he]
  rintro _ ⟨k, hk, rfl⟩
  rw [odeObj_eq_profileH c r v hk]
  exact hm (tan_half_mem hk)

end DelaunayDirect.EndRegions
