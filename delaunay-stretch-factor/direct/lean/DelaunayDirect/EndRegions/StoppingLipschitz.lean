import DelaunayDirect.EndRegions.TrialLipschitz

noncomputable section
namespace DelaunayDirect.EndRegions

open Filter Real Set Topology
open scoped NNReal

variable {x : ℝ × ℝ × ℝ} {δ q σ : ℝ}

def trialAt (q : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, x.2.1, x.2.2 + q * (bCap - x.2.2))

lemma trialAt_mem (hq : q ∈ Icc 0 1) (ht : x.2.2 ≤ bCap) :
    (trialAt q x).2.2 ∈ Icc x.2.2 bCap := by
  have hd := sub_nonneg.mpr ht
  exact ⟨le_add_of_nonneg_right (mul_nonneg hq.1 hd),
    (add_le_add_right (mul_le_of_le_one_left hd hq.2) x.2.2).trans_eq (add_sub_cancel _ _)⟩

lemma trialAt_mem_box (hq : q ∈ Icc 0 1) (hx : x ∈ stoppingBox δ) :
    trialAt q x ∈ stoppingBox δ := by
  have hs := trialAt_mem (x := x) hq hx.2.2.2
  exact ⟨hx.1, hx.2.1, hx.2.2.1.trans hs.1, hs.2⟩

lemma exists_trialAt (hσ : σ ∈ Icc x.2.2 bCap) :
    ∃ q ∈ Icc (0 : ℝ) 1, (trialAt q x).2.2 = σ := by
  have hc : Continuous (fun q => (trialAt q x).2.2) := by unfold trialAt; fun_prop
  apply intermediate_value_Icc zero_le_one hc.continuousOn
  simpa [trialAt] using hσ

lemma trialAt_dist_le (hq : q ∈ Icc 0 1) (x y : ℝ × ℝ × ℝ) :
    dist (trialAt q x) (trialAt q y) ≤ dist x y := by
  simp only [trialAt, Prod.dist_eq]
  refine max_le_max le_rfl (max_le_max le_rfl ?_)
  rw [Real.dist_eq, Real.dist_eq, show x.2.2 + q * (bCap - x.2.2) -
    (y.2.2 + q * (bCap - y.2.2)) = (1 - q) * (x.2.2 - y.2.2) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hq.2)]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hq.1)

variable {M : MatchingRootBounds} (P : ProfileBounds M)

theorem W_lipschitz_of_trialReward (hδ : 0 < δ) {L : ℝ≥0}
    (hL : LipschitzOnWith L (fun x : ℝ × ℝ × ℝ => trialReward P x.1 x.2.1 x.2.2)
      (stoppingBox δ)) :
    LipschitzOnWith L (fun x : ℝ × ℝ × ℝ => W P x.1 x.2.1 x.2.2) (stoppingBox δ) := by
  apply LipschitzOnWith.of_le_add_mul
  intro x hx y hy
  have ht := (stoppingBox_subset hδ hx).2.2
  have ht' := (stoppingBox_subset hδ hy).2.2
  obtain ⟨σ, hσ, he⟩ := (W_isGreatest P hx.1 hx.2.1 ht).1
  obtain ⟨q, hq, rfl⟩ := exists_trialAt (x := x) hσ
  rw [← he]
  refine (hL.le_add_mul (trialAt_mem_box hq hx) (trialAt_mem_box hq hy)).trans ?_
  exact add_le_add (trialReward_le_W P hy.1 hy.2.1 ht' (trialAt_mem (x := y) hq ht'.2))
    (mul_le_mul_of_nonneg_left (trialAt_dist_le hq x y) L.coe_nonneg)

theorem W_lipschitz (hδ : 0 < δ) :
    ∃ L, LipschitzOnWith L (fun x : ℝ × ℝ × ℝ => W P x.1 x.2.1 x.2.2) (stoppingBox δ) := by
  obtain ⟨L, hL⟩ := trialReward_lipschitz P hδ
  exact ⟨L, W_lipschitz_of_trialReward P hδ hL⟩

theorem K₀_lipschitz (hδ : 0 < δ) :
    ∃ L, LipschitzOnWith L (fun x : ℝ × ℝ × ℝ => K₀ P x.1 x.2.1 x.2.2) (stoppingBox δ) := by
  obtain ⟨_, hw⟩ := W_lipschitz P hδ
  refine stoppingBox_smooth_comp (LipschitzWith.id.lipschitzOnWith.prodMk hw)
    (fun y => convertReward M y.1.1 y.1.2.1 y.1.2.2 y.2) ?_
  intro x hx
  unfold convertReward
  fun_prop

lemma stoppingBox_mem_nhdsWithin (hx : x ∈ stoppingDomain) :
    stoppingBox (x.2.2 / 2) ∈ 𝓝[stoppingDomain] x := by
  have ht : ContinuousWithinAt (fun y : ℝ × ℝ × ℝ => y.2.2) stoppingDomain x :=
    continuous_snd.snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, ht (lt_mem_nhds (half_lt_self hx.2.2.1))] with y hy ht'
  exact ⟨hy.1, hy.2.1, ht'.le, hy.2.2.2⟩

theorem W_locallyLipschitzOn :
    LocallyLipschitzOn stoppingDomain (fun x => W P x.1 x.2.1 x.2.2) := by
  intro x hx
  obtain ⟨L, hL⟩ := W_lipschitz P (half_pos hx.2.2.1)
  exact ⟨L, _, stoppingBox_mem_nhdsWithin hx, hL⟩

theorem K₀_locallyLipschitzOn :
    LocallyLipschitzOn stoppingDomain (fun x => K₀ P x.1 x.2.1 x.2.2) := by
  intro x hx
  obtain ⟨L, hL⟩ := K₀_lipschitz P (half_pos hx.2.2.1)
  exact ⟨L, _, stoppingBox_mem_nhdsWithin hx, hL⟩

end DelaunayDirect.EndRegions
