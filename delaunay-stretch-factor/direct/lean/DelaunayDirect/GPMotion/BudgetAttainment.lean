module

public import DelaunayDirect.GPMotion.ClusterSegment
public import DelaunayDirect.GPMotion.CollinearPath

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

theorem three_le_card_of_not_collinear {S : Finset Pt} (hnc : ¬Collinear ℝ (S : Set Pt)) :
    3 ≤ S.card := by
  have : Nonempty S := by
    apply Finset.nonempty_coe_sort.mpr
    apply Finset.ne_empty_iff_nonempty.mp
    rintro rfl
    rw [Finset.coe_empty] at hnc
    exact hnc (collinear_empty ℝ Pt)
  have hr : ¬Collinear ℝ (Set.range (Subtype.val : S → Pt)) := by rwa [Subtype.range_val]
  rw [collinear_iff_finrank_le_one, not_le] at hr
  have h := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : S → Pt)
  rw [Fintype.card_coe] at h
  exact (Nat.succ_le_succ hr).trans h

variable {N : ℕ}

namespace SiteLimits

variable {ι : Type*} [Finite ι] {p : ℕ → ι → Pt} {s : ι}

theorem label_sub_le_forcedDist (h : SiteLimits p s) (a b : limitSites p) :
    h.label b - h.label a ≤ forcedDist Subtype.val a b :=
  label_le_forcedDist Subtype.val_injective a b h.label fun i j hij =>
    (abs_sub_le_iff.mp (h.forcedFeasible_label i j hij)).2

theorem attains_C_N (h : SiteLimits p s) (hN : 4 ≤ N) (hcard : (limitSites p).card ≤ N)
    {a b : limitSites p} (hd : dist a b = 1) (ha : h.label a = 0) (hb : h.label b = C_N N) :
    ¬Collinear ℝ (limitSites p : Set Pt) ∧ 3 ≤ (limitSites p).card ∧
      forcedDist Subtype.val a b = C_N N := by
  have lower := h.label_sub_le_forcedDist a b
  rw [ha, hb, sub_zero] at lower
  have hnc : ¬Collinear ℝ (limitSites p : Set Pt) := by
    intro hc
    have he : forcedDist Subtype.val a b = dist a b :=
      forcedDist_eq_dist_of_collinear Subtype.val_injective (by rwa [Subtype.range_val]) a b
    exact (one_lt_C_N hN).not_ge (lower.trans_eq (he.trans hd))
  have h3 := three_le_card_of_not_collinear hnc
  have hne : a ≠ b := dist_pos.mp (hd.symm ▸ zero_lt_one)
  let q : ForcedQuery N := ⟨limitSites p, a, b, hnc, h3, hcard, hne⟩
  refine ⟨hnc, h3, le_antisymm ?_ lower⟩
  have upper : forcedDist Subtype.val a b / dist a b ≤ C_N N := q.ratio_le_C_N
  rwa [hd, div_one] at upper

end SiteLimits

theorem exists_normalized_forced_maximizer (hN : 4 ≤ N) :
    ∃ q : ForcedQuery N, NormalizedSites q.s q.t Subtype.val ∧ dist q.s q.t = 1 ∧
      forcedDist Subtype.val q.s q.t = C_N N := by
  obtain ⟨_, _, _, p, h, _, _, _, _, _, hcard, a, b, ha, hb, hd, hfa, hfb⟩ :=
    exists_normalized_siteLimits hN
  obtain ⟨hnc, h3, he⟩ := h.attains_C_N hN hcard hd hfa hfb
  have hne : a ≠ b := dist_pos.mp (hd.symm ▸ zero_lt_one)
  refine ⟨⟨limitSites p, a, b, hnc, h3, hcard, hne⟩,
    ⟨Subtype.val_injective, ?_, ha, hb⟩, hd, he⟩
  rwa [Subtype.range_val]

theorem exists_normalized_maximizer (hN : 4 ≤ N) :
    ∃ (q : ForcedQuery N) (D : DelaunayTriangulation q.sites),
      NormalizedSites q.s q.t Subtype.val ∧ dist q.s q.t = 1 ∧
      StrictOptional D (forcedDist Subtype.val q.s) ∧
      (∀ i, d_D D q.s i = forcedDist Subtype.val q.s i) ∧
      forcedDist Subtype.val q.s q.t = C_N N ∧ d_D D q.s q.t = C_N N := by
  obtain ⟨q, hn, hd, he⟩ := exists_normalized_forced_maximizer hN
  obtain ⟨D, hs, hD⟩ := exists_source_refinement q.noncollinear q.s
  exact ⟨q, D, hn, hd, hs, hD, he, (hD q.t).trans he⟩

theorem isGreatest_forcedBudgetRatios (hN : 4 ≤ N) :
    IsGreatest (forcedBudgetRatios N) (C_N N) := by
  obtain ⟨q, _, hd, he⟩ := exists_normalized_forced_maximizer hN
  have hr := q.ratio_mem
  rw [ForcedQuery.ratio, hd, div_one, he] at hr
  exact ⟨hr, (isLUB_forcedBudgetRatios hN).1⟩

theorem isGreatest_budgetRatios (hN : 4 ≤ N) : IsGreatest (budgetRatios N) (C_N N) := by
  obtain ⟨q, D, _, hd, _, _, _, he⟩ := exists_normalized_maximizer hN
  exact ⟨⟨q.sites, D, q.s, q.t, q.card_ge, q.card_le, q.ne, by rw [hd, div_one, he]⟩,
    fun _ hr => le_csSup (budgetRatios_bddAbove N) hr⟩

end DelaunayDirect.GPMotion
