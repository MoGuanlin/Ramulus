import DelaunayDirect.WordTransfer.ReducedAndCap

namespace DelaunayDirect.WordTransfer

open DirectModel

variable {C : ℝ}

theorem enclosure_of_center_bound
    (hc : |C - 1593498601846181 / 10 ^ 15| < (1 / 10 ^ 12) / 8) :
    C_lo15 < C ∧ C < C_hi15 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hc
  unfold C_lo15 C_hi15
  constructor
  · linarith only [hl]
  · linarith only [hu]

theorem test_lower_lt_C_lo15 : 159 / 100 < C_lo15 := by
  norm_num [C_lo15]

theorem C_hi15_lt_U0_cap : C_hi15 < U0_cap := by
  norm_num [C_hi15, U0_cap]

theorem test_range_of_enclosure (hlo : C_lo15 < C) (hhi : C < C_hi15) :
    159 / 100 < C ∧ C < 8 / 5 :=
  ⟨test_lower_lt_C_lo15.trans hlo, hhi.trans (C_hi15_lt_U0_cap.trans U0_cap_lt_eight_fifths)⟩

theorem ratio_sets_bddAbove (upper : DelaunayUpperBound C) :
    BddAbove stretchRatios ∧ BddAbove stretchRatiosGP := by
  have hb : BddAbove stretchRatios := ⟨C, delaunayUpperBound_iff.mp upper⟩
  exact ⟨hb, hb.mono stretchRatiosGP_subset⟩

theorem exists_gp_ratio_gt (lower : DelaunayGPWitnesses C) {b : ℝ} (hb : b < C) :
    ∃ r ∈ stretchRatiosGP, b < r := by
  have hgap := sub_pos.mpr hb
  obtain ⟨S, D, u, v, hgp, hne, hr⟩ := lower ((C - b) / 2) (half_pos hgap)
  have hmid : b < C - (C - b) / 2 := lt_sub_comm.mp (half_lt_self hgap)
  exact ⟨_, ⟨S, D, u, v, hgp, hne, rfl⟩, hmid.trans hr⟩

theorem le_C_D_gp_of_witnesses (hb : BddAbove stretchRatiosGP)
    (lower : DelaunayGPWitnesses C) : C ≤ C_D_gp := by
  apply le_of_not_gt
  intro hgap
  obtain ⟨r, hr, hlt⟩ := exists_gp_ratio_gt lower hgap
  exact hlt.not_ge (le_csSup hb hr)

theorem C_D_le_of_upper_bound (upper : DelaunayUpperBound C) : C_D ≤ C :=
  csSup_le ⟨1, one_mem_stretchRatios⟩ fun _ hr => delaunayUpperBound_iff.mp upper hr

theorem stretch_comparisons (upper : DelaunayUpperBound C) (lower : DelaunayGPWitnesses C) :
    C ≤ C_D_gp ∧ C_D_gp ≤ C_D ∧ C_D ≤ C := by
  obtain ⟨hb, hgp⟩ := ratio_sets_bddAbove upper
  exact ⟨le_C_D_gp_of_witnesses hgp lower, C_D_gp_le_C_D hb, C_D_le_of_upper_bound upper⟩

theorem stretch_equalities (upper : DelaunayUpperBound C) (lower : DelaunayGPWitnesses C) :
    C_D = C ∧ C_D_gp = C := by
  obtain ⟨hl, hi, hu⟩ := stretch_comparisons upper lower
  exact ⟨le_antisymm hu (hl.trans hi), le_antisymm (hi.trans hu) hl⟩

theorem safe_rational_upper_bound (upper : DelaunayUpperBound C) (hhi : C < C_hi15) :
    C_D < C_hi15 ∧ C_hi15 < U0_cap :=
  ⟨(C_D_le_of_upper_bound upper).trans_lt hhi, C_hi15_lt_U0_cap⟩

theorem d_D_lt_rational_bound (upper : DelaunayUpperBound C) (hhi : C < C_hi15)
    {S : Finset Pt} (D : DelaunayTriangulation S) {u v : S} (hne : u ≠ v) :
    d_D D u v < C_hi15 * dist u v :=
  (upper S D u v).trans_lt (mul_lt_mul_of_pos_right hhi (dist_pos.mpr hne))

theorem rational_distance_bound (upper : DelaunayUpperBound C) (hhi : C < C_hi15) :
    DelaunayUpperBound C_hi15 := by
  intro S D u v
  rcases eq_or_ne u v with rfl | hne
  · simp
  · exact (d_D_lt_rational_bound upper hhi D hne).le

theorem exact_stretch_of_bounds (upper : DelaunayUpperBound C) (lower : DelaunayGPWitnesses C)
    (hlo : C_lo15 < C) (hhi : C < C_hi15) :
    C_D = C ∧ C_D_gp = C ∧ C_lo15 < C_D ∧ C_D < C_hi15 := by
  obtain ⟨hD, hgp⟩ := stretch_equalities upper lower
  exact ⟨hD, hgp, hlo.trans_eq hD.symm, hD.trans_lt hhi⟩

end DelaunayDirect.WordTransfer
