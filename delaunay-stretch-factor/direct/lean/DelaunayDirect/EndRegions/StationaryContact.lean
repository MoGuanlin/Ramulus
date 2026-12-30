import DelaunayDirect.EndRegions.StationaryTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set Topology

variable {M : MatchingRootBounds} {c x s : ℝ} {U : ℝ → ℝ}

lemma commonProfile_eq (hc : c ∈ boxI) (hU : IsRegularODE M.a0 c (domExt M.a0) U) :
    EqOn U (M.V_fam c) (Icc (T M) (135 / 100)) := by
  have hV := M.hV_reg c hc
  have hl : 82 / 100 ≤ T M := by linarith [M.hr0_bounds]
  have hr : T M ≤ 135 / 100 := by linarith [M.hr0_bounds]
  let W := fun u => if u < T M then M.V_fam c u else U u
  have left (u : ℝ) (hu : u ≤ T M) : W u = M.V_fam c u := by
    rcases hu.eq_or_lt with rfl | h
    · exact (ite_eq_right (lt_irrefl _)).trans (hU.1.trans hV.1.symm)
    exact ite_eq_left h
  have right (u : ℝ) (hu : T M ≤ u) : W u = U u := ite_eq_right hu.not_gt
  have hW : IsRegularODE M.a0 c domR W := by
    refine ⟨(right _ le_rfl).trans hU.1, fun u hu => ?_⟩
    have ext (h : T M ≤ u) : u ∈ domExt M.a0 :=
      ⟨h, hu.2.trans (by norm_num : (135 : ℝ) / 100 ≤ 204 / 100)⟩
    have hL (h : u ≤ T M) :
        HasDerivWithinAt W (odeRHS c u (W u)) (Icc (82 / 100) (T M)) u := by
      rw [left u h]
      exact (hV.2 u hu).2.congr_mono (fun v hv => left v hv.2) (left u h)
        (Icc_subset_Icc le_rfl hr)
    have hR (h : T M ≤ u) :
        HasDerivWithinAt W (odeRHS c u (W u)) (Icc (T M) (135 / 100)) u := by
      rw [right u h]
      exact (hU.2 u (ext h)).2.congr_mono (fun v hv => right v hv.1) (right u h)
        (Icc_subset_Icc le_rfl (by norm_num))
    constructor
    · rcases le_total u (T M) with h | h
      · exact (hV.2 u hu).1.trans_eq (left u h).symm
      exact (hU.2 u (ext h)).1.trans_eq (right u h).symm
    rcases lt_trichotomy u (T M) with h | h | h
    · apply (hL h.le).mono_of_mem_nhdsWithin
      rw [mem_nhdsWithin_iff_eventually]
      filter_upwards [Iio_mem_nhds h] with v hv hv' using ⟨hv'.1, le_of_lt hv⟩
    · unfold domR
      rw [← Icc_union_Icc_eq_Icc hl hr]
      exact (hL h.le).union (hR h.ge)
    · apply (hR h.le).mono_of_mem_nhdsWithin
      rw [mem_nhdsWithin_iff_eventually]
      filter_upwards [Ioi_mem_nhds h] with v hv hv' using ⟨le_of_lt hv, hv'.2⟩
  intro u hu
  exact (right u hu.1).symm.trans (M.hV_unique c hc W hW u ⟨hl.trans hu.1, hu.2⟩)

private lemma sin_near_contact : |sin 0.712253 - 0.65354| < 0.000001 := by
  have h := abs_sin_sub_sum_range_le (r := 0.712253) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp h]

lemma contact_d₀_bounds (hs : |s - 0.71225316590| ≤ 1 / 10 ^ 6) :
    d₀ s ∈ Ioo 0.029354 0.029361 := by
  have ht : |s - 0.712253| < 0.0000012 := by
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp hs]
  have hsin := (abs_sin_sub_sin_le s 0.712253).trans_lt ht
  have hq : s - sin s ∈ Ioo 0.058709 0.058717 := by
    constructor <;> linarith [abs_le.mp hs, abs_lt.mp hsin, abs_lt.mp sin_near_contact]
  rw [d₀_eq]
  constructor
  · refine (e_of_add_sin _).ge.trans_lt (e_strictMono ?_)
    linarith [hq.1, sin_lt (by norm_num : (0 : ℝ) < 0.029354)]
  · refine (e_strictMono ?_).trans_eq (e_of_add_sin _)
    linarith [hq.2, sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.029361)]

lemma contact_coordinates (hx : |x - 1.28688870224| ≤ 1 / 10 ^ 6)
    (hs : |s - 0.71225316590| ≤ 1 / 10 ^ 6) :
    x ∈ Ioo (128688 / 10 ^ 5) (128690 / 10 ^ 5) ∧
    s ∈ Ioo (71224 / 10 ^ 5) (71227 / 10 ^ 5) ∧
    returnY x s ∈ Ioo (117180 / 10 ^ 5) (117182 / 10 ^ 5) := by
  have hd := contact_d₀_bounds hs
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · linarith [abs_le.mp hx]
  · linarith [abs_le.mp hx]
  · linarith [abs_le.mp hs]
  · linarith [abs_le.mp hs]
  unfold returnY returnWidth
  constructor <;> linarith [abs_le.mp hx, abs_le.mp hs, hd.1, hd.2, pi_gt_d6, pi_lt_d6]

def IsStripZero (a c x s : ℝ) (U : ℝ → ℝ) : Prop :=
  stripGap a c U x s = 0 ∧
  HasDerivAt (fun u => stripGap a c U u s) 0 x ∧
  HasDerivAt (stripGap a c U x) 0 s

lemma stripGap_isMatchTriple (hU : IsRegularODE M.a0 c (domExt M.a0) U)
    (hbox : (c, x, returnY x s) ∈ boxE) (hs : s ∈ Ioo 0 bCap)
    (hz : IsStripZero M.a0 c x s U) :
    IsMatchTriple M.a0 c x (returnY x s) (M.V_fam c) := by
  obtain ⟨hc, hx, hy⟩ := hbox
  have hV := M.hV_reg c hc
  have hdiff (u : ℝ) (hu : u ∈ Ioo (T M) (135 / 100)) :
      DifferentiableAt ℝ (M.V_fam c) u := by
    have hl : 82 / 100 < u := by linarith [hu.1, M.hr0_bounds]
    exact ((hV.2 u ⟨hl.le, hu.2.le⟩).2.hasDerivAt (Icc_mem_nhds hl hu.2)).differentiableAt
  have hx' : x ∈ Ioo (T M) (135 / 100) := by
    constructor <;> linarith [M.hr0_bounds, hx.1, hx.2]
  have hy' : returnY x s ∈ Ioo (T M) (135 / 100) := by
    constructor <;> linarith [M.hr0_bounds, hy.1, hy.2]
  exact ⟨⟨hc, hx, hy⟩, hV, stripGap_stationary_transfer (commonProfile_eq hc hU) hx' hs hy'
    (hdiff _ hx') (hdiff _ hy') hz.1 hz.2.1 hz.2.2⟩

theorem identify_contact (hc : c ∈ boxI) (hU : IsRegularODE M.a0 c (domExt M.a0) U)
    (hx : |x - 1.28688870224| ≤ 1 / 10 ^ 6) (hs : |s - 0.71225316590| ≤ 1 / 10 ^ 6)
    (hz : IsStripZero M.a0 c x s U) :
    c = M.C_circ ∧ x = M.x_star ∧ returnY x s = M.y_star ∧
    s = T_b (π - M.x_star - M.y_star) ∧ d₀ s = R_b (π - M.x_star - M.y_star) ∧
    s < T M ∧ C_lo15 < c ∧ c < C_hi15 := by
  obtain ⟨hx', hs', hy'⟩ := contact_coordinates hx hs
  have hT : s < T M := by linarith [hs'.2, M.hr0_bounds]
  have hcap : s ∈ Ioo 0 bCap := ⟨by linarith [hs'.1], hT.trans (T_bounds M).2⟩
  have hbox : (c, x, returnY x s) ∈ boxE :=
    ⟨hc, Ioo_subset_Icc_self hx', Ioo_subset_Icc_self hy'⟩
  have hm := stripGap_isMatchTriple hU hbox hcap hz
  obtain ⟨hC, hX, hY⟩ := M.hmatch_unique _ _ _ _ hm
  have hw : π - M.x_star - M.y_star = returnWidth s := by
    rw [← hX, ← hY, returnWidth_eq]
  rw [hw]
  exact ⟨hC, hX, hY, (T_b_returnWidth (Ioo_subset_Ioc_self hcap)).symm,
    (R_b_returnWidth (Ioo_subset_Ioc_self hcap)).symm, hT, M.hC_lo.trans_eq hC.symm,
    hC.trans_lt M.hC_hi⟩

end DelaunayDirect.EndRegions
