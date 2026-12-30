module

public import DelaunayDirect.NumericInterface.UpperSectorCurvature
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData) {L : ℝ}

def sectorSlopeRatio (L z : ℝ) : ℝ := -R.combinedJSlope z / R.combinedGSlope (-z - L)

def sectorGap (L w z : ℝ) : ℝ := R.combinedJ z - w * R.combinedG (-z - L)

theorem mapsTo_neg_sub_span (L : ℝ) :
    MapsTo (fun z => -z - L) (Icc (-R.D) (R.D - L)) (Icc (-R.D) (R.D - L)) := by
  intro z hz
  constructor <;> linarith only [hz.1, hz.2]

theorem span_subset_Ico (hL : 0 < L) : Icc (-R.D) (R.D - L) ⊆ Ico (-R.D) R.D :=
  Icc_subset_Ico_right (sub_lt_self _ hL)

theorem span_subset_combined (hL : 0 < L) : Icc (-R.D) (R.D - L) ⊆ Icc (-R.D) R.D :=
  (R.span_subset_Ico hL).trans Ico_subset_Icc_self

theorem neg_P_sub (L : ℝ) : -R.P L - L = R.Q L := by rw [P]; ring

theorem sectorSlopeRatio_mul_exp (L z : ℝ) :
    R.sectorSlopeRatio L z * exp (-2 * L) =
      (-R.combinedJSlope z * exp (2 * z)) /
        (R.combinedGSlope (-z - L) * exp (-2 * (-z - L))) := by
  rw [mul_div_mul_comm, ← exp_sub, show 2 * z - -2 * (-z - L) = -2 * L by ring, sectorSlopeRatio]

end ODERootData

private theorem strictAntiOn_mul_exp {a b k : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ z ∈ Icc a b, HasDerivWithinAt f (f' z) (Icc a b) z)
    (hn : ∀ z ∈ Ioo a b, f' z + k * f z < 0) :
    StrictAntiOn (fun z => f z * exp (k * z)) (Icc a b) := by
  have hw (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivWithinAt (fun x => f x * exp (k * x)) ((f' z + k * f z) * exp (k * z))
        (Icc a b) z := by
    refine ((hd z hz).fun_mul ((hasDerivWithinAt_id z (Icc a b)).const_mul k).exp).congr_deriv ?_
    simp only [id_eq]
    ring
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun z => (f' z + k * f z) * exp (k * z))
    (convex_Icc _ _) (fun z hz => (hw z hz).continuousWithinAt)
    (fun z hz => (hw z (interior_subset hz)).mono interior_subset) ?_
  rw [interior_Icc]
  exact fun z hz => mul_neg_of_neg_of_pos (hn z hz) (exp_pos _)

namespace UpperSectorCurvatureCert

variable {R : ODERootData} (C : UpperSectorCurvatureCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {L z : ℝ}
include C S H T

theorem strictAntiOn_neg_combinedJSlope_mul_exp :
    StrictAntiOn (fun z => -R.combinedJSlope z * exp (2 * z)) (Icc (-R.D) R.D) := by
  rw [← Icc_union_Icc_eq_Icc R.p_mem.1 R.p_lt_D.le]
  refine StrictAntiOn.union ?_ ?_ (isGreatest_Icc R.p_mem.1) (isLeast_Icc R.p_lt_D.le)
  · refine strictAntiOn_mul_exp (f' := fun z => -R.jSecond z)
      (fun _ hz => (R.hasDerivWithinAt_combinedJSlope_trace hz).fun_neg) ?_
    intro z hz
    rw [R.combinedJSlope_eq_jSlope (Ioo_subset_Icc_self hz)]
    linarith only [H.jSecond_gt z (Ioo_subset_Icc_self hz)]
  · refine strictAntiOn_mul_exp (f' := fun z => -R.addedJSecond z)
      (fun _ hz => (S.hasDerivWithinAt_combinedJSlope_added H T hz).fun_neg) ?_
    intro z hz
    rw [S.combinedJSlope_eq_addedJSlope H T (Ioo_subset_Icc_self hz)]
    linarith only [C.addedJSecond_gt S H T ⟨hz.1.le, hz.2⟩]

theorem strictAntiOn_combinedGSlope_mul_exp :
    StrictAntiOn (fun z => R.combinedGSlope z * exp (-2 * z)) (Icc (-R.D) R.D) := by
  rw [← Icc_union_Icc_eq_Icc R.p_mem.1 R.p_lt_D.le]
  refine StrictAntiOn.union ?_ ?_ (isGreatest_Icc R.p_mem.1) (isLeast_Icc R.p_lt_D.le)
  · refine strictAntiOn_mul_exp (f' := R.gSecond)
      (fun _ hz => R.hasDerivWithinAt_combinedGSlope_trace hz) ?_
    intro z hz
    rw [R.combinedGSlope_eq_gSlope (Ioo_subset_Icc_self hz)]
    linarith only [H.gSecond_lt z (Ioo_subset_Icc_self hz)]
  · refine strictAntiOn_mul_exp (f' := fun z => R.addedJSecond z - 2 * R.U_star * sin z)
      (fun _ hz => S.hasDerivWithinAt_combinedGSlope_added H T hz) ?_
    intro z hz
    linarith only [(C.combinedG_added_bounds S H T (Ioo_subset_Icc_self hz)).2]

theorem combinedGSlope_neg_sub_pos (hL : 0 < L) (hz : z ∈ Icc (-R.D) (R.D - L)) :
    0 < R.combinedGSlope (-z - L) :=
  C.combinedGSlope_pos S H T (R.span_subset_combined hL (R.mapsTo_neg_sub_span L hz))

theorem strictAntiOn_sectorSlopeRatio (hL : 0 < L) :
    StrictAntiOn (R.sectorSlopeRatio L) (Icc (-R.D) (R.D - L)) := by
  intro x hx y hy hxy
  have hs := R.span_subset_combined hL
  have hm := (R.mapsTo_neg_sub_span L).mono_right hs
  rw [← mul_lt_mul_iff_left₀ (exp_pos (-2 * L)), R.sectorSlopeRatio_mul_exp,
    R.sectorSlopeRatio_mul_exp]
  exact div_lt_div₀ (C.strictAntiOn_neg_combinedJSlope_mul_exp S H T (hs hx) (hs hy) hxy)
    (C.strictAntiOn_combinedGSlope_mul_exp S H T (hm hy) (hm hx)
      (sub_lt_sub_right (neg_lt_neg hxy) L)).le
    (mul_pos (neg_pos.mpr (S.combinedJSlope_neg H T (R.span_subset_Ico hL hx))) (exp_pos _)).le
    (mul_pos (C.combinedGSlope_pos S H T (hm hx)) (exp_pos _))

end UpperSectorCurvatureCert

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {L z : ℝ}
include S H T

theorem hasDerivWithinAt_sectorGap (hL : 0 < L) (hz : z ∈ Icc (-R.D) (R.D - L)) (w : ℝ) :
    HasDerivWithinAt (R.sectorGap L w) (R.combinedJSlope z + w * R.combinedGSlope (-z - L))
      (Icc (-R.D) (R.D - L)) z := by
  have hs := R.span_subset_combined hL
  have hm := (R.mapsTo_neg_sub_span L).mono_right hs
  have hj := (S.hasDerivWithinAt_combinedJ H T (hs hz)).mono hs
  have hg := (S.hasDerivWithinAt_combinedG H T (hm hz)).comp z
    ((hasDerivWithinAt_id z _).fun_neg.sub_const L) hm
  refine (hj.fun_sub (hg.const_mul w)).congr_deriv ?_
  ring

theorem P_mem_span (hL : L ∈ Ioc 0 R.L_star) : R.P L ∈ Ioo (-R.D) (R.D - L) := by
  refine ⟨(R.phase_order.1.trans R.phase_order.2.1).trans_le
    (S.P_mem H T (mem_Icc_of_Ioc hL)).1, ?_⟩
  unfold ODERootData.P
  linarith only [(S.Q_mem_Ioc H T hL).1]

theorem sectorGap_P (hL : L ∈ Icc 0 R.L_star) : R.sectorGap L (SectorSpan.R L) (R.P L) = 0 := by
  rw [ODERootData.sectorGap, R.neg_P_sub, S.combinedJ_P H T hL, sub_self]

theorem sectorSlopeRatio_P (hL : L ∈ Icc 0 R.L_star) :
    R.sectorSlopeRatio L (R.P L) = SectorSpan.R L := by
  rw [ODERootData.sectorSlopeRatio, R.neg_P_sub, S.combinedJSlope_P H T hL, neg_mul, neg_neg,
    R.combinedGSlope_eq_gSlope (S.Q_mem_trace H T hL),
    mul_div_cancel_right₀ _ (T.gSlope_pos (S.Q_mem_trace H T hL)).ne']

end UpperSectorSpanCert

namespace UpperSectorCurvatureCert

variable {R : ODERootData} (C : UpperSectorCurvatureCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {L z a w : ℝ}
include C S H T

theorem strictAntiOn_sectorGap (hL : 0 < L) (ha : a ∈ Icc (-R.D) (R.D - L))
    (hw : w ≤ R.sectorSlopeRatio L a) :
    StrictAntiOn (R.sectorGap L w) (Icc (-R.D) a) := by
  have hs := Icc_subset_Icc (le_refl (-R.D)) ha.2
  have hd (z : ℝ) (hz : z ∈ Icc (-R.D) a) :=
    (S.hasDerivWithinAt_sectorGap H T hL (hs hz) w).mono hs
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := fun z => R.combinedJSlope z + w * R.combinedGSlope (-z - L))
    (fun z hz => (hd z hz).continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).mono interior_subset) ?_
  rw [interior_Icc]
  intro z hz
  have hm := hs (Ioo_subset_Icc_self hz)
  have hg := C.combinedGSlope_neg_sub_pos S H T hL hm
  have h := hw.trans_lt (C.strictAntiOn_sectorSlopeRatio S H T hL hm ha hz.2)
  linarith only [(lt_div_iff₀ hg).mp h]

theorem strictMonoOn_sectorGap (hL : 0 < L) (ha : a ∈ Icc (-R.D) (R.D - L))
    (hw : R.sectorSlopeRatio L a ≤ w) :
    StrictMonoOn (R.sectorGap L w) (Icc a (R.D - L)) := by
  have hs := Icc_subset_Icc ha.1 (le_refl (R.D - L))
  have hd (z : ℝ) (hz : z ∈ Icc a (R.D - L)) :=
    (S.hasDerivWithinAt_sectorGap H T hL (hs hz) w).mono hs
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := fun z => R.combinedJSlope z + w * R.combinedGSlope (-z - L))
    (fun z hz => (hd z hz).continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).mono interior_subset) ?_
  rw [interior_Icc]
  intro z hz
  have hm := hs (Ioo_subset_Icc_self hz)
  have hg := C.combinedGSlope_neg_sub_pos S H T hL hm
  have h := (C.strictAntiOn_sectorSlopeRatio S H T hL ha hm hz.1).trans_le hw
  linarith only [(div_lt_iff₀ hg).mp h]

theorem sector_comparison_lt (hL : L ∈ Ioc 0 R.L_star) (hz : z ∈ Icc (-R.D) (R.D - L))
    (hne : z ≠ R.P L) : SectorSpan.R L * R.combinedG (-z - L) < R.combinedJ z := by
  have hc := mem_Icc_of_Ioc hL
  have hp := Ioo_subset_Icc_self (S.P_mem_span H T hL)
  have hr := S.sectorSlopeRatio_P H T hc
  rw [← sub_pos, ← ODERootData.sectorGap, ← S.sectorGap_P H T hc]
  rcases lt_or_gt_of_ne hne with h | h
  · exact C.strictAntiOn_sectorGap S H T hL.1 hp hr.ge ⟨hz.1, h.le⟩ ⟨hp.1, le_rfl⟩ h
  · exact C.strictMonoOn_sectorGap S H T hL.1 hp hr.le ⟨le_rfl, hp.2⟩ ⟨h.le, hz.2⟩ h

theorem sector_comparison_eq_iff (hL : L ∈ Ioc 0 R.L_star) (hz : z ∈ Icc (-R.D) (R.D - L)) :
    R.combinedJ z = SectorSpan.R L * R.combinedG (-z - L) ↔ z = R.P L := by
  constructor
  · exact fun he => by_contra fun hne => (C.sector_comparison_lt S H T hL hz hne).ne' he
  · rintro rfl
    rw [R.neg_P_sub, S.combinedJ_P H T (mem_Icc_of_Ioc hL)]

theorem sector_comparison (hL : L ∈ Ioc 0 R.L_star) (hz : z ∈ Icc (-R.D) (R.D - L)) :
    SectorSpan.R L * R.combinedG (-z - L) ≤ R.combinedJ z := by
  rcases eq_or_ne z (R.P L) with h | h
  · exact ((C.sector_comparison_eq_iff S H T hL hz).mpr h).ge
  · exact (C.sector_comparison_lt S H T hL hz h).le

end UpperSectorCurvatureCert

end DelaunayDirect
