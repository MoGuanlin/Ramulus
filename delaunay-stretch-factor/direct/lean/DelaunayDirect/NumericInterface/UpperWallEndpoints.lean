module

public import DelaunayDirect.NumericInterface.UpperSectorComparison
public import DelaunayDirect.NumericInterface.UpperWallSpan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set WallSpan

structure UpperWallEndpointCert (R : ODERootData) : Prop where
  left_phase_neg : ∀ z ∈ Icc (-R.D) R.q, R.jSlope z + 2 * R.U_star * ratio (-R.p - z) < 0

namespace ODERootData

variable (R : ODERootData) {L z : ℝ}

def wallGap (L : ℝ) : ℝ → ℝ := R.sectorGap L (ratio L)

theorem L_star_mem_wallSpan : R.L_star ∈ Icc R.L_star (R.D - R.p) :=
  left_mem_Icc.mpr R.wallSpan_bounds.2.1.le

theorem p_mem_wallSpan (hL : L ∈ Icc R.L_star (R.D - R.p)) :
    R.p ∈ Icc (-R.D) (R.D - L) :=
  ⟨R.p_mem.1, by linarith only [hL.2]⟩

theorem neg_p_sub_mem_wallTrace (hL : L ∈ Icc R.L_star (R.D - R.p)) :
    -R.p - L ∈ Icc (-R.D) R.q := by
  refine ⟨(R.mapsTo_neg_sub_span L (R.p_mem_wallSpan hL)).1, ?_⟩
  rw [← R.neg_p_sub_L_star]
  exact sub_le_sub_left hL.1 _

theorem trace_pair_iff (hL : L ∈ Icc R.L_star (R.D - R.p)) :
    z ∈ Icc (-R.D) R.p ∧ -z - L ∈ Icc (-R.D) R.p ↔ z ∈ Icc (-R.p - L) R.p := by
  constructor
  · rintro ⟨hz, hξ⟩
    exact ⟨by linarith only [hξ.2], hz.2⟩
  · intro hz
    have hl := (R.neg_p_sub_mem_wallTrace hL).1
    exact ⟨⟨hl.trans hz.1, hz.2⟩, ⟨hl.trans (sub_le_sub_right (neg_le_neg hz.2) _),
      by linarith only [hz.1]⟩⟩

theorem trace_pair_of_long_span (hL : R.D - R.p ≤ L) (hz : z ∈ Icc (-R.D) (R.D - L)) :
    z ∈ Icc (-R.D) R.p ∧ -z - L ∈ Icc (-R.D) R.p := by
  have hs : Icc (-R.D) (R.D - L) ⊆ Icc (-R.D) R.p :=
    Icc_subset_Icc le_rfl (by linarith only [hL])
  exact ⟨hs hz, hs (R.mapsTo_neg_sub_span L hz)⟩

theorem wallGap_eq_trace (hz : z ∈ Icc (-R.D) R.p) (hξ : -z - L ∈ Icc (-R.D) R.p) :
    R.wallGap L z = R.j z - ratio L * R.g (-z - L) := by
  rw [wallGap, sectorGap, R.combinedJ_eq_j hz, R.combinedG_eq_g hξ]

end ODERootData

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {L z : ℝ}
include S H T

theorem derivWithin_wallGap (hL : L ∈ Icc R.L_star (R.D - R.p))
    (hz : z ∈ Icc (-R.D) (R.D - L)) :
    derivWithin (R.wallGap L) (Icc (-R.D) (R.D - L)) z =
      R.combinedJSlope z + ratio L * R.combinedGSlope (-z - L) := by
  have h := (R.phase_order.1.trans R.phase_order.2.1).trans_le (R.p_mem_wallSpan hL).2
  exact (S.hasDerivWithinAt_sectorGap H T (R.L_star_mem.1.trans_le hL.1) hz
    (ratio L)).derivWithin (uniqueDiffOn_Icc h z hz)

theorem derivWithin_wallGap_p_star :
    derivWithin (R.wallGap R.L_star) (Icc (-R.D) (R.D - R.L_star)) R.p = 0 := by
  rw [S.derivWithin_wallGap H T R.L_star_mem_wallSpan (R.p_mem_wallSpan R.L_star_mem_wallSpan),
    R.neg_p_sub_L_star, R.combinedJSlope_eq_jSlope R.p_mem, R.combinedGSlope_eq_gSlope R.q_mem,
    ratio_eq_sector R.L_star_mem, R.jSlope_p_eq_span, neg_mul, neg_add_cancel]

end UpperSectorSpanCert

namespace UpperWallSpanCert

variable (W : UpperWallSpanCert) {R : ODERootData} (C : UpperSectorCurvatureCert R)
  (S : UpperSectorSpanCert) (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {L : ℝ}
include W C S H T

theorem strictMonoOn_ratio_mul_combinedGSlope :
    StrictMonoOn (fun L => ratio L * R.combinedGSlope (-R.p - L))
      (Icc R.L_star (R.D - R.p)) := by
  have hm {x : ℝ} (hx : x ∈ Icc R.L_star (R.D - R.p)) : -R.p - x ∈ Icc (-R.D) R.D :=
    R.span_subset_combined (R.L_star_mem.1.trans_le hx.1)
      (R.mapsTo_neg_sub_span x (R.p_mem_wallSpan hx))
  have hw (x : ℝ) : ratio x * R.combinedGSlope (-R.p - x) * exp (2 * R.p) =
      ratio x * exp (-2 * x) * (R.combinedGSlope (-R.p - x) * exp (-2 * (-R.p - x))) := by
    rw [mul_mul_mul_comm (ratio x) (exp _), ← exp_add,
      show -2 * x + -2 * (-R.p - x) = 2 * R.p by ring]
  intro x hx y hy hxy
  rw [← mul_lt_mul_iff_left₀ (exp_pos (2 * R.p)), hw, hw]
  exact mul_lt_mul_of_pos
    (W.strictMonoOn_ratio_mul_exp (R.wallSpan_subset hx) (R.wallSpan_subset hy) hxy)
    (C.strictAntiOn_combinedGSlope_mul_exp S H T (hm hy) (hm hx) (sub_lt_sub_left hxy _))
    (mul_pos (ratio_pos (grid_subset (R.wallSpan_subset hx))) (exp_pos _))
    (mul_pos (C.combinedGSlope_pos S H T (hm hy)) (exp_pos _))

theorem strictMonoOn_derivWithin_wallGap_p :
    StrictMonoOn (fun L => derivWithin (R.wallGap L) (Icc (-R.D) (R.D - L)) R.p)
      (Icc R.L_star (R.D - R.p)) := by
  intro x hx y hy hxy
  dsimp only
  rw [S.derivWithin_wallGap H T hx (R.p_mem_wallSpan hx),
    S.derivWithin_wallGap H T hy (R.p_mem_wallSpan hy)]
  exact add_lt_add_right (W.strictMonoOn_ratio_mul_combinedGSlope C S H T hx hy hxy) _

theorem derivWithin_wallGap_p_nonneg (hL : L ∈ Icc R.L_star (R.D - R.p)) :
    0 ≤ derivWithin (R.wallGap L) (Icc (-R.D) (R.D - L)) R.p := by
  rw [← S.derivWithin_wallGap_p_star H T]
  exact (W.strictMonoOn_derivWithin_wallGap_p C S H T).monotoneOn R.L_star_mem_wallSpan hL hL.1

theorem strictMonoOn_wallGap_right (hL : L ∈ Icc R.L_star (R.D - R.p)) :
    StrictMonoOn (R.wallGap L) (Icc R.p (R.D - L)) := by
  have hp := R.p_mem_wallSpan hL
  have hpos := R.L_star_mem.1.trans_le hL.1
  have hd := W.derivWithin_wallGap_p_nonneg C S H T hL
  rw [S.derivWithin_wallGap H T hL hp] at hd
  refine C.strictMonoOn_sectorGap S H T hpos hp ?_
  rw [ODERootData.sectorSlopeRatio, div_le_iff₀ (C.combinedGSlope_neg_sub_pos S H T hpos hp)]
  linarith only [hd]

end UpperWallSpanCert

theorem UpperTraceCert.gSlope_lt_two_price {R : ODERootData} (T : UpperTraceCert R)
    {z : ℝ} (hz : z ∈ Icc (-R.D) R.p) : R.gSlope z < 2 * R.U_star := by
  rw [ODERootData.gSlope]
  linarith only [(T.slope_bounds hz).2, mul_le_of_le_one_right R.price_pos.le (cos_le_one z)]

namespace UpperWallEndpointCert

variable {R : ODERootData} (E : UpperWallEndpointCert R) (W : UpperWallSpanCert)
  (C : UpperSectorCurvatureCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {L z : ℝ}
include E S H T

theorem derivWithin_wallGap_left_neg (hL : L ∈ Icc R.L_star (R.D - R.p)) :
    derivWithin (R.wallGap L) (Icc (-R.D) (R.D - L)) (-R.p - L) < 0 := by
  have hz := R.neg_p_sub_mem_wallTrace hL
  have ht := E.left_phase_neg _ hz
  rw [show -R.p - (-R.p - L) = L by ring] at ht
  rw [S.derivWithin_wallGap H T hL (R.mapsTo_neg_sub_span L (R.p_mem_wallSpan hL)),
    show -(-R.p - L) - L = R.p by ring, R.combinedGSlope_eq_gSlope R.p_mem,
    R.combinedJSlope_eq_jSlope ⟨hz.1, hz.2.trans R.q_mem.2⟩]
  have hr := ratio_pos (grid_subset (R.wallSpan_subset hL))
  linarith only [ht, mul_lt_mul_of_pos_left (T.gSlope_lt_two_price R.p_mem) hr]

include C

theorem strictAntiOn_wallGap_left (hL : L ∈ Icc R.L_star (R.D - R.p)) :
    StrictAntiOn (R.wallGap L) (Icc (-R.D) (-R.p - L)) := by
  have ha := R.mapsTo_neg_sub_span L (R.p_mem_wallSpan hL)
  have hpos := R.L_star_mem.1.trans_le hL.1
  have hd := E.derivWithin_wallGap_left_neg S H T hL
  rw [S.derivWithin_wallGap H T hL ha] at hd
  refine C.strictAntiOn_sectorGap S H T hpos ha ?_
  rw [ODERootData.sectorSlopeRatio, le_div_iff₀ (C.combinedGSlope_neg_sub_pos S H T hpos ha)]
  linarith only [hd]

include W

theorem trace_pair_of_isMinOn_wallGap (hL : R.L_star ≤ L) (hz : z ∈ Icc (-R.D) (R.D - L))
    (hm : IsMinOn (R.wallGap L) (Icc (-R.D) (R.D - L)) z) :
    z ∈ Icc (-R.D) R.p ∧ -z - L ∈ Icc (-R.D) R.p := by
  rcases le_total (R.D - R.p) L with h | h
  · exact R.trace_pair_of_long_span h hz
  have ho : L ∈ Icc R.L_star (R.D - R.p) := ⟨hL, h⟩
  have hp := R.p_mem_wallSpan ho
  have ha := R.mapsTo_neg_sub_span L hp
  refine (R.trace_pair_iff ho).mpr ⟨le_of_not_gt fun hl => ?_, le_of_not_gt fun hr => ?_⟩
  · exact (hm ha).not_gt (E.strictAntiOn_wallGap_left C S H T ho
      ⟨hz.1, hl.le⟩ ⟨ha.1, le_rfl⟩ hl)
  · exact (hm hp).not_gt (W.strictMonoOn_wallGap_right C S H T ho
      ⟨le_rfl, hp.2⟩ ⟨hr.le, hz.2⟩ hr)

theorem exists_isMinOn_wallGap (hL : R.L_star ≤ L) (hne : (Icc (-R.D) (R.D - L)).Nonempty) :
    ∃ z ∈ Icc (-R.D) R.p, -z - L ∈ Icc (-R.D) R.p ∧
      IsMinOn (R.wallGap L) (Icc (-R.D) (R.D - L)) z := by
  have hc : ContinuousOn (R.wallGap L) (Icc (-R.D) (R.D - L)) := fun _ hz =>
    (S.hasDerivWithinAt_sectorGap H T (R.L_star_mem.1.trans_le hL) hz (ratio L)).continuousWithinAt
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨hx', hξ⟩ := E.trace_pair_of_isMinOn_wallGap W C S H T hL hx hm
  exact ⟨x, hx', hξ, hm⟩

theorem wall_comparison_iff_trace (hL : R.L_star ≤ L) :
    (∀ z ∈ Icc (-R.D) (R.D - L), ratio L * R.combinedG (-z - L) ≤ R.combinedJ z) ↔
      ∀ z ∈ Icc (-R.D) R.p, -z - L ∈ Icc (-R.D) R.p → ratio L * R.g (-z - L) ≤ R.j z := by
  constructor
  · intro h z hz hξ
    have hc := h z ⟨hz.1, by linarith only [hξ.1]⟩
    rwa [R.combinedG_eq_g hξ, R.combinedJ_eq_j hz] at hc
  · intro h z hz
    obtain ⟨x, hx, hξ, hm⟩ := E.exists_isMinOn_wallGap W C S H T hL ⟨z, hz⟩
    have hn : 0 ≤ R.wallGap L x := by
      rw [R.wallGap_eq_trace hx hξ]
      exact sub_nonneg.mpr (h x hx hξ)
    exact sub_nonneg.mp (hn.trans (hm hz))

theorem wall_comparison_of_trace {b e : ℝ} (he : 0 < e) (heb : e < b) (hb : b ≤ 1.1)
    (hc : b - sin b = e + sin e)
    (htrace : R.L_star < b - e → ∀ x ∈ Icc (-R.D) R.p, -x - (b - e) ∈ Icc (-R.D) R.p →
      sin e * R.g (-x - (b - e)) ≤ sin b * R.j x)
    (hz : z ∈ Icc (-R.D) (R.D - (b - e))) :
    sin e / sin b * R.combinedG (-z - (b - e)) ≤ R.combinedJ z := by
  have hb' : b < π / 2 := by linarith only [hb, pi_gt_three]
  have hr := ratio_eq_of_coord he heb hb'.le hc
  rw [← hr]
  rcases le_or_gt (b - e) R.L_star with h | h
  · have hl := sub_pos.mpr heb
    rw [ratio_eq_sector ⟨hl, h.trans R.L_star_mem.2⟩]
    exact C.sector_comparison S H T ⟨hl, h⟩ hz
  · refine ((E.wall_comparison_iff_trace W C S H T h.le).mpr ?_) z hz
    intro x hx hξ
    have hs := sin_pos_of_pos_of_lt_pi (he.trans heb) (hb'.trans (half_lt_self pi_pos))
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ hs, mul_comm (R.j x)]
    exact htrace h x hx hξ

end UpperWallEndpointCert

end DelaunayDirect
