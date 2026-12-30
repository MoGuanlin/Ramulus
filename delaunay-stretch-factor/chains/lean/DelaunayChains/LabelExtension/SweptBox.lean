import DelaunayChains.LabelExtension.FrameData
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.LabelBounds
import DelaunayChains.LabelExtension.BoundarySites
import DelaunayChains.LabelExtension.NormalizedCurves
import DelaunayChains.LabelExtension.CurveTangents
import DelaunayChains.LabelExtension.BallBounds
import DelaunayChains.LabelExtension.FigureBounds
import DelaunayChains.LabelExtension.FigureContacts
import DelaunayChains.LabelExtension.GeneratingChords
import DelaunayChains.LabelExtension.SweptOpen

noncomputable section

namespace DelaunayChains.LabelExtension.MainRun

open Real Set

variable {N : LimitFigureBounds} (M : MainRun N) {P : UnitPeriod N} {τ d : Pt} {κ : ℝ}

def K (P : UnitPeriod N) (τ : Pt) (hk : 0 < κ) : Set Pt := Qb \ M.sweptRegion P τ hk

theorem K_subset_Qb (P : UnitPeriod N) (τ : Pt) (hk : 0 < κ) : M.K P τ hk ⊆ Qb :=
  sdiff_subset

theorem isCompact_K (hk : 0 < κ) (hj : P.Joins τ d κ) : IsCompact (M.K P τ hk) :=
  isCompact_Qb.diff (M.isOpen_sweptRegion hk hj)

variable (F : M.run.ShortLabel (2 * N.H)) (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))
  (h : P.Tests τ) (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ)
  (ho : PlacementBounds M.origin M.scale)
  (he : MainEndOrdinates (M.run.site .short M.run.g) (M.run.site .long M.run.g))
include h hk hj ho

theorem sweptRegion_subset_of_convex {S : Set Pt} (hs : Convex ℝ S)
    (hsites : M.sites P τ κ ⊆ S) : M.sweptRegion P τ hk.pos ⊆ S := by
  rintro z ⟨D, a, b, hc, hz⟩
  have he := hc.emptyChord h hk ho hj
  exact hs.openSegment_subset (hsites he.left_mem.1) (hsites he.right_mem.1) hz

include F G he

theorem sweptRegion_subset_box : M.sweptRegion P τ hk.pos ⊆ centeredBox 3 :=
  M.sweptRegion_subset_of_convex h hk hj ho (convex_centeredBox 3)
    (M.sites_subset_box F G h hk hj ho he)

theorem closure_sweptRegion_subset_box : closure (M.sweptRegion P τ hk.pos) ⊆ centeredBox 3 :=
  closure_minimal (M.sweptRegion_subset_box F G h hk hj ho he) (isCompact_centeredBox 3).isClosed

theorem frame_subset_K : frontier Qb ⊆ M.K P τ hk.pos := by
  have hs := (M.sweptRegion_subset_box F G h hk hj ho he).trans centeredBox_three_subset_interior_Qb
  exact fun _ hz => ⟨frontier_subset_iff_isClosed.mpr isCompact_Qb.isClosed hz,
    fun hg => hz.2 (hs hg)⟩

theorem sites_subset_K : M.sites P τ κ ⊆ M.K P τ hk.pos := by
  have hs := (M.sites_subset_box F G h hk hj ho he).trans centeredBox_three_subset_interior_Qb
  exact fun _ hz => ⟨interior_subset (hs hz),
    (sweptRegion_disjoint_sites h hk ho hj).notMem_of_mem_right hz⟩

theorem openParts_nonempty : (openParts Qb (M.sweptRegion P τ hk.pos)).Nonempty := by
  let z : Pt := !₂[4, 0]
  have h₀ : (0 : Pt) ∈ centeredBox 3 := mem_centeredBox_of_norm_le (by norm_num)
  have hz : z ∈ Metric.ball (0 : Pt) 7 := by
    rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 7), dist_sq_coordinates]
    norm_num [z, x, y]
  have hout : z ∉ centeredBox 3 := by norm_num [mem_centeredBox_iff, z, x, y]
  refine ⟨z, ⟨ball_seven_subset_interior_Qb h₀ hz, fun hg =>
    hout (M.closure_sweptRegion_subset_box F G h hk hj ho he hg)⟩, ?_⟩
  change x z ≠ 0
  norm_num [z, x]

end DelaunayChains.LabelExtension.MainRun
