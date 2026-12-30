import DelaunayChains.FigureMesh.FigureMatch
import DelaunayChains.FigureMesh.NumericAux
import DelaunayChains.LabelExtension

noncomputable section

namespace DelaunayChains.FigureMesh

open LimitFigure LabelExtension Set
open scoped Gradient

namespace ProductChecks

variable {N : LimitFigureBounds} (c : ProductChecks N)
include c

theorem mainEndOrdinates :
    let R := (mainRun N).run
    MainEndOrdinates (R.site .short R.g) (R.site .long R.g) :=
  (mainEndOrdinates_iff N).mpr ⟨c.short_lo, c.long_hi⟩

theorem placementBounds : PlacementBounds (mainRun N).origin (mainRun N).scale :=
  (placementBounds_iff N).mpr ⟨c.origin_x_lo, c.origin_y_hi, c.scale_hi⟩

end ProductChecks

variable (N : LimitFigureBounds)

abbrev sweptRegion : Set Pt :=
  (mainRun N).sweptRegion (period N) (period N).tip (periodScaleBounds N).pos

abbrev K : Set Pt :=
  (mainRun N).K (period N) (period N).tip (periodScaleBounds N).pos

def boundaryData : Set Pt :=
  (figureContract N).Sigma ∪ frontier Qb ∪ (Qb ∩ axialRays)

theorem isCompact_K : IsCompact (K N) :=
  (mainRun N).isCompact_K (periodScaleBounds N).pos (period N).joins

section Boundary

variable (c : ProductChecks N)
include c

theorem lipschitzOnWith_framed_halves :
    let P := figureContract N
    LipschitzOnWith K₀ P.F_label ((P.Sigma ∩ {z | 0 ≤ x z}) ∪ axialRays ∪ frontier Qb) ∧
    LipschitzOnWith K₀ P.F_label ((P.Sigma ∩ {z | x z ≤ 0}) ∪ axialRays ∪ frontier Qb) := by
  have h := (mainRun N).lipschitzOnWith_framed_halves (mainLabel N) (outgoingLabel N)
    (periodTests N) (periodScaleBounds N) (period N).joins c.placementBounds
    c.mainEndOrdinates c.bounds
  rw [boundaryLabel_eq, MainRun.rightSites, sites_eq] at h
  exact h

theorem frontier_sweptRegion : frontier (sweptRegion N) = (figureContract N).Sigma :=
  ((mainRun N).frontier_sweptRegion (periodTests N) (periodScaleBounds N)
    c.placementBounds (period N).joins).trans (sites_eq N)

theorem boundaryData_subset_K : boundaryData N ⊆ K N := by
  have hs := (mainRun N).sites_subset_K (mainLabel N) (outgoingLabel N) (periodTests N)
    (periodScaleBounds N) (period N).joins c.placementBounds c.mainEndOrdinates
  rw [sites_eq] at hs
  have hf := (mainRun N).frame_subset_K (mainLabel N) (outgoingLabel N) (periodTests N)
    (periodScaleBounds N) (period N).joins c.placementBounds c.mainEndOrdinates
  refine union_subset (union_subset hs hf) ?_
  rw [← (mainRun N).K_inter_axis (periodTests N) (periodScaleBounds N) (period N).joins
    c.placementBounds]
  exact inter_subset_left

theorem openParts_eq : openParts Qb (sweptRegion N) = K N \ boundaryData N := by
  rw [sweptRegion, (mainRun N).openParts_eq (periodTests N) (periodScaleBounds N)
    (period N).joins c.placementBounds, sites_eq, ← union_assoc]
  rfl

end Boundary

structure CoveredExtension where
  Fe : Pt → ℝ
  square : ℕ → OrientedSquare
  continuousOn : ContinuousOn Fe (K N)
  agrees : EqOn Fe (figureContract N).F_label (figureContract N).Sigma
  zero_frame : EqOn Fe 0 (frontier Qb)
  zero_rays : EqOn Fe 0 (Qb ∩ axialRays)
  contDiffOn : ContDiffOn ℝ 1 Fe (openParts Qb (sweptRegion N))
  gradient_lt : ∀ z ∈ openParts Qb (sweptRegion N), ‖∇ Fe z‖ < Real.sqrt 2
  cover : OrientedSquare.OrderedCover Fe (openParts Qb (sweptRegion N)) square

theorem exists_extension_and_cover (c : ProductChecks N) : Nonempty (CoveredExtension N) := by
  obtain ⟨Fe, B, he, hb⟩ := (mainRun N).exists_extension_and_cover (mainLabel N)
    (outgoingLabel N) (periodTests N) (periodScaleBounds N) (period N).joins
    c.placementBounds c.mainEndOrdinates c.bounds
  have ha := he.eqOn_sites.trans (label_eqOn N c.placementBounds)
  rw [sites_eq] at ha
  exact ⟨⟨Fe, B, he.continuousOn, ha, he.zero_frame, he.zero_rays, he.contDiffOn,
    he.gradient_lt, hb⟩⟩

namespace CoveredExtension

variable {N} (E : CoveredExtension N)

theorem tips :
    let P := figureContract N
    E.Fe P.T_tip - E.Fe P.T_tip_star = N.C_star * dist P.T_tip_star P.T_tip := by
  intro P
  rw [E.agrees P.hT_mem, E.agrees P.hTstar_mem, P.hlabel_tips, P.hL_eq, P.hdist_tips,
    mul_left_comm]

theorem differentiableAt_square (i : ℕ) {z : Pt} (hz : z ∈ closure (E.square i).region) :
    DifferentiableAt ℝ E.Fe z :=
  (E.contDiffOn.contDiffAt ((isOpen_openParts _ _).mem_nhds
    (E.cover.closure_region_subset i hz))).differentiableAt (by simp)

theorem K_eq_union_closure_patch (c : ProductChecks N) :
    K N = boundaryData N ∪ ⋃ i, closure (OrientedSquare.patch E.square i) := by
  rw [E.cover.iUnion_closure_patch, openParts_eq N c,
    union_sdiff_cancel (boundaryData_subset_K N c)]

end CoveredExtension
end DelaunayChains.FigureMesh
