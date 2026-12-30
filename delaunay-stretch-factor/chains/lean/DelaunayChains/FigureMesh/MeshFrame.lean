import DelaunayChains.FigureMesh.Extension
import DelaunayChains.MeshLimit.MeshGeometry

noncomputable section

namespace DelaunayChains.FigureMesh

open LimitFigure LabelExtension Set Metric
open MeshLimit (frameBox frame)

theorem Qb_eq_frameBox : Qb = frameBox := by
  ext p
  simp only [Qb, mem_centeredBox_iff, abs_le, frameBox, mem_ofPred_eq, mem_Icc]

theorem frontier_Qb_eq_frame : frontier Qb = frame := by
  let e : Pt ≃ₜ (Fin 2 → ℝ) := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have h : (0 : ℝ) < 10 := by norm_num
  have box : Qb = e ⁻¹' closedBall 0 10 := by
    ext p
    rw [Qb, mem_centeredBox_iff, mem_preimage, mem_closedBall, dist_pi_le_iff h.le,
      Fin.forall_fin_two]
    simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
    rfl
  rw [box, ← e.preimage_frontier, frontier_closedBall _ h.ne']
  ext p
  rw [mem_preimage, mem_sphere, dist_pi_eq_iff h, Fin.exists_fin_two, Fin.forall_fin_two,
    and_comm, frame, mem_ofPred_eq, ← Qb_eq_frameBox, Qb, mem_centeredBox_iff]
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero]
  rfl

theorem Qb_inter_axialRays_eq : Qb ∩ axialRays = MeshLimit.axialRays := by
  rw [Qb_eq_frameBox]
  rfl

variable (N : LimitFigureBounds)

theorem K_subset_frameBox : K N ⊆ frameBox := by
  rw [← Qb_eq_frameBox]
  exact sdiff_subset

theorem boundaryData_eq :
    boundaryData N = (figureContract N).Sigma ∪ frame ∪ MeshLimit.axialRays := by
  rw [boundaryData, frontier_Qb_eq_frame, Qb_inter_axialRays_eq]

section
variable (c : ProductChecks N)
include c

theorem frameBox_sdiff_K : frameBox \ K N = sweptRegion N := by
  have hs := (mainRun N).sweptRegion_subset_box (mainLabel N) (outgoingLabel N)
    (periodTests N) (periodScaleBounds N) (period N).joins c.placementBounds c.mainEndOrdinates
  rw [← Qb_eq_frameBox]
  exact sdiff_sdiff_cancel_left (hs.trans (centeredBox_three_subset_interior_Qb.trans interior_subset))

theorem mesh_boundary_subset_K :
    (figureContract N).Sigma ∪ frame ∪ MeshLimit.axialRays ⊆ K N := by
  rw [← boundaryData_eq]
  exact boundaryData_subset_K N c

theorem openParts_eq_mesh :
    openParts Qb (sweptRegion N) = K N \ ((figureContract N).Sigma ∪ frame ∪ MeshLimit.axialRays) := by
  rw [openParts_eq N c, boundaryData_eq]

end

namespace CoveredExtension

variable {N} (E : CoveredExtension N)

theorem frame_zero : ∀ p ∈ frame, E.Fe p = 0 := by
  rw [← frontier_Qb_eq_frame]
  exact fun _ hp => E.zero_frame hp

theorem axis_zero : ∀ p ∈ MeshLimit.axialRays, E.Fe p = 0 := by
  rw [← Qb_inter_axialRays_eq]
  exact fun _ hp => E.zero_rays hp

end CoveredExtension
end DelaunayChains.FigureMesh
