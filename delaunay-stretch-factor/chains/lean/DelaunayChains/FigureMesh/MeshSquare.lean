module

public import DelaunayChains.LabelExtension.OrientedSquare
public import DelaunayChains.MeshLimit.PatchCover
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

namespace DelaunayChains.FigureMesh

open LabelExtension LabelExtension.OrientedSquare Set

variable (A : OrientedSquare)

def meshSquare : MeshLimit.OrientedSquare where
  placement := A.frame.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ A.center)
  halfWidth := A.radius
  positive := A.pos

theorem meshSquare_placement (u : Pt) :
    (meshSquare A).placement u = A.frame.symm u + A.center := rfl

theorem meshSquare_coordinates (p : Pt) :
    (meshSquare A).placement.symm p = A.frame p - A.frame A.center := by
  change A.frame (p - A.center) = _
  rw [map_sub]

theorem meshSquare_linear : (meshSquare A).placement.linearIsometryEquiv = A.frame.symm := by
  ext
  rfl

theorem meshSquare_region : (meshSquare A).region = A.region := by
  ext p
  rw [MeshLimit.OrientedSquare.region, mem_ofPred_eq, meshSquare_coordinates, region,
    mem_preimage, Metric.mem_ball, dist_pi_lt_iff A.pos, Fin.forall_fin_two]
  simp only [Real.dist_eq]
  rfl

theorem meshSquare_side (j : Fin 2 × Bool) :
    (meshSquare A).side j = A.side j.1 j.2 := by
  simp only [MeshLimit.OrientedSquare.side, meshSquare_region, meshSquare_coordinates, side]
  rfl

theorem meshSquare_gridDirections :
    (meshSquare A).gridDirections =
      {axis A.frame 0, axis A.frame 1, axis A.frame 0 - axis A.frame 1} := by
  have h₀ : (!₂[1, 0] : Pt) = EuclideanSpace.single 0 1 :=
    PiLp.ext (Fin.forall_fin_two.mpr (by simp))
  have h₁ : (!₂[0, 1] : Pt) = EuclideanSpace.single 1 1 :=
    PiLp.ext (Fin.forall_fin_two.mpr (by simp))
  have hd : (!₂[1, -1] : Pt) = !₂[1, 0] - !₂[0, 1] :=
    PiLp.ext (Fin.forall_fin_two.mpr (by simp))
  rw [MeshLimit.OrientedSquare.gridDirections, meshSquare_linear, hd, h₀, h₁, map_sub]
  rfl

variable (e : Pt ≃ₗᵢ[ℝ] Pt)

theorem normalize_axis (i : Fin 2) : NormedSpace.normalize (axis e i) = direction e (some i) := by
  rw [direction]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (by simp [axis])

theorem normalize_diagonal : NormedSpace.normalize (axis e 0 - axis e 1) = direction e none := by
  have hn : ‖axis e 0 - axis e 1‖ = Real.sqrt 2 := by
    rw [axis, axis, ← map_sub, LinearIsometryEquiv.norm_map]
    norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [NormedSpace.normalize, hn, direction]

theorem meshSquare_normalized_directions :
    NormedSpace.normalize '' (meshSquare A).gridDirections = range (direction A.frame) := by
  rw [meshSquare_gridDirections, image_insert_eq, image_insert_eq, image_singleton,
    normalize_axis, normalize_axis, normalize_diagonal]
  ext w
  simp only [mem_insert_iff, mem_singleton_iff, mem_range, Option.exists, Fin.exists_fin_two,
    eq_comm (a := w)]
  tauto

end DelaunayChains.FigureMesh
