import DelaunayChains.FigureMesh.MeshFrame
import DelaunayChains.FigureMesh.MeshSquare

noncomputable section

namespace DelaunayChains.FigureMesh.CoveredExtension

open LimitFigure LabelExtension Set
open MeshLimit (MeshData frame)

variable {N : LimitFigureBounds} (E : CoveredExtension N)

theorem directionalBounds (i : ℕ) : (meshSquare (E.square i)).DirectionalBounds E.Fe := by
  constructor
  · rw [meshSquare_region]
    exact fun _ hz => E.differentiableAt_square i hz
  · rw [meshSquare_region]
    intro z hz w hw
    obtain ⟨d, hd⟩ := (meshSquare_normalized_directions (E.square i)).subset
      (mem_image_of_mem _ hw)
    rw [← hd]
    exact ((E.cover.adapted i).bounds z hz).2 d

theorem side_bound (i : ℕ) (j : Fin 2 × Bool) :
    LipschitzOnWith 1 E.Fe ((meshSquare (E.square i)).side j) := by
  rw [meshSquare_side]
  exact E.cover.side_bound i j.1 j.2

variable (c : ProductChecks N)

section
include c

theorem closure_meshSquare_subset (i : ℕ) :
    closure (meshSquare (E.square i)).region ⊆
      K N \ ((figureContract N).Sigma ∪ frame ∪ MeshLimit.axialRays) := by
  rw [meshSquare_region, ← openParts_eq_mesh N c]
  exact E.cover.closure_region_subset i

theorem meshSquare_cover :
    K N \ ((figureContract N).Sigma ∪ frame ∪ MeshLimit.axialRays) ⊆
      ⋃ i, (meshSquare (E.square i)).region := by
  simp only [← openParts_eq_mesh N c, meshSquare_region]
  exact E.cover.covers

end

variable (L : ℕ → Pt × Pt)
  (hL : ∀ i, (L i).1 ∈ (figureContract N).Sigma ∧ (L i).2 ∈ (figureContract N).Sigma)

def meshData : MeshData where
  K := K N
  sigma := (figureContract N).Sigma
  leftTip := (figureContract N).T_tip_star
  rightTip := (figureContract N).T_tip
  compact := isCompact_K N
  in_box := K_subset_frameBox N
  tips := ⟨(figureContract N).hTstar_mem, (figureContract N).hT_mem⟩
  boundary := mesh_boundary_subset_K N c
  chord := L
  endpoints := hL
  square i := meshSquare (E.square i)
  inside i := subset_closure.trans (E.closure_meshSquare_subset c i)
  cover := E.meshSquare_cover c

theorem meshData_patch (i : ℕ) :
    (E.meshData c L hL).patch i = OrientedSquare.patch E.square i := by
  simp only [MeshData.patch, MeshData.earlier, meshData, meshSquare_region,
    OrientedSquare.patch, OrientedSquare.earlier]

theorem meshData_cover :
    let D := E.meshData c L hL
    D.K = D.sigma ∪ frame ∪ MeshLimit.axialRays ∪ ⋃ i, closure (D.patch i) := by
  have h := E.K_eq_union_closure_patch c
  rw [boundaryData_eq] at h
  simpa only [E.meshData_patch c L hL] using! h

end DelaunayChains.FigureMesh.CoveredExtension
