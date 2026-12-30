import DelaunayChains.IntegerCoordinates.CopyLimits

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter Topology Matrix

def affineCoeffs (f : Pt →ᵃ[ℝ] ℝ) : Fin 3 → ℝ :=
  ![f 0, f.linear !₂[1, 0], f.linear !₂[0, 1]]

theorem affineCoeffs_eval (f : Pt →ᵃ[ℝ] ℝ) (p : Pt) :
    f p = affineCoeffs f 0 + affineCoeffs f 1 * x p + affineCoeffs f 2 * y p := by
  have hp : p = x p • !₂[(1 : ℝ), 0] + y p • !₂[(0 : ℝ), 1] := by
    ext i
    fin_cases i <;> simp [x, y]
  calc
    f p = f.linear p + f 0 := congrFun f.decomp p
    _ = _ := by
      conv_lhs => rw [hp]
      simp [map_add, map_smul, affineCoeffs]
      ring

def interpolationMatrix (p : Fin 3 → Pt) : Matrix (Fin 3) (Fin 3) ℝ :=
  affineRows (x ∘ p) (y ∘ p)

theorem interpolationMatrix_mulVec (p : Fin 3 → Pt) (f : Pt →ᵃ[ℝ] ℝ) :
    interpolationMatrix p *ᵥ affineCoeffs f = f ∘ p := by
  funext i
  rw [interpolationMatrix, affineRows_mulVec]
  exact (affineCoeffs_eval f (p i)).symm

theorem inv_interpolationMatrix_mulVec {p : Fin 3 → Pt}
    (h : (interpolationMatrix p).det ≠ 0) (f : Pt →ᵃ[ℝ] ℝ) :
    (interpolationMatrix p)⁻¹ *ᵥ (f ∘ p) = affineCoeffs f := by
  rw [← interpolationMatrix_mulVec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    one_mulVec]

theorem det_interpolationMatrix_facePoint (T : Triangle) :
    (interpolationMatrix (facePoint T)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
  intro v
  let g := Function.extend (facePoint T) v 0
  refine ⟨affineCoeffs (interpolate T g), ?_⟩
  rw [interpolationMatrix_mulVec]
  funext i
  rw [Function.comp_apply, interpolate_vertex g (facePoint_mem T i)]
  exact (facePoint_injective T).extend_apply v 0 i

theorem continuous_interpolationMatrix : Continuous interpolationMatrix := by
  apply continuous_matrix
  intro i j
  fin_cases j <;> simp [interpolationMatrix, affineRows, x, y] <;> fun_prop

variable {S : Finset Pt} (D : DelaunayTriangulation S) (α : ℝ) {T : Triangle}

theorem tendsto_faceSample (ht : T ∈ D.triangles) :
    Tendsto (fun k => faceSample D α k ht) atTop (𝓝 (facePoint T)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_roundedCopy D α (selectedLabel D ht i)

theorem tendsto_faceMatrix (ht : T ∈ D.triangles) :
    Tendsto (fun k => interpolationMatrix (faceSample D α k ht)) atTop
      (𝓝 (interpolationMatrix (facePoint T))) :=
  (continuous_interpolationMatrix.tendsto _).comp (tendsto_faceSample D α ht)

theorem eventually_det_faceMatrix_ne_zero (ht : T ∈ D.triangles) :
    ∀ᶠ k in atTop, (interpolationMatrix (faceSample D α k ht)).det ≠ 0 :=
  ((continuous_interpolationMatrix.matrix_det.tendsto _).comp
    (tendsto_faceSample D α ht)).eventually_ne (det_interpolationMatrix_facePoint T)

theorem eventually_faceSample_not_collinear (ht : T ∈ D.triangles) :
    ∀ᶠ k in atTop, ¬Collinear ℝ (Set.range (faceSample D α k ht)) := by
  filter_upwards [eventually_det_faceMatrix_ne_zero D α ht] with k hk
  intro hc
  apply hk
  apply det_affineRows_of_collinear (faceSample D α k ht)
  exact hc.subset (by simp only [Set.insert_subset_iff, Set.singleton_subset_iff,
    Set.mem_range_self, and_self])

theorem tendsto_inv_faceMatrix (ht : T ∈ D.triangles) :
    Tendsto (fun k => (interpolationMatrix (faceSample D α k ht))⁻¹) atTop
      (𝓝 (interpolationMatrix (facePoint T))⁻¹) := by
  have hi := continuousAt_matrix_inv (interpolationMatrix (facePoint T))
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (det_interpolationMatrix_facePoint T))
  exact hi.tendsto.comp (tendsto_faceMatrix D α ht)

end DelaunayChains.IntegerCoordinates
