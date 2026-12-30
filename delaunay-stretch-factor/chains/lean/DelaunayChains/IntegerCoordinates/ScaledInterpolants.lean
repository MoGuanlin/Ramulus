import DelaunayChains.IntegerCoordinates.FaceMatrices

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter Topology Matrix
open scoped InnerProductSpace

def continuousPlane (f : Pt →ᵃ[ℝ] ℝ) : C(Pt, ℝ) := ⟨f, f.continuous_of_finiteDimensional⟩

theorem tendsto_continuousPlane {f : ℕ → Pt →ᵃ[ℝ] ℝ} {g : Pt →ᵃ[ℝ] ℝ}
    (h : Tendsto (fun k => affineCoeffs (f k)) atTop (𝓝 (affineCoeffs g))) :
    Tendsto (fun k => continuousPlane (f k)) atTop (𝓝 (continuousPlane g)) := by
  let E : C((Fin 3 → ℝ) × Pt, ℝ) :=
    ⟨fun z => z.1 0 + z.1 1 * x z.2 + z.1 2 * y z.2, by unfold x y; fun_prop⟩
  have he (a : Pt →ᵃ[ℝ] ℝ) : E.curry (affineCoeffs a) = continuousPlane a := by
    ext p
    exact (affineCoeffs_eval a p).symm
  simpa only [Function.comp_def, he] using (E.curry.continuous.tendsto _).comp h

variable {S : Finset Pt} (D : DelaunayTriangulation S) (α : ℝ) {T : Triangle}

def scaledInterpolant (k : ℕ) (ht : T ∈ D.triangles) : Pt →ᵃ[ℝ] ℝ :=
  (2 * T.circumdisk.radius * copyTime k)⁻¹ • powerInterpolant D α k ht

theorem scaledInterpolant_apply (k : ℕ) (ht : T ∈ D.triangles) (z : Pt) :
    scaledInterpolant D α k ht z =
      powerInterpolant D α k ht z / (2 * T.circumdisk.radius * copyTime k) := by
  rw [scaledInterpolant, smul_apply, smul_eq_mul, div_eq_inv_mul]

def limitPlane (T : Triangle) : Pt →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Pt (-1) + α • facePlane D T

theorem limitPlane_apply (T : Triangle) (z : Pt) :
    limitPlane D α T z = -1 + α * facePlane D T z := rfl

theorem tendsto_scaledInterpolant_values (ht : T ∈ D.triangles) :
    Tendsto (fun k => scaledInterpolant D α k ht ∘ faceSample D α k ht) atTop
      (𝓝 (limitPlane D α T ∘ facePoint T)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [Function.comp_apply, scaledInterpolant_apply, powerInterpolant,
    interpolate_vertex _ (faceSample_mem_perturbedFace D α _ ht i),
    limitPlane_apply, facePlane_vertex D (facePoint_mem T i)]
  exact tendsto_scaled_power_faceSample D α ht i

theorem tendsto_scaledInterpolant_coeffs (ht : T ∈ D.triangles) :
    Tendsto (fun k => affineCoeffs (scaledInterpolant D α k ht)) atTop
      (𝓝 (affineCoeffs (limitPlane D α T))) := by
  have hc : Continuous (fun z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have h := (tendsto_inv_faceMatrix D α ht).prodMk_nhds (tendsto_scaledInterpolant_values D α ht)
  rw [← inv_interpolationMatrix_mulVec (det_interpolationMatrix_facePoint T)]
  refine ((hc.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_det_faceMatrix_ne_zero D α ht] with k hk
  exact inv_interpolationMatrix_mulVec hk (scaledInterpolant D α k ht)

theorem tendsto_scaledInterpolant_apply (ht : T ∈ D.triangles) {z : ℕ → Pt} {q : Pt}
    (hz : Tendsto z atTop (𝓝 q)) :
    Tendsto (fun k => powerInterpolant D α k ht (z k) /
      (2 * T.circumdisk.radius * copyTime k)) atTop (𝓝 (-1 + α * facePlane D T q)) := by
  simp only [← scaledInterpolant_apply, ← limitPlane_apply]
  exact (tendsto_continuousPlane (tendsto_scaledInterpolant_coeffs D α ht)).eval hz

theorem tendsto_powerInterpolant (ht : T ∈ D.triangles) :
    Tendsto (fun k => continuousPlane (powerInterpolant D α k ht)) atTop (𝓝 0) := by
  have h := (tendsto_copyTime.const_mul (2 * T.circumdisk.radius)).smul
    (tendsto_continuousPlane (tendsto_scaledInterpolant_coeffs D α ht))
  rw [mul_zero, zero_smul] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  ext p
  exact smul_inv_smul₀ (powerScale_pos T.circumdisk k).ne' (powerInterpolant D α k ht p)

theorem tendstoUniformlyOn_powerInterpolant (ht : T ∈ D.triangles) {K : Set Pt}
    (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn (fun k z => powerInterpolant D α k ht z) (fun _ => 0) atTop K :=
  (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (tendsto_powerInterpolant D α ht) _ hK.isCompact_closure).mono subset_closure

theorem tendsto_perturbedFace_power (ht : T ∈ D.triangles) (l : copyLabels D) :
    Tendsto (fun k => (perturbedFace D α k ht).circumdisk.power (roundedCopy D α k l))
      atTop (𝓝 (T.circumdisk.power l.val.1)) := by
  have ha : Tendsto (fun k => powerInterpolant D α k ht (roundedCopy D α k l)) atTop (𝓝 0) :=
    (tendsto_powerInterpolant D α ht).eval (tendsto_roundedCopy D α l)
  simpa only [perturbedFace_power, sub_zero] using
    (tendsto_power_roundedCopy D α T.circumdisk l).sub ha

theorem tendsto_scaled_perturbedFace_power (ht : T ∈ D.triangles) (l : copyLabels D)
    (hp : l.val.1 ∈ T.circumdisk.circle) :
    Tendsto (fun k => (perturbedFace D α k ht).circumdisk.power (roundedCopy D α k l) /
      (2 * T.circumdisk.radius * copyTime k)) atTop
      (𝓝 (1 - ⟪circleDir l.val.1 T.circumdisk, copyVelocity D α l.val.1 l.val.2⟫_ℝ -
        α * facePlane D T l.val.1)) := by
  simp only [perturbedFace_power, sub_div]
  convert (tendsto_scaled_power D α l hp).sub
    (tendsto_scaledInterpolant_apply D α ht (tendsto_roundedCopy D α l)) using 2
  ring

end DelaunayChains.IntegerCoordinates
