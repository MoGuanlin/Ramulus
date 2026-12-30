import DelaunayChains.IntegerCoordinates.PerturbedFaces

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter Topology
open scoped InnerProductSpace

variable {S : Finset Pt} (D : DelaunayTriangulation S) (α : ℝ)
  {C : Disk} {T : Triangle}

theorem roundedCopy_sub (k : ℕ) (l : copyLabels D) :
    roundedCopy D α k l - l.val.1 =
      copyTime k • copyVelocity D α l.val.1 l.val.2 + copyError D α k l := by
  rw [roundedCopy_eq, add_assoc, add_sub_cancel_left]

theorem norm_roundedCopy_sub_le (k : ℕ) (l : copyLabels D) :
    ‖roundedCopy D α k l - l.val.1‖ ≤ (‖copyVelocity D α l.val.1 l.val.2‖ + 1) * copyTime k := by
  have ht := copyTime_pos k
  have ht' : copyTime k ≤ 1 := pow_le_one₀ one_half_pos.le one_half_lt_one.le
  rw [roundedCopy_sub]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, Real.norm_of_nonneg ht.le, add_mul, one_mul, mul_comm]
  exact add_le_add le_rfl ((norm_copyError_le D α k l).trans (sq_le ht.le ht'))

theorem tendsto_roundedCopy (l : copyLabels D) :
    Tendsto (fun k => roundedCopy D α k l) atTop (𝓝 l.val.1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => norm_roundedCopy_sub_le D α k l) ?_
  simpa only [mul_zero] using tendsto_copyTime.const_mul (‖copyVelocity D α l.val.1 l.val.2‖ + 1)

theorem norm_scaled_displacement_sub_le (k : ℕ) (l : copyLabels D) :
    ‖(copyTime k)⁻¹ • (roundedCopy D α k l - l.val.1) -
      copyVelocity D α l.val.1 l.val.2‖ ≤ copyTime k := by
  have ht := copyTime_pos k
  rw [roundedCopy_sub, smul_add, inv_smul_smul₀ ht.ne', add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, inv_mul_le_iff₀ ht, ← sq]
  exact norm_copyError_le D α k l

theorem tendsto_scaled_displacement (l : copyLabels D) :
    Tendsto (fun k => (copyTime k)⁻¹ • (roundedCopy D α k l - l.val.1)) atTop
      (𝓝 (copyVelocity D α l.val.1 l.val.2)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => norm_scaled_displacement_sub_le D α k l) tendsto_copyTime)

theorem tendsto_power_roundedCopy (C : Disk) (l : copyLabels D) :
    Tendsto (fun k => C.power (roundedCopy D α k l)) atTop (𝓝 (C.power l.val.1)) :=
  (((tendsto_roundedCopy D α l).dist tendsto_const_nhds).pow 2).sub tendsto_const_nhds

theorem power_roundedCopy_remainder (k : ℕ) (l : copyLabels D) (hp : l.val.1 ∈ C.circle) :
    |C.power (roundedCopy D α k l) + 2 * C.radius * copyTime k *
      ⟪circleDir l.val.1 C, copyVelocity D α l.val.1 l.val.2⟫_ℝ| ≤
    ((‖copyVelocity D α l.val.1 l.val.2‖ + 1) ^ 2 + 2 * C.radius) * copyTime k ^ 2 := by
  have he : |⟪circleDir l.val.1 C, copyError D α k l⟫_ℝ| ≤ copyTime k ^ 2 := by
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [norm_circleDir hp, one_mul]
    exact norm_copyError_le D α k l
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_roundedCopy_sub_le D α k l) 2
  rw [mul_pow] at hsq
  have hd := congrArg (fun z => ⟪circleDir l.val.1 C, z⟫_ℝ) (roundedCopy_sub D α k l)
  rw [inner_add_right, real_inner_smul_right] at hd
  rw [power_eq_circleDir hp, hd, mul_add, ← mul_assoc, sub_add_eq_sub_sub,
    sub_right_comm, sub_add_cancel, add_mul]
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (mul_pos two_pos C.radius_pos)]
  exact add_le_add hsq (mul_le_mul_of_nonneg_left he (mul_pos two_pos C.radius_pos).le)

theorem powerScale_pos (C : Disk) (k : ℕ) : 0 < 2 * C.radius * copyTime k :=
  mul_pos (mul_pos two_pos C.radius_pos) (copyTime_pos k)

theorem tendsto_scaled_power (l : copyLabels D) (hp : l.val.1 ∈ C.circle) :
    Tendsto (fun k => C.power (roundedCopy D α k l) / (2 * C.radius * copyTime k)) atTop
      (𝓝 (-⟪circleDir l.val.1 C, copyVelocity D α l.val.1 l.val.2⟫_ℝ)) := by
  let B := (‖copyVelocity D α l.val.1 l.val.2‖ + 1) ^ 2 + 2 * C.radius
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun k => B / (2 * C.radius) * copyTime k)
    (fun _ => dist_nonneg) (fun k => ?_) ?_
  · have hs := powerScale_pos C k
    rw [Real.dist_eq, sub_neg_eq_add, div_add' _ _ _ hs.ne', mul_comm _ (2 * C.radius * _),
      abs_div, abs_of_pos hs, div_le_iff₀ hs]
    refine (power_roundedCopy_remainder D α k l hp).trans_eq ?_
    change B * copyTime k ^ 2 = _
    rw [mul_mul_mul_comm, div_mul_cancel₀ _ (mul_pos two_pos C.radius_pos).ne', sq]
  simpa only [mul_zero] using tendsto_copyTime.const_mul (B / (2 * C.radius))

theorem neg_inner_circle_velocity {p : Pt} (hp : p ∈ C.circle) :
    -⟪circleDir p C, copyVelocity D α p (.inl C)⟫_ℝ = -1 + α * faceHeight D C p := by
  rw [copyVelocity_inl, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_circleDir hp]
  ring

theorem tendsto_scaled_power_faceSample (ht : T ∈ D.triangles) (i : Fin 3) :
    Tendsto (fun k => T.circumdisk.power (faceSample D α k ht i) /
      (2 * T.circumdisk.radius * copyTime k)) atTop
      (𝓝 (-1 + α * faceHeight D T.circumdisk (facePoint T i))) := by
  have hp := T.on_circle (facePoint_mem T i)
  rw [← neg_inner_circle_velocity D α hp]
  exact tendsto_scaled_power D α (selectedLabel D ht i) hp

end DelaunayChains.IntegerCoordinates
