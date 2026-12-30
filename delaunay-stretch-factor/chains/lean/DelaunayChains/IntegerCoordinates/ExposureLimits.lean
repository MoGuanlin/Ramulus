import DelaunayChains.IntegerCoordinates.CopyLimits

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter Topology
open scoped InnerProductSpace

variable {S : Finset Pt} {H : Set Pt} {u v : Pt}

def exposureVector (S : Finset Pt) (H : Set Pt) (α : ℝ) (k : ℕ) (p : Pt) : Pt :=
  sideNormal S H -
    (copyTime k * α * (1 - 2 * sideParam S H p) / sideLength S H) • sideTangent S H

theorem tendsto_exposureVector (S : Finset Pt) (H : Set Pt) (α : ℝ) (p : Pt) :
    Tendsto (fun k => exposureVector S H α k p) atTop (𝓝 (sideNormal S H)) := by
  have ht := ((tendsto_copyTime.mul_const α).mul_const
    (1 - 2 * sideParam S H p)).div_const (sideLength S H)
  simpa only [exposureVector, zero_mul, zero_div, zero_smul, sub_zero] using
    (tendsto_const_nhds (x := sideNormal S H)).sub
      (ht.smul (tendsto_const_nhds (x := sideTangent S H)))

theorem IsHullSide.exposure_ne_zero (h : IsHullSide S H) (α : ℝ) (k : ℕ) (p : Pt) :
    innerSL ℝ (exposureVector S H α k p) ≠ 0 := by
  have he : innerSL ℝ (exposureVector S H α k p) (sideNormal S H) = 1 := by
    rw [innerSL_apply_apply, real_inner_comm, exposureVector, inner_sub_right,
      inner_self_eq_one_of_norm_eq_one h.normal_spec.1, real_inner_smul_right,
      h.inner_normal_tangent, mul_zero, sub_zero]
  intro hz
  rw [hz] at he
  exact zero_ne_one he

theorem IsHullSide.exposure_shift (h : IsHullSide S H) (α : ℝ) (k : ℕ) (p : Pt)
    (hu : u ∈ H) (hv : v ∈ H) :
    ⟪exposureVector S H α k p, v - u⟫_ℝ / copyTime k =
      -(α * (1 - 2 * sideParam S H p) * (sideParam S H v - sideParam S H u)) := by
  rw [h.sub_eq_smul_tangent hu hv, real_inner_smul_right, exposureVector, inner_sub_left,
    h.inner_normal_tangent, real_inner_smul_left, inner_self_eq_one_of_norm_eq_one h.norm_tangent,
    mul_one, zero_sub]
  field_simp [h.length_pos.ne', (copyTime_pos k).ne']

variable (D : DelaunayTriangulation S) (α : ℝ)

def exposureErrorCoeff (H : Set Pt) (p : Pt) (l : copyLabels D) : ℝ :=
  1 + |α * (1 - 2 * sideParam S H p) / sideLength S H| *
    (‖copyVelocity D α l.val.1 l.val.2‖ + 1)

theorem exposure_displacement_remainder (h : IsHullSide S H) (p : Pt) (l : copyLabels D) (k : ℕ) :
    |⟪exposureVector S H α k p, roundedCopy D α k l - l.val.1⟫_ℝ -
      copyTime k * ⟪sideNormal S H, copyVelocity D α l.val.1 l.val.2⟫_ℝ| ≤
      exposureErrorCoeff D α H p l * copyTime k ^ 2 := by
  have hn : |⟪sideNormal S H, copyError D α k l⟫_ℝ| ≤ copyTime k ^ 2 := by
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [h.normal_spec.1, one_mul]
    exact norm_copyError_le D α k l
  have ht := abs_real_inner_le_norm (sideTangent S H) (roundedCopy D α k l - l.val.1)
  rw [h.norm_tangent, one_mul] at ht
  rw [exposureVector, inner_sub_left, real_inner_smul_left, sub_right_comm,
    exposureErrorCoeff, add_mul, one_mul]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [roundedCopy_sub, inner_add_right, real_inner_smul_right, add_sub_cancel_left]
    exact hn
  rw [mul_assoc (copyTime k), mul_div_assoc, abs_mul, abs_mul, abs_of_pos (copyTime_pos k)]
  refine (mul_le_mul_of_nonneg_left (ht.trans (norm_roundedCopy_sub_le D α k l))
    (mul_nonneg (copyTime_pos k).le (abs_nonneg _))).trans_eq ?_
  ring

theorem exposure_remainder (h : IsHullSide S H) (p : Pt) (l r : copyLabels D)
    (hl : l.val.1 ∈ H) (hr : r.val.1 ∈ H) (k : ℕ) :
    |⟪exposureVector S H α k p, roundedCopy D α k l - roundedCopy D α k r⟫_ℝ -
      copyTime k * (⟪sideNormal S H, copyVelocity D α l.val.1 l.val.2 -
        copyVelocity D α r.val.1 r.val.2⟫_ℝ -
        α * (1 - 2 * sideParam S H p) * (sideParam S H l.val.1 - sideParam S H r.val.1))| ≤
      (exposureErrorCoeff D α H p l + exposureErrorCoeff D α H p r) * copyTime k ^ 2 := by
  have hs := (div_eq_iff (copyTime_pos k).ne').mp (h.exposure_shift α k p hr hl)
  rw [neg_mul, mul_comm _ (copyTime k)] at hs
  rw [← sub_add_cancel (roundedCopy D α k l - roundedCopy D α k r) (l.val.1 - r.val.1),
    sub_sub_sub_comm, inner_add_right, hs, ← sub_eq_add_neg, mul_sub (copyTime k),
    sub_sub_sub_cancel_right, inner_sub_right, inner_sub_right (sideNormal S H), mul_sub,
    sub_sub_sub_comm, add_mul]
  exact (abs_sub ..).trans (add_le_add (exposure_displacement_remainder D α h p l k)
    (exposure_displacement_remainder D α h p r k))

theorem tendsto_scaled_exposure (h : IsHullSide S H) (p : Pt) (l r : copyLabels D)
    (hl : l.val.1 ∈ H) (hr : r.val.1 ∈ H) :
    Tendsto (fun k => ⟪exposureVector S H α k p,
      roundedCopy D α k l - roundedCopy D α k r⟫_ℝ / copyTime k) atTop
      (𝓝 (⟪sideNormal S H, copyVelocity D α l.val.1 l.val.2 -
          copyVelocity D α r.val.1 r.val.2⟫_ℝ -
        α * (1 - 2 * sideParam S H p) * (sideParam S H l.val.1 - sideParam S H r.val.1))) := by
  let B := exposureErrorCoeff D α H p l + exposureErrorCoeff D α H p r
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun k => B * copyTime k) (fun _ => dist_nonneg) (fun k => ?_) ?_
  · have ht := copyTime_pos k
    rw [Real.dist_eq, div_sub' ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht, mul_assoc B, ← sq]
    exact exposure_remainder D α h p l r hl hr k
  simpa only [mul_zero] using tendsto_copyTime.const_mul B

def sideLabel (H : hullSides S) (p : S) (hp : p.val ∈ H.val) : copyLabels D :=
  ⟨_, side_copyLabel D p.property H.property hp⟩

variable (J : hullSides S) (p q : S)

theorem tendsto_scaled_side_difference (hp : p.val ∈ J.val) (hq : q.val ∈ J.val) :
    Tendsto (fun k => ⟪exposureVector S J.val α k p.val,
      roundedCopy D α k (sideLabel D J q hq) - roundedCopy D α k (sideLabel D J p hp)⟫_ℝ /
        copyTime k) atTop (𝓝 (-α * (sideParam S J.val q.val - sideParam S J.val p.val) ^ 2)) := by
  have h := mem_hullSides.mp J.property
  have he : ⟪sideNormal S J.val, copyVelocity D α q.val (.inr J.val) -
      copyVelocity D α p.val (.inr J.val)⟫_ℝ -
      α * (1 - 2 * sideParam S J.val p.val) *
        (sideParam S J.val q.val - sideParam S J.val p.val) =
      -α * (sideParam S J.val q.val - sideParam S J.val p.val) ^ 2 := by
    rw [copyVelocity_inr, copyVelocity_inr, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, inner_self_eq_one_of_norm_eq_one h.normal_spec.1,
      mul_one, mul_one, add_sub_add_left_eq_sub, ← mul_sub, mul_assoc, ← mul_sub,
      sideOffset_sub_linear, mul_neg, neg_mul]
  rw [← he]
  exact tendsto_scaled_exposure D α h p.val (sideLabel D J q hq) (sideLabel D J p hp) hq hp

theorem tendsto_scaled_competitor (l : copyLabels D) (hl : l.val.1 ∈ J.val) :
    Tendsto (fun k => ⟪exposureVector S J.val α k p.val,
      roundedCopy D α k l - roundedCopy D α k (sideLabel D J (labelSite D l) hl)⟫_ℝ /
        copyTime k) atTop (𝓝 ⟪sideNormal S J.val, copyVelocity D α l.val.1 l.val.2 -
          copyVelocity D α l.val.1 (.inr J.val)⟫_ℝ) := by
  simpa only [sideLabel, labelSite, sub_self, mul_zero, sub_zero] using
    tendsto_scaled_exposure D α (mem_hullSides.mp J.property) p.val l
      (sideLabel D J (labelSite D l) hl) hl hl

end DelaunayChains.IntegerCoordinates
