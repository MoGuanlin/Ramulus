import DelaunayChains.IntegerCoordinates.SideParameters
import DelaunayChains.IntegerCoordinates.HeightGap

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter Topology
open scoped InnerProductSpace

variable {S : Finset Pt} (D : DelaunayTriangulation S) {C : Disk} {H : Set Pt}
  {p : Pt} {j : CopyKind} {α : ℝ}

def copyFactor (α : ℝ) (p : Pt) : CopyKind → ℝ
  | .inl C => 1 - α * faceHeight D C p
  | .inr H => 1 + α * sideOffset (sideParam S H p)

def copyVelocity (α : ℝ) (p : Pt) (j : CopyKind) : Pt :=
  copyFactor D α p j • copyDirection S p j

theorem copyVelocity_inl :
    copyVelocity D α p (.inl C) = (1 - α * faceHeight D C p) • circleDir p C := rfl

theorem copyVelocity_inr :
    copyVelocity D α p (.inr H) =
      (1 + α * sideOffset (sideParam S H p)) • sideNormal S H := rfl

@[simp] theorem copyFactor_zero (p : Pt) (j : CopyKind) : copyFactor D 0 p j = 1 := by
  cases j <;> simp [copyFactor]

@[simp] theorem copyVelocity_zero (p : Pt) (j : CopyKind) :
    copyVelocity D 0 p j = copyDirection S p j := by
  rw [copyVelocity, copyFactor_zero, one_smul]

theorem continuous_copyFactor (p : Pt) (j : CopyKind) :
    Continuous (fun α => copyFactor D α p j) := by
  cases j <;> simp only [copyFactor] <;> fun_prop

@[fun_prop] theorem continuous_copyVelocity (p : Pt) (j : CopyKind) :
    Continuous (fun α => copyVelocity D α p j) :=
  (continuous_copyFactor D p j).smul continuous_const

@[mk_iff velocityConditions_iff]
structure VelocityConditions (α : ℝ) : Prop where
  pos : 0 < α
  factor_pos : ∀ p ∈ S, ∀ j ∈ copyKinds D p, 0 < copyFactor D α p j
  circle_gap : ∀ T ∈ D.triangles, ∀ q ∈ S, q ∈ T.circumdisk.circle →
    ∀ j ∈ copyKinds D q, j ≠ .inl T.circumdisk →
      0 < 1 - ⟪circleDir q T.circumdisk, copyVelocity D α q j⟫_ℝ - α * facePlane D T q
  side_gap : ∀ H ∈ hullSides S, ∀ p ∈ S, p ∈ H →
    ∀ j ∈ copyKinds D p, j ≠ .inr H →
      0 < ⟪sideNormal S H, copyVelocity D α p (.inr H) - copyVelocity D α p j⟫_ℝ

private theorem pos_near_zero_right {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < f α :=
  ((hf.tendsto 0).mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds h)

theorem eventually_velocityConditions :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), VelocityConditions D α := by
  simp only [velocityConditions_iff, eventually_and, eventually_all_finset,
    eventually_imp_distrib_left]
  refine ⟨self_mem_nhdsWithin, ?_, ?_, ?_⟩
  · intro p _ j _
    exact pos_near_zero_right (continuous_copyFactor D p j) (by simp)
  · intro T ht q _ hq j hj hne
    apply pos_near_zero_right
    · fun_prop
    simp only [copyVelocity_zero, zero_mul, sub_zero]
    exact circle_copy_gap D (D.circumdisk_mem ht) hq hj hne
  intro H hH p _ hp j hj hne
  apply pos_near_zero_right
  · fun_prop
  simp only [copyVelocity_zero, copyDirection_inr]
  exact side_copy_gap D (mem_incidentSides.mpr ⟨hH, hp⟩) hj hne

theorem eventually_velocityConditions_half :
    ∀ᶠ k : ℕ in atTop, VelocityConditions D ((1 / 2 : ℝ) ^ k) :=
  (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one one_half_pos one_half_lt_one).eventually
    (eventually_velocityConditions D)

theorem exists_velocityConditions : ∃ α, VelocityConditions D α :=
  (eventually_velocityConditions D).exists

variable {D}

theorem VelocityConditions.norm_velocity (h : VelocityConditions D α) (hp : p ∈ S)
    (hj : j ∈ copyKinds D p) : ‖copyVelocity D α p j‖ = copyFactor D α p j := by
  rw [copyVelocity, norm_smul, Real.norm_of_nonneg (h.factor_pos p hp j hj).le,
    norm_copyDirection D hj, mul_one]

end DelaunayChains.IntegerCoordinates
