import DelaunayChains.Basic.GeneralPosition
import DelaunayChains.IntegerCoordinates.ModularRounding
import DelaunayChains.IntegerCoordinates.CopyVelocities

noncomputable section
namespace DelaunayChains.IntegerCoordinates

variable {S : Finset Pt} (D : DelaunayTriangulation S) (α : ℝ) (k : ℕ)

def copyTarget (l : copyLabels D) : Pt :=
  l.val.1 + copyTime k • copyVelocity D α l.val.1 l.val.2

def copyU (l : copyLabels D) : ℤ :=
  residueRound (copyPrime D) (copyIndex D l) (copyDenom D k * x (copyTarget D α k l))

def copyV (l : copyLabels D) : ℤ :=
  residueRound (copyPrime D) (copyIndex D l ^ 2) (copyDenom D k * y (copyTarget D α k l))

theorem copyU_mod (l : copyLabels D) :
    (copyU D α k l : ZMod (copyPrime D)) = copyIndex D l :=
  residueRound_mod _ _ _

theorem copyV_mod (l : copyLabels D) :
    (copyV D α k l : ZMod (copyPrime D)) = (copyIndex D l : ZMod (copyPrime D)) ^ 2 := by
  rw [copyV, residueRound_mod, Nat.cast_pow]

theorem copyU_injective : Function.Injective (copyU D α k) := by
  intro l r h
  apply copyIndex_mod_injective D
  dsimp only
  rw [← copyU_mod D α k l, ← copyU_mod D α k r, h]

def roundedCopy (l : copyLabels D) : Pt :=
  !₂[(copyU D α k l : ℝ) / copyDenom D k, (copyV D α k l : ℝ) / copyDenom D k]

@[simp] theorem x_roundedCopy (l : copyLabels D) :
    x (roundedCopy D α k l) = (copyU D α k l : ℝ) / copyDenom D k := rfl

@[simp] theorem y_roundedCopy (l : copyLabels D) :
    y (roundedCopy D α k l) = (copyV D α k l : ℝ) / copyDenom D k := rfl

theorem roundedCopy_injective : Function.Injective (roundedCopy D α k) := by
  intro l r h
  have hm : (0 : ℝ) < copyDenom D k := Nat.cast_pos.mpr (copyDenom_pos D k)
  have he := congrArg x h
  rw [x_roundedCopy, x_roundedCopy, div_left_inj₀ hm.ne', Int.cast_inj] at he
  exact copyU_injective D α k he

theorem copyDenom_smul_roundedCopy (l : copyLabels D) :
    (copyDenom D k : ℝ) • roundedCopy D α k l = !₂[(copyU D α k l : ℝ), (copyV D α k l : ℝ)] := by
  have hm : (0 : ℝ) < copyDenom D k := Nat.cast_pos.mpr (copyDenom_pos D k)
  ext i
  fin_cases i <;> simp [roundedCopy, mul_div_cancel₀ _ hm.ne']

def copyError (l : copyLabels D) : Pt := roundedCopy D α k l - copyTarget D α k l

theorem roundedCopy_eq (l : copyLabels D) :
    roundedCopy D α k l =
      l.val.1 + copyTime k • copyVelocity D α l.val.1 l.val.2 + copyError D α k l :=
  (add_sub_cancel _ _).symm

private theorem norm_sub_le_of_coord_le {u v : Pt} {r : ℝ}
    (hx : |x u - x v| ≤ r) (hy : |y u - y v| ≤ r) : ‖u - v‖ ≤ Real.sqrt 2 * r := by
  have hr := (abs_nonneg _).trans hx
  rw [← dist_eq_norm, ← sq_le_sq₀ dist_nonneg (by positivity), dist_sq_coordinates,
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), two_mul]
  exact add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _)))
    (sq_le_sq.mpr (hy.trans (le_abs_self _)))

theorem norm_copyError_le_sqrt (l : copyLabels D) :
    ‖copyError D α k l‖ ≤ Real.sqrt 2 * copyPrime D / (2 * copyDenom D k) := by
  rw [copyError, mul_div_assoc]
  apply norm_sub_le_of_coord_le
  · exact residueRound_div_bound (copyPrime_prime D).pos (copyDenom_pos D k) _ _
  · exact residueRound_div_bound (copyPrime_prime D).pos (copyDenom_pos D k) _ _

theorem norm_copyError_le (l : copyLabels D) : ‖copyError D α k l‖ ≤ copyTime k ^ 2 := by
  refine (norm_copyError_le_sqrt D α k l).trans ?_
  have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  rw [← copyPrime_div_copyDenom D k]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
    (by positivity)).trans_eq (mul_div_mul_left _ _ two_ne_zero)

def roundedSites : Finset Pt :=
  Finset.univ.map ⟨roundedCopy D α k, roundedCopy_injective D α k⟩

theorem mem_roundedSites {p : Pt} :
    p ∈ roundedSites D α k ↔ ∃ l : copyLabels D, roundedCopy D α k l = p := by
  simp [roundedSites]

theorem card_roundedSites : (roundedSites D α k).card = (copyLabels D).card := by
  rw [roundedSites, Finset.card_map, Finset.card_univ, Fintype.card_coe]

theorem card_roundedSites_bounds :
    S.card ≤ (roundedSites D α k).card ∧
      (roundedSites D α k).card ≤ 6 * S.card - 6 - (hullSites S).card := by
  rw [card_roundedSites]
  exact card_copyLabels_bounds D

theorem rationalSites_roundedSites : RationalSites (roundedSites D α k) := by
  intro p hp
  obtain ⟨l, rfl⟩ := (mem_roundedSites D α k).mp hp
  exact ⟨⟨(copyU D α k l : ℚ) / copyDenom D k, by simp⟩,
    ⟨(copyV D α k l : ℚ) / copyDenom D k, by simp⟩⟩

def roundedEquiv : copyLabels D ≃ roundedSites D α k :=
  (Equiv.subtypeUnivEquiv (p := fun l : copyLabels D => l ∈ Finset.univ) Finset.mem_univ).symm.trans
    (Finset.equivMap ⟨_, roundedCopy_injective D α k⟩ _)

@[simp] theorem roundedEquiv_val (l : copyLabels D) :
    (roundedEquiv D α k l).val = roundedCopy D α k l := rfl

def copyProjection : roundedSites D α k → S := labelSite D ∘ (roundedEquiv D α k).symm

@[simp] theorem copyProjection_roundedEquiv (l : copyLabels D) :
    copyProjection D α k (roundedEquiv D α k l) = labelSite D l := by
  simp [copyProjection]

theorem copyProjection_surjective : Function.Surjective (copyProjection D α k) :=
  (labelSite_surjective D).comp (roundedEquiv D α k).symm.surjective

end DelaunayChains.IntegerCoordinates
