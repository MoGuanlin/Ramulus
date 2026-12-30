module

public import DelaunayStretch.LowerBound.IndexBalance

@[expose] public noncomputable section

namespace DelaunayStretch
open Set Real

namespace PathArgument
open LowerBound

variable {a b p q : Pt}

theorem repr_sub (q p : Pt) :
    Complex.orthonormalBasisOneI.repr.symm (q - p) =
      ↑(x q - x p) + ↑(y q - y p) * Complex.I := rfl

theorem change_eq_arg_sub_of_avoids_leftRay (γ : Path a b)
    (h : ∀ q ∈ range γ, y q = y p → x p < x q) :
    change γ p = (Complex.orthonormalBasisOneI.repr.symm (b - p)).arg -
      (Complex.orthonormalBasisOneI.repr.symm (a - p)).arg := by
  have hp : p ∉ range γ := fun h' => lt_irrefl _ (h p h' rfl)
  have hc : Continuous fun t => Complex.orthonormalBasisOneI.repr.symm (γ t - p) :=
    Complex.orthonormalBasisOneI.repr.symm.continuous.comp (γ.continuous.sub continuous_const)
  have hs (t : unitInterval) :
      Complex.orthonormalBasisOneI.repr.symm (γ t - p) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, repr_sub]
    simp [sub_pos, sub_ne_zero]
    exact or_iff_not_imp_right.mpr fun he => h _ (mem_range_self t) (not_not.mp he)
  rw [change_eq_of_lift γ hp (Complex.continuousOn_arg.comp_continuous hc hs) (fun _ => rfl),
    Function.comp_apply, Function.comp_apply, γ.target, γ.source]

theorem change_eq_arg_sub_of_right (γ : Path a b) (hp : p ∉ range γ)
    (hx : ∀ q ∈ range γ, x p ≤ x q) :
    change γ p = (Complex.orthonormalBasisOneI.repr.symm (b - p)).arg -
      (Complex.orthonormalBasisOneI.repr.symm (a - p)).arg := by
  refine change_eq_arg_sub_of_avoids_leftRay γ fun q hq hy => (hx q hq).lt_of_ne ?_
  exact fun he => ne_of_mem_of_not_mem hq hp (pt_ext he.symm hy)

theorem direction_mirrorPoint (h : q ≠ p) :
    direction (mirrorPoint p) (mirrorPoint q) = Circle.exp π / direction p q := by
  have hm : Complex.orthonormalBasisOneI.repr.symm (mirrorPoint q - mirrorPoint p) =
      -starRingEnd ℂ (Complex.orthonormalBasisOneI.repr.symm (q - p)) := by
    rw [repr_sub, repr_sub, x_mirrorPoint, x_mirrorPoint, y_mirrorPoint, y_mirrorPoint]
    simp [sub_eq_add_neg, neg_add_rev, add_comm]
  apply Circle.ext
  rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul,
    Circle.coe_inv_eq_conj, coe_direction (mirrorPoint_isometry.injective.ne h),
    mirrorPoint_isometry.dist_eq, coe_direction h, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, ← mul_neg, hm]

theorem change_map_mirrorPoint (γ : Path a b) (p : Pt) :
    change (γ.map mirrorPoint_isometry.continuous) p = -change γ (mirrorPoint p) := by
  have hmem : p ∈ range (γ.map mirrorPoint_isometry.continuous) ↔ mirrorPoint p ∈ range γ := by
    rw [Path.map_coe, range_comp, mirrorPoint_involutive.image_eq_preimage_symm]
    rfl
  by_cases hp : mirrorPoint p ∈ range γ
  · rw [change_of_mem _ (hmem.mpr hp), change_of_mem _ hp, neg_zero]
  have he (t : unitInterval) : Circle.exp (π - lift γ hp t) =
      direction p (γ.map mirrorPoint_isometry.continuous t) := by
    rw [Circle.exp_sub, exp_lift, ← direction_mirrorPoint (ne_of_mem_of_not_mem
      (mem_range_self t) hp), mirrorPoint_mirrorPoint, Path.map_coe, Function.comp_apply]
  rw [change_eq_of_lift _ (mt hmem.mp hp) (continuous_const.sub (lift γ hp).continuous) he,
    change_eq_of_lift γ hp (lift γ hp).continuous (exp_lift γ hp),
    Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left, neg_sub]

end PathArgument

namespace LowerBound.TwoWingChain
open Side PathArgument

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) (hn : 0 < n)
  {p : Pt}

def rightRailPath : Path (rootStart R lower) (rootStart R upper) :=
  ((rightPrefixPath C hn lower).trans (rightTerminalPath C hn)).trans
    (rightPrefixPath C hn upper).symm

theorem range_rightRailPath :
    range (rightRailPath C hn) = railCurve C n ∩ {q | 0 ≤ x q} := by
  have hr : range (rightRailPath C hn) = rightRail C n upper ∪ rightRail C n lower := by
    rw [rightRailPath, Path.trans_range, Path.trans_range, Path.symm_range,
      range_rightPrefixPath, range_rightPrefixPath, range_rightTerminalPath,
      rightTerminalPortion, ← (rightRail_split_at_support C hn upper).1,
      ← (rightRail_split_at_support C hn lower).1]
    ac_rfl
  rw [hr]
  refine Subset.antisymm ?_ ?_
  · rintro q (hq | hq)
    · exact ⟨Or.inl (Or.inr hq), rightRail_x_nonneg C hq⟩
    · exact ⟨Or.inr (Or.inr hq), rightRail_x_nonneg C hq⟩
  · rintro q ⟨hq, hx⟩
    exact hq.imp (fun h => mem_rightRail_of_mem_fullRail C h hx)
      (fun h => mem_rightRail_of_mem_fullRail C h hx)

theorem change_rightRailPath (hp : p ∉ railCurve C n) :
    change (rightRailPath C hn) p = change (rightPrefixPath C hn lower) p +
      change (rightTerminalPath C hn) p - change (rightPrefixPath C hn upper) p := by
  have h : p ∉ range (rightRailPath C hn) := by
    rw [range_rightRailPath]
    exact fun h => hp h.1
  have h₁ := notMem_range_trans h
  have h₂ := notMem_range_trans h₁.1
  rw [rightRailPath, change_trans _ _ h₁.1 h₁.2, change_trans _ _ h₂.1 h₂.2,
    change_symm, sub_eq_add_neg]

theorem change_centralBottomPath (hp : p ∉ railCurve C n) :
    change (centralBottomPath C hn) p =
      change (rightPrefixPath C hn lower) (mirrorPoint p) +
      change (rightPrefixPath C hn lower) p := by
  have h : p ∉ range (centralBottomPath C hn) := fun h =>
    hp (railPortion_subset C hn 2 ((range_railPortionPath C hn 2).subset h))
  have h' := notMem_range_trans h
  rw [centralBottomPath, change_trans _ _ h'.1 h'.2, change_cast, change_map_mirrorPoint,
    change_symm, neg_neg]

theorem railChange_eq_add_mirror (hp : p ∉ railCurve C n) :
    railChange C hn p =
      change (rightRailPath C hn) p + change (rightRailPath C hn) (mirrorPoint p) := by
  have hm : mirrorPoint p ∉ railCurve C n := by
    rw [← mirrorPoint_railCurve C n, mirrorPoint_isometry.injective.mem_set_image]
    exact hp
  rw [railChange, Fin.sum_univ_five, change_rightRailPath C hn hp, change_rightRailPath C hn hm]
  change
    change ((rightPrefixPath C hn upper).symm.cast rfl (rootStart_upper R).symm) p +
      change (rightTerminalPath C hn) p + change (centralBottomPath C hn) p +
      change ((rightTerminalPath C hn).symm.map mirrorPoint_isometry.continuous) p +
      change (((rightPrefixPath C hn upper).map mirrorPoint_isometry.continuous).cast
        ((rootStart_upper R).symm.trans (mirror_rootStart R upper).symm) rfl) p = _
  simp only [change_cast, change_centralBottomPath C hn hp, change_map_mirrorPoint,
    change_symm, neg_neg, sub_eq_add_neg]
  ac_rfl

include hn in
theorem rootCenter_notMem_railCurve : (rootDisk R).center ∉ railCurve C n :=
  (disjoint_interior_diskUnion_railCurve C hn).notMem_of_mem_left
    (rootCenter_mem_interior_diskUnion C n)

theorem change_rightRailPath_rootCenter :
    change (rightRailPath C hn) (rootDisk R).center = π := by
  have hp : (rootDisk R).center ∉ range (rightRailPath C hn) := fun h =>
    rootCenter_notMem_railCurve C hn ((range_rightRailPath C hn).subset h).1
  have hx : ∀ q ∈ range (rightRailPath C hn), x (rootDisk R).center ≤ x q :=
    fun _ h => ((range_rightRailPath C hn).subset h).2
  rw [change_eq_arg_sub_of_right _ hp hx, rootStart_upper, rootStart_lower, repr_sub, repr_sub]
  simp [rootTop, rootW, rootDisk, x, y, add_halves]

theorem railChange_rootCenter : railChange C hn (rootDisk R).center = 2 * π := by
  have hm : mirrorPoint (rootDisk R).center = (rootDisk R).center :=
    congrArg Disk.center (mirror_rootDisk R)
  rw [railChange_eq_add_mirror C hn (rootCenter_notMem_railCurve C hn), hm,
    change_rightRailPath_rootCenter, two_mul]

theorem index_railLoop_rootCenter : index (railLoop C hn) (rootDisk R).center = 1 := by
  rw [index_eq_iff, change_railLoop C hn (rootCenter_notMem_railCurve C hn),
    railChange_rootCenter, Int.cast_one, one_mul]

theorem sum_relativeIndex_eq_railLoop_index_sub_one (hb : p ∈ pathBox R)
    (hf : p ∉ excursionSet C hn) :
    ∑ i, relativeIndex C hn p i = index (railLoop C hn) p - 1 := by
  rw [sum_relativeIndex_eq_sub_railLoop_index C hn hb hf, index_railLoop_rootCenter]

end LowerBound.TwoWingChain
end DelaunayStretch
