module

public import DelaunayDirect.WeakPrice.Repair.ExtendedAllowance

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set Metric MeasureTheory
open scoped ENNReal Topology

theorem closedBall_triple_eq_prod (y : Triple) (δ : ℝ) :
    closedBall y δ = closedBall y.1 δ ×ˢ closedBall y.2.1 δ ×ˢ closedBall y.2.2 δ := by
  rw [closedBall_prod_same, closedBall_prod_same]

theorem measurePreserving_reversalPoint : MeasurePreserving reversalPoint volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((volume.measurePreserving_neg (G := ℝ)).prod (volume.measurePreserving_neg (G := ℝ)))

namespace Level

variable {X Y : Triple}

def programBox (l : Level) : Set Triple :=
  Icc l.s 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-l.T) l.T

theorem programBox_subset_box (l : Level) : l.programBox ⊆ l.box :=
  Set.prod_mono_right (Set.prod_mono_right (Icc_subset_Icc
    (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one)))

def Φ (l : Level) (X : Triple) : Triple :=
  (X.1 + l.α * (1 - X.1), (1 - l.α) * X.2.1, X.2.2)

def averagingCube (l : Level) (X : Triple) : Set Triple :=
  closedBall (l.Φ X) (l.α / 4)

theorem ε_lt_half (l : Level) : l.ε < 1 / 2 :=
  l.ε_le.trans_lt (by norm_num)

theorem s_lt_half (l : Level) : l.s < 1 / 2 :=
  (pow_le_of_le_one l.ε_pos.le (by linarith only [l.ε_lt_half]) (by decide : 5 ≠ 0)).trans_lt
    l.ε_lt_half

theorem α_pos (l : Level) : 0 < l.α := pow_pos l.ε_pos 21

theorem α_lt_one (l : Level) : l.α < 1 :=
  pow_lt_one₀ l.ε_pos.le (by linarith only [l.ε_lt_half]) (by decide : 21 ≠ 0)

theorem dist_Φ_le (l : Level) (X Y : Triple) : dist (l.Φ X) (l.Φ Y) ≤ dist X Y := by
  have hc (a : ℝ) : |(1 - l.α) * a| ≤ |a| := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr l.α_lt_one)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ l.α_pos.le)
  simp only [Φ, Prod.dist_eq, Real.dist_eq]
  rw [show X.1 + l.α * (1 - X.1) - (Y.1 + l.α * (1 - Y.1)) =
    (1 - l.α) * (X.1 - Y.1) by ring, ← mul_sub]
  exact max_le_max (hc _) (max_le_max (hc _) le_rfl)

theorem dist_Φ_self_le (l : Level) (hX : X ∈ l.programBox) : dist (l.Φ X) X ≤ l.α := by
  have hw := l.s_pos.le.trans hX.1.1
  simp only [Φ, Prod.dist_eq, max_le_iff, dist_self, Real.dist_eq, add_sub_cancel_left]
  refine ⟨?_, ?_, l.α_pos.le⟩
  · rw [abs_mul, abs_of_pos l.α_pos, abs_of_nonneg (sub_nonneg.mpr hX.1.2)]
    exact mul_le_of_le_one_right l.α_pos.le (sub_le_self _ hw)
  · rw [show (1 - l.α) * X.2.1 - X.2.1 = -(l.α * X.2.1) by ring,
      abs_neg, abs_mul, abs_of_pos l.α_pos]
    exact mul_le_of_le_one_right l.α_pos.le (abs_le.mpr hX.2.1)

theorem dist_le_of_mem_averagingCube (l : Level) (hX : X ∈ l.programBox)
    (hY : Y ∈ l.averagingCube X) : dist Y X ≤ 2 * l.α := by
  refine (dist_triangle Y (l.Φ X) X).trans ?_
  exact (add_le_add (mem_closedBall.mp hY) (l.dist_Φ_self_le hX)).trans
    (by linarith only [l.α_pos])

theorem closedBall_Φ_subset_interior (l : Level) (hX : X ∈ l.programBox) :
    closedBall (l.Φ X) (l.α / 2) ⊆ interior l.extendedBox := by
  have hc := (sub_pos.mpr l.α_lt_one).le
  have hk : |(1 - l.α) * X.2.1| ≤ 1 - l.α := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_le.mpr hX.2.1)
  rw [closedBall_triple_eq_prod]
  simp only [Real.closedBall_eq_Icc, Φ, extendedBox, interior_prod_eq, interior_Icc]
  refine Set.prod_mono (Icc_subset_Ioo ?_ ?_)
    (Set.prod_mono (Icc_subset_Ioo ?_ ?_) (Icc_subset_Ioo ?_ ?_))
  · linarith only [mul_nonneg hc (sub_nonneg.mpr hX.1.1),
      mul_pos l.α_pos (sub_pos.mpr l.s_lt_half)]
  · linarith only [mul_nonneg hc (sub_nonneg.mpr hX.1.2), l.α_lt_one, l.s_lt_half]
  · linarith only [(abs_le.mp hk).1, l.α_pos]
  · linarith only [(abs_le.mp hk).2, l.α_pos]
  · linarith only [hX.2.2.1, l.α_lt_one]
  · linarith only [hX.2.2.2, l.α_lt_one]

theorem averagingCube_subset_interior_of_dist_le (l : Level) (hX : X ∈ l.programBox)
    (h : dist Y X ≤ l.α / 4) : l.averagingCube Y ⊆ interior l.extendedBox := by
  refine (closedBall_subset_closedBall' ?_).trans (l.closedBall_Φ_subset_interior hX)
  linarith only [(l.dist_Φ_le Y X).trans h]

theorem eventually_averagingCube_subset_interior (l : Level) (hX : X ∈ l.programBox) :
    ∀ᶠ Y in 𝓝 X, l.averagingCube Y ⊆ interior l.extendedBox := by
  filter_upwards [closedBall_mem_nhds X (div_pos l.α_pos (by norm_num : (0 : ℝ) < 4))]
    with Y hY using l.averagingCube_subset_interior_of_dist_le hX hY

theorem averagingCube_subset_interior (l : Level) (hX : X ∈ l.programBox) :
    l.averagingCube X ⊆ interior l.extendedBox :=
  (l.eventually_averagingCube_subset_interior hX).self_of_nhds

theorem averagingCube_subset_extendedBox (l : Level) (hX : X ∈ l.programBox) :
    l.averagingCube X ⊆ l.extendedBox :=
  (l.averagingCube_subset_interior hX).trans interior_subset

theorem isCompact_averagingCube (l : Level) (X : Triple) : IsCompact (l.averagingCube X) :=
  isCompact_closedBall _ _

theorem measurableSet_averagingCube (l : Level) (X : Triple) :
    MeasurableSet (l.averagingCube X) := measurableSet_closedBall

theorem volume_averagingCube (l : Level) (X : Triple) :
    volume (l.averagingCube X) = ENNReal.ofReal (l.α ^ 3 / 8) := by
  have h : 0 ≤ 2 * (l.α / 4) := by
    have := l.α_pos
    positivity
  rw [averagingCube, closedBall_triple_eq_prod, Measure.volume_eq_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Measure.prod_prod, Real.volume_closedBall, Real.volume_closedBall,
    Real.volume_closedBall, ← ENNReal.ofReal_mul h, ← ENNReal.ofReal_mul h]
  congr 1
  ring

theorem volume_real_averagingCube (l : Level) (X : Triple) :
    volume.real (l.averagingCube X) = l.α ^ 3 / 8 := by
  rw [measureReal_def, l.volume_averagingCube, ENNReal.toReal_ofReal]
  have := l.α_pos
  positivity

theorem volume_real_averagingCube_pos (l : Level) (X : Triple) :
    0 < volume.real (l.averagingCube X) := by
  rw [l.volume_real_averagingCube]
  have := l.α_pos
  positivity

theorem volume_averagingCube_pos (l : Level) (X : Triple) :
    0 < volume (l.averagingCube X) :=
  (ENNReal.toReal_pos_iff.mp (l.volume_real_averagingCube_pos X)).1

theorem volume_averagingCube_lt_top (l : Level) (X : Triple) :
    volume (l.averagingCube X) < ∞ :=
  (ENNReal.toReal_pos_iff.mp (l.volume_real_averagingCube_pos X)).2

theorem Φ_reversalPoint (l : Level) (X : Triple) :
    l.Φ (reversalPoint X) = reversalPoint (l.Φ X) := by
  simp only [Φ, reversalPoint, mul_neg]

theorem Φ_rightAnglePoint (l : Level) (X : Triple) :
    l.Φ (rightAnglePoint X) = rightAnglePoint (l.Φ X) := by
  simp only [Φ, rightAnglePoint, mul_neg, Prod.mk.injEq, and_true]
  ring

theorem reversalPoint_preimage_averagingCube (l : Level) (X : Triple) :
    reversalPoint ⁻¹' l.averagingCube (reversalPoint X) = l.averagingCube X := by
  rw [averagingCube, l.Φ_reversalPoint, reversalPoint_isometry.preimage_closedBall]
  rfl

theorem rightAnglePoint_preimage_averagingCube (l : Level) (X : Triple) :
    rightAnglePoint ⁻¹' l.averagingCube (rightAnglePoint X) = l.averagingCube X := by
  rw [averagingCube, l.Φ_rightAnglePoint, rightAnglePoint_isometry.preimage_closedBall]
  rfl

theorem measurePreserving_reversalPoint_averagingCube (l : Level) (X : Triple) :
    MeasurePreserving reversalPoint (volume.restrict (l.averagingCube X))
      (volume.restrict (l.averagingCube (reversalPoint X))) := by
  rw [← l.reversalPoint_preimage_averagingCube X]
  exact measurePreserving_reversalPoint.restrict_preimage (l.measurableSet_averagingCube _)

theorem measurePreserving_rightAnglePoint_averagingCube (l : Level) (X : Triple) :
    MeasurePreserving rightAnglePoint (volume.restrict (l.averagingCube X))
      (volume.restrict (l.averagingCube (rightAnglePoint X))) := by
  rw [← l.rightAnglePoint_preimage_averagingCube X]
  exact measurePreserving_rightAnglePoint.restrict_preimage (l.measurableSet_averagingCube _)

end Level

end DelaunayDirect.WeakPrice.Repair
