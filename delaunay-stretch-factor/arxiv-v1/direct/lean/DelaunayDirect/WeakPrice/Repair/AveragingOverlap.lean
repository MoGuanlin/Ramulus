module

public import DelaunayDirect.WeakPrice.Repair.AveragingRows

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set Metric MeasureTheory
open scoped ENNReal symmDiff

variable {X Y : Triple} {f : Reading} {p : ℝ}

namespace Level

theorem h_lt_half_α (l : Level) : l.h < l.α / 2 := by
  have hε := pow_le_of_le_one l.ε_pos.le (by linarith only [l.ε_lt_half])
    (by decide : 27 ≠ 0)
  rw [show l.h = l.ε ^ 27 * l.α by rw [h, α, ← pow_add]]
  exact (mul_lt_mul_of_pos_right (hε.trans_lt l.ε_lt_half) l.α_pos).trans_eq (by ring)

theorem closedBall_midpoint_subset_averagingCube_inter (l : Level) (hd : dist X Y ≤ l.h) :
    closedBall (midpoint ℝ (l.Φ X) (l.Φ Y)) (l.α / 4 - l.h / 2) ⊆
      l.averagingCube X ∩ l.averagingCube Y := by
  have hΦ := (l.dist_Φ_le X Y).trans hd
  refine subset_inter (closedBall_subset_closedBall' ?_) (closedBall_subset_closedBall' ?_)
  · rw [dist_midpoint_left, Real.norm_two]
    linarith only [hΦ]
  · rw [dist_midpoint_right, Real.norm_two]
    linarith only [hΦ]

theorem volume_real_averagingCube_inter_ge (l : Level) (hd : dist X Y ≤ l.h) :
    (l.α / 2 - l.h) ^ 3 ≤ volume.real (l.averagingCube X ∩ l.averagingCube Y) := by
  have hr : 0 ≤ l.α / 4 - l.h / 2 := by linarith only [l.h_lt_half_α]
  refine le_trans ?_ (measureReal_mono (l.closedBall_midpoint_subset_averagingCube_inter hd)
    (measure_ne_top_of_subset inter_subset_left (l.volume_averagingCube_lt_top X).ne))
  rw [closedBall_triple_eq_prod, Measure.volume_eq_prod, Measure.volume_eq_prod,
    measureReal_prod_prod, measureReal_prod_prod, Real.volume_real_closedBall hr,
    Real.volume_real_closedBall hr, Real.volume_real_closedBall hr]
  exact le_of_eq (by ring)

theorem volume_real_averagingCube_symmDiff_le (l : Level) (hd : dist X Y ≤ l.h) :
    volume.real (l.averagingCube X ∆ l.averagingCube Y) ≤
      12 * l.h / l.α * volume.real (l.averagingCube X) := by
  have hx := (l.volume_averagingCube_lt_top X).ne
  have hy := (l.volume_averagingCube_lt_top Y).ne
  have he := measureReal_inter_add_sdiff (l.measurableSet_averagingCube Y) hx
  have he' := measureReal_inter_add_sdiff (l.measurableSet_averagingCube X) hy
  rw [inter_comm] at he'
  rw [l.volume_real_averagingCube] at he he'
  rw [measureReal_symmDiff_eq (l.measurableSet_averagingCube X)
    (l.measurableSet_averagingCube Y) hx hy]
  calc
    _ ≤ 2 * (l.α ^ 3 / 8 - (l.α / 2 - l.h) ^ 3) := by
      linarith only [he, he', l.volume_real_averagingCube_inter_ge hd]
    _ ≤ 3 * l.h * l.α ^ 2 / 2 := by
      have h₀ : 0 ≤ 3 * l.α - 2 * l.h := by linarith only [l.α_pos, l.h_lt_half_α]
      linarith only [mul_nonneg (sq_nonneg l.h) h₀]
    _ = _ := by
      rw [l.volume_real_averagingCube]
      have := l.α_pos
      field_simp
      ring

end Level

theorem dist_setIntegral_le_integral_norm_symmDiff
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {S T : Set Ω} {g : Ω → F} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : IntegrableOn g S μ) (ht : IntegrableOn g T μ) :
    dist (∫ y in S, g y ∂μ) (∫ y in T, g y ∂μ) ≤ ∫ y in S ∆ T, ‖g y‖ ∂μ := by
  rw [← integral_inter_add_sdiff hT hs, ← integral_inter_add_sdiff hS ht,
    inter_comm T S, dist_add_left, dist_eq_norm, Set.symmDiff_def,
    setIntegral_union disjoint_sdiff_sdiff (hT.diff hS)
      (hs.mono_set sdiff_subset).norm (ht.mono_set sdiff_subset).norm]
  exact (norm_sub_le ..).trans
    (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))

theorem Level.dist_average_averagingCube_le (l : Level)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Triple → F}
    (hx : IntegrableOn g (l.averagingCube X)) (hy : IntegrableOn g (l.averagingCube Y)) :
    dist (⨍ y in l.averagingCube X, g y) (⨍ y in l.averagingCube Y, g y) ≤
      (∫ y in l.averagingCube X ∆ l.averagingCube Y, ‖g y‖) / volume.real (l.averagingCube X) := by
  have hv := l.volume_real_averagingCube_pos X
  have he := (l.volume_real_averagingCube Y).trans (l.volume_real_averagingCube X).symm
  rw [setAverage_eq, setAverage_eq, he, dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr hv).le,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (dist_setIntegral_le_integral_norm_symmDiff
    (l.measurableSet_averagingCube X) (l.measurableSet_averagingCube Y) hx hy) hv.le

theorem Input.integral_norm_extendedJet_entries_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T)))
    {S : Set Triple} (hS : S ⊆ l.extendedBox) :
    (∫ y in S, ‖(jetAt (extendedP f) y).entries‖) ≤
      (20 / l.s ^ 2) * (volume.real S + l.ε ^ 500) := by
  have hi := (hf.integrableOn_extendedJet_entries l).mono_set hS
  have hD := (hf.integrableOn_extendedD l (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA)).mono_set hS
  have hc : IntegrableOn (fun _ => (1 : ℝ)) S :=
    integrableOn_const (measure_ne_top_of_subset hS l.isCompact_extendedBox.measure_lt_top.ne)
  have hM := ae_restrict_of_ae_restrict_of_subset hS (hf.ae_extendedJet_size_le l)
  refine (integral_mono_ae hi.norm ((hc.fun_add hD).const_mul (20 / l.s ^ 2))
    (hM.mono fun _ h => (le_max_right _ _).trans h)).trans ?_
  rw [integral_const_mul, integral_add hc hD, setIntegral_const, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hf.integral_extendedD_le_of_subset l hA hS))
    (by positivity)

theorem Input.dist_cubeMeanJet_entries_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T)))
    (hX : X ∈ l.programBox) (hY : Y ∈ l.programBox) (hd : dist X Y ≤ l.h) :
    dist (l.cubeMeanJet (extendedP f) X).entries (l.cubeMeanJet (extendedP f) Y).entries ≤
      (20 / l.s ^ 2) * (12 * l.h / l.α + 8 * l.θ) := by
  have hx := l.averagingCube_subset_extendedBox hX
  have hy := l.averagingCube_subset_extendedBox hY
  have hs := symmDiff_subset_union.trans (union_subset hx hy)
  have hi := hf.integrableOn_extendedJet_entries l
  have hv := l.volume_real_averagingCube_pos X
  rw [hf.cubeMeanJet_entries l hX, hf.cubeMeanJet_entries l hY]
  refine (l.dist_average_averagingCube_le (hi.mono_set hx) (hi.mono_set hy)).trans ?_
  refine (div_le_div_of_nonneg_right (hf.integral_norm_extendedJet_entries_le l hA hs) hv.le).trans ?_
  rw [mul_div_assoc, add_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ((div_le_iff₀ hv).mpr (l.volume_real_averagingCube_symmDiff_le hd)) ?_
  rw [l.volume_real_averagingCube, div_div_eq_mul_div, mul_comm, mul_div_assoc, Level.θ]

theorem Level.dist_contractJet_contractJet_le (l : Level) (J K : Jet) :
    dist (l.contractJet J).entries (l.contractJet K).entries ≤ dist J.entries K.entries := by
  have hc (a b : ℝ) : dist ((1 - l.α) * a) ((1 - l.α) * b) ≤ dist a b := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr l.α_lt_one)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ l.α_pos.le)
  simp only [Jet.entries, contractJet, Prod.dist_eq]
  exact max_le_max le_rfl (max_le_max (hc _ _) (max_le_max (hc _ _) le_rfl))

theorem Input.dist_jetAt_meanP_le (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T)))
    (hX : X ∈ l.programBox) (hY : Y ∈ l.programBox) (hd : dist X Y ≤ l.h) :
    dist (jetAt (l.meanP f) X).entries (jetAt (l.meanP f) Y).entries ≤
      (20 / l.s ^ 2) * (12 * l.h / l.α + 8 * l.θ) := by
  rw [hf.jetAt_meanP l hX, hf.jetAt_meanP l hY]
  exact (l.dist_contractJet_contractJet_le _ _).trans (hf.dist_cubeMeanJet_entries_le l hA hX hY hd)

theorem Input.tiltedP_partial_variation (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T)))
    (hX : X ∈ l.programBox) (hY : Y ∈ l.programBox) (hd : dist X Y ≤ l.h) :
    let J := jetAt (l.tiltedP f) X
    let K := jetAt (l.tiltedP f) Y
    let e := (20 / l.s ^ 2) * (12 * l.h / l.α + 8 * l.θ)
    |J.d₁ - K.d₁| ≤ e ∧ |J.d₂ - K.d₂| ≤ e ∧ |J.d₃ - K.d₃| ≤ e := by
  obtain ⟨_, h₁, h₂, h₃⟩ := Jet.dist_entries_le_iff.mp (hf.dist_jetAt_meanP_le l hA hX hY hd)
  simp only [hf.jetAt_tiltedP l hX, hf.jetAt_tiltedP l hY, Level.tiltJet, sub_sub_sub_cancel_right]
  exact ⟨h₁, h₂, h₃⟩

theorem Input.tiltedP_partial_variation_of_mem_cellBox (hf : Input f p) {l : Level}
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) {i : Cell l} (hX : X ∈ cellBox i) :
    let J := jetAt (l.tiltedP f) X
    let K := jetAt (l.tiltedP f) (center i)
    let e := (20 / l.s ^ 2) * (12 * l.h / l.α + 8 * l.θ)
    |J.d₁ - K.d₁| ≤ e ∧ |J.d₂ - K.d₂| ≤ e ∧ |J.d₃ - K.d₃| ≤ e :=
  hf.tiltedP_partial_variation l hA (cellBox_subset_programBox i hX) (center_mem_programBox i)
    ((dist_center_le_of_mem_cellBox hX).trans (half_le_self l.h_pos.le))

end DelaunayDirect.WeakPrice.Repair
