module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SamplingRowAverage
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Set Metric MeasureTheory
open scoped symmDiff

variable {b : ℕ} {V h : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p q c d : StripPoint}

theorem norm_cubeCenter_sub_le (b : ℕ) (p q : StripPoint) :
    ‖cubeCenter b p - cubeCenter b q‖ ≤ ‖p - q‖ := by
  have hc (x : ℝ) : ‖(1 - α b) * x‖ ≤ ‖x‖ := by
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (α_le_one b))]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (α_pos b).le)
  simp only [cubeCenter, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    add_sub_add_left_eq_sub, ← mul_sub]
  exact max_le_max (hc _) (max_le_max (hc _) le_rfl)

private theorem volume_real_smaller_cube_ge (c : StripPoint) {a : ℝ} (ha : 0 ≤ a) (h : ℝ) :
    a ^ 3 - 3 * a ^ 2 * h ≤ volume.real (closedBall c ((a - h) / 2)) := by
  obtain ⟨w, k, u⟩ := c
  have hv (x : ℝ) : volume.real (closedBall x ((a - h) / 2)) = max (a - h) 0 := by
    rw [Real.closedBall_eq_Icc, Real.volume_real_Icc,
      show x + (a - h) / 2 - (x - (a - h) / 2) = a - h by ring]
  rw [← closedBall_prod_same, ← closedBall_prod_same, Measure.volume_eq_prod,
    measureReal_prod_prod, Measure.volume_eq_prod, measureReal_prod_prod, hv, hv, hv]
  have ht : 0 ≤ max (a - h) 0 := le_max_right _ _
  linarith only [mul_nonneg (sq_nonneg (max (a - h) 0 - a))
    (show 0 ≤ max (a - h) 0 + 2 * a by positivity),
    mul_le_mul_of_nonneg_left (le_max_left (a - h) 0) (sq_nonneg a)]

theorem volume_real_cube_inter_ge (b : ℕ) (hcd : ‖c - d‖ ≤ h) :
    (α b / 2) ^ 3 - 3 * (α b / 2) ^ 2 * h ≤
      volume.real (closedBall c (α b / 4) ∩ closedBall d (α b / 4)) := by
  have hh : (α b / 2 - h) / 2 + ‖(2 : ℝ)‖⁻¹ * dist c d ≤ α b / 4 := by
    rw [Real.norm_of_nonneg zero_le_two, ← div_eq_inv_mul, dist_eq_norm]
    linarith only [hcd]
  have hs : closedBall (midpoint ℝ c d) ((α b / 2 - h) / 2) ⊆
      closedBall c (α b / 4) ∩ closedBall d (α b / 4) :=
    subset_inter (closedBall_subset_closedBall' (by rwa [dist_midpoint_left]))
      (closedBall_subset_closedBall' (by rwa [dist_midpoint_right]))
  exact (volume_real_smaller_cube_ge _ (div_nonneg (α_pos b).le zero_le_two) h).trans
    (measureReal_mono hs (measure_ne_top_of_subset inter_subset_left
      (isCompact_closedBall _ _).measure_lt_top.ne))

theorem volume_real_symmDiff_cube_le (b : ℕ) (hcd : ‖c - d‖ ≤ h) :
    volume.real (closedBall c (α b / 4) ∆ closedBall d (α b / 4)) ≤
      12 * h / α b * volume.real (closedBall c (α b / 4)) := by
  have hc := isCompact_closedBall c (α b / 4)
  have hd := isCompact_closedBall d (α b / 4)
  have h₁ := measureReal_inter_add_sdiff (μ := volume) hd.measurableSet hc.measure_lt_top.ne
  have h₂ := measureReal_inter_add_sdiff (μ := volume) hc.measurableSet hd.measure_lt_top.ne
  rw [volume_real_cube] at h₁
  rw [inter_comm, volume_real_cube] at h₂
  have he : 12 * h / α b * (α b / 2) ^ 3 = 6 * (α b / 2) ^ 2 * h := by
    have := α_pos b
    field_simp
    ring
  rw [measureReal_symmDiff_eq hc.measurableSet hd.measurableSet hc.measure_lt_top.ne
    hd.measure_lt_top.ne, volume_real_cube, he]
  linarith only [h₁, h₂, volume_real_cube_inter_ge b hcd]

theorem volume_real_symmDiff_samplingCube_le (hpq : ‖p - q‖ ≤ h₀ b) :
    volume.real (closedBall (cubeCenter b p) (α b / 4) ∆ closedBall (cubeCenter b q) (α b / 4)) ≤
      12 * h₀ b / α b * volume.real (closedBall (cubeCenter b p) (α b / 4)) :=
  volume_real_symmDiff_cube_le b ((norm_cubeCenter_sub_le b p q).trans hpq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : StripPoint → E} {C : ℝ}

private theorem norm_setIntegral_sub_le_symmDiff {S U : Set StripPoint}
    (hs : IsCompact S) (hu : IsCompact U) (hi : IntegrableOn F S) (hj : IntegrableOn F U)
    (hS : ∀ x ∈ S, ‖F x‖ ≤ C) (hU : ∀ x ∈ U, ‖F x‖ ≤ C) :
    ‖(∫ x in S, F x) - ∫ x in U, F x‖ ≤ C * volume.real (S ∆ U) := by
  rw [← integral_inter_add_sdiff hu.measurableSet hi, ← integral_inter_add_sdiff hs.measurableSet hj,
    inter_comm U S, add_sub_add_left_eq_sub, measureReal_symmDiff_eq hs.measurableSet
      hu.measurableSet hs.measure_lt_top.ne hu.measure_lt_top.ne, mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_setIntegral_le_of_norm_le_const (measure_lt_top_mono sdiff_subset hs.measure_lt_top)
      fun x hx => hS x hx.1
  · exact norm_setIntegral_le_of_norm_le_const (measure_lt_top_mono sdiff_subset hu.measure_lt_top)
      fun x hx => hU x hx.1

theorem norm_cubeMean_sub_le_of_symmDiff {δ : ℝ} (hC : 0 ≤ C)
    (hi : IntegrableOn F (closedBall c (α b / 4))) (hj : IntegrableOn F (closedBall d (α b / 4)))
    (hc : ∀ x ∈ closedBall c (α b / 4), ‖F x‖ ≤ C)
    (hd : ∀ x ∈ closedBall d (α b / 4), ‖F x‖ ≤ C)
    (hδ : volume.real (closedBall c (α b / 4) ∆ closedBall d (α b / 4)) ≤
      δ * volume.real (closedBall c (α b / 4))) :
    ‖cubeMean b F c - cubeMean b F d‖ ≤ C * δ := by
  have hv : 0 < (α b / 2) ^ 3 := by have := α_pos b; positivity
  rw [cubeMean_eq_setAverage, cubeMean_eq_setAverage, setAverage_eq, setAverage_eq,
    volume_real_cube, volume_real_cube, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hv).le, inv_mul_le_iff₀ hv]
  rw [volume_real_cube] at hδ
  refine (norm_setIntegral_sub_le_symmDiff (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    hi hj hc hd).trans ?_
  exact (mul_le_mul_of_nonneg_left hδ hC).trans_eq (by ring)

theorem integrableOn_samplingCube_foldedData (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b) :
    IntegrableOn (foldedData b Q) (closedBall (cubeCenter b p) (α b / 4)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure StripPoint) := by
    simp only [StripPoint, Measure.volume_eq_prod]
    apply Measure.prod.instIsAddHaarMeasure
  rw [← (measurePreserving_add_left volume (cubeCenter b p)).integrableOn_comp_preimage
    (measurableEmbedding_addLeft _), preimage_add_left_closedBall, neg_add_cancel]
  exact (cubeMean_foldedData hq hb hV₀ hV (cubeCenter_mem_cubeDomain hb hp)).1

theorem norm_cubeMean_foldedData_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b) (hq' : q ∈ programBox b)
    (hpq : ‖p - q‖ ≤ h₀ b) :
    ‖cubeMean b (foldedData b Q) (cubeCenter b p) - cubeMean b (foldedData b Q) (cubeCenter b q)‖ ≤
      12 * B b * h₀ b / α b := by
  have hi {x : StripPoint} (hx : x ∈ programBox b) :=
    integrableOn_samplingCube_foldedData hq hb hV₀ hV hx
  have hn {x : StripPoint} (hx : x ∈ programBox b) :
      ∀ y ∈ closedBall (cubeCenter b x) (α b / 4), ‖foldedData b Q y‖ ≤ B b :=
    fun _ hy => ((foldedData_bounds hq hb hV₀ hV
      (interior_subset (samplingCube_subset_interior hb hx hy))).norm_lt_B hb).le
  exact (norm_cubeMean_sub_le_of_symmDiff (B_pos b).le (hi hp) (hi hq') (hn hp) (hn hq')
    (volume_real_symmDiff_samplingCube_le hpq)).trans_eq (by ring)

theorem contractData_sub (b : ℕ) (D D' : RowData) :
    contractData b (D - D') = contractData b D - contractData b D' := by
  ext <;> simp [contractData, mul_sub]

theorem norm_valueSlopes_sampledValue_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b) (hq' : q ∈ programBox b)
    (hpq : ‖p - q‖ ≤ h₀ b) :
    ‖valueSlopes (sampledValue b Q) p - valueSlopes (sampledValue b Q) q‖ ≤
      12 * B b * h₀ b / α b := by
  rw [valueSlopes_sampledValue hq hb hV₀ hV hp, valueSlopes_sampledValue hq hb hV₀ hV hq',
    ← contractData_sub]
  exact (norm_contractData_le _ _).trans (norm_cubeMean_foldedData_sub_le hq hb hV₀ hV hp hq' hpq)

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
