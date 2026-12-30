module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryAngularSlope
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Integral

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

variable {n : ℕ} {f : Params → ℝ} {V : ℝ}

namespace Grid

theorem lineDeriv_physicalLabel (g : ℝ → ℝ) (y : ℝ) :
    lineDeriv (fun x => g (2 * x - 1)) 0 1 y = 2 * lineDeriv g (-1) 1 (2 * y - 1) := by
  have h : (-1 < 2 * y - 1 ∧ 2 * y - 1 < 1) ↔ 0 < y ∧ y < 1 := by
    constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith
  rw [lineDeriv, lineDeriv, if_congr h rfl rfl]
  split
  · rw [deriv_comp_mul_left 2 (fun x => g (x - 1)), deriv_comp_sub_const, smul_eq_mul]
  · rw [mul_zero]

theorem forwardSlope_integral_labelNodeLaw (j : Fin n) {g : ℝ → ℝ}
    (hg : LipschitzOnWith 1 g (Icc (-1) 1)) :
    forwardSlope labelNode (fun b => ∫ y, g (2 * y - 1) ∂nodeLaw b) j =
      ∫ y, lineDeriv g (-1) 1 (2 * y - 1) ∂edgeLaw j := by
  have ha : AbsolutelyContinuousOnInterval (fun y => g (2 * y - 1)) 0 1 := by
    refine hg.comp_absolutelyContinuousOnInterval (g := fun y => 2 * y - 1) ?_ ?_
    · rw [uIcc_of_le zero_le_one]
      exact fun _ hy => physicalLabel_mem hy
    · exact ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  rw [forwardSlope, labelNode_step, div_div_eq_mul_div, mul_comm,
    edge_identity_lineDeriv j ha]
  simp_rw [lineDeriv_physicalLabel]
  rw [integral_const_mul, mul_div_cancel_left₀ _ two_ne_zero]

theorem forwardSlope_integral_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {g : α × β → ℝ} (x : Fin (n + 1) → ℝ) (i : Fin n)
    (ν : Fin (n + 1) → Measure β) [∀ a, SFinite (ν a)]
    (hg : ∀ a, Integrable g (μ.prod (ν a))) :
    forwardSlope x (fun a => ∫ u, g u ∂μ.prod (ν a)) i =
      ∫ p, forwardSlope x (fun a => ∫ q, g (p, q) ∂ν a) i ∂μ := by
  simp_rw [fun a => integral_prod _ (hg a)]
  exact (integral_forwardSlope x i (fun a => (hg a).integral_prod_left)).symm

abbrev zEdgeProduct (i j : Fin (n + 1)) (h : Fin n) : Measure (ℝ × ℝ × ℝ) :=
  (nodeLaw i).prod ((nodeLaw j).prod (edgeLaw h))

abbrev kEdgeProduct (i : Fin (n + 1)) (j : Fin n) (h : Fin (n + 1)) : Measure (ℝ × ℝ × ℝ) :=
  (nodeLaw i).prod ((edgeLaw j).prod (nodeLaw h))

theorem ae_physicalParams_mem_Q_zEdgeProduct (i j : Fin (n + 1)) (h : Fin n) :
    ∀ᵐ u ∂zEdgeProduct i j h, physicalParams u ∈ Q :=
  ae_physicalParams_mem_Q (ae_mem_Icc_nodeLaw h.pos i) (ae_mem_Icc_nodeLaw h.pos j)
    (ae_mem_Icc_edgeLaw h)

theorem ae_physicalParams_mem_Q_kEdgeProduct (i : Fin (n + 1)) (j : Fin n) (h : Fin (n + 1)) :
    ∀ᵐ u ∂kEdgeProduct i j h, physicalParams u ∈ Q :=
  ae_physicalParams_mem_Q (ae_mem_Icc_nodeLaw j.pos i) (ae_mem_Icc_edgeLaw j)
    (ae_mem_Icc_nodeLaw j.pos h)

end Grid

open Grid

theorem ReadingLaws.forwardSlope_z_nodeLaw (hf : ReadingLaws f V) (h : Fin n) {t y : ℝ}
    (ht : t ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    forwardSlope unitNode (fun a => ∫ z, f (physicalParams (t, y, z)) ∂nodeLaw a) h =
      ∫ z, dz f (physicalParams (t, y, z)) ∂edgeLaw h := by
  simp only [physicalParams, dz]
  exact forwardSlope_integral_nodeLaw h
    (hf.absolutelyContinuousOnInterval_z ht (physicalLabel_mem hy)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one))

theorem ReadingLaws.forwardSlope_k_nodeLaw (hf : ReadingLaws f V) (j : Fin n) {t z : ℝ}
    (ht : t ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    forwardSlope labelNode (fun a => ∫ y, f (physicalParams (t, y, z)) ∂nodeLaw a) j =
      ∫ y, dk f (physicalParams (t, y, z)) ∂edgeLaw j := by
  simp only [physicalParams, dk]
  exact forwardSlope_integral_labelNodeLaw j (hf.lipschitzOnWith_k ht hz)

namespace IsWeakReading

theorem integrable_dz_physicalParams (hf : IsWeakReading f V)
    {μ : Measure (ℝ × ℝ × ℝ)} [IsFiniteMeasure μ] (hμ : ∀ᵐ u ∂μ, physicalParams u ∈ Q) :
    Integrable (fun u => dz (recoveryReading f) (physicalParams u)) μ := by
  have hm := (measurable_dz hf.continuous_recoveryReading).comp continuous_physicalParams.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable V ?_
  filter_upwards [hμ] with u hu
  rw [Real.norm_eq_abs]
  exact hf.isWeakReading_recoveryReading.toReadingLaws.abs_dz_le hu

theorem integrable_dk_physicalParams (hf : IsWeakReading f V)
    {μ : Measure (ℝ × ℝ × ℝ)} [IsFiniteMeasure μ] (hμ : ∀ᵐ u ∂μ, physicalParams u ∈ Q) :
    Integrable (fun u => dk (recoveryReading f) (physicalParams u)) μ := by
  have hm := (measurable_dk hf.continuous_recoveryReading).comp continuous_physicalParams.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hμ] with u hu
  have hk := hf.isWeakReading_recoveryReading.toReadingLaws.dk_mem hu
  rw [Real.norm_of_nonneg hk.1]
  exact hk.2

theorem integrable_dz_zEdgeProduct (hf : IsWeakReading f V) (i j : Fin (n + 1)) (h : Fin n) :
    Integrable (fun u => dz (recoveryReading f) (physicalParams u)) (zEdgeProduct i j h) :=
  hf.integrable_dz_physicalParams (ae_physicalParams_mem_Q_zEdgeProduct i j h)

theorem integrable_dk_kEdgeProduct (hf : IsWeakReading f V) (i : Fin (n + 1)) (j : Fin n)
    (h : Fin (n + 1)) :
    Integrable (fun u => dk (recoveryReading f) (physicalParams u)) (kEdgeProduct i j h) :=
  hf.integrable_dk_physicalParams (ae_physicalParams_mem_Q_kEdgeProduct i j h)

theorem zSlope_recoveryNodes (hf : IsWeakReading f V) (i j : Fin (n + 1)) (h : Fin n) :
    zSlope (recoveryNodes f) i j h =
      ∫ u, dz (recoveryReading f) (physicalParams u) ∂zEdgeProduct i j h := by
  have hi (a : Fin (n + 1)) := hf.integrable_recoveryReading_nodeProduct h.pos (i, j, a)
  have hd := hf.integrable_dz_zEdgeProduct i j h
  refine (forwardSlope_integral_prod unitNode h
    (fun a => (nodeLaw j).prod (nodeLaw a)) hi).trans ?_
  rw [integral_prod _ hd]
  apply integral_congr_ae
  filter_upwards [ae_mem_Icc_nodeLaw h.pos i, ae_all_iff.mpr (fun a => (hi a).prod_right_ae),
    hd.prod_right_ae] with t ht hft hdt
  refine (forwardSlope_integral_prod unitNode h nodeLaw hft).trans ?_
  rw [integral_prod _ hdt]
  apply integral_congr_ae
  filter_upwards [ae_mem_Icc_nodeLaw h.pos j] with y hy
  exact hf.isWeakReading_recoveryReading.toReadingLaws.forwardSlope_z_nodeLaw h ht hy

theorem kSlope_recoveryNodes (hf : IsWeakReading f V) (i : Fin (n + 1)) (j : Fin n)
    (h : Fin (n + 1)) :
    kSlope (recoveryNodes f) i j h =
      ∫ u, dk (recoveryReading f) (physicalParams u) ∂kEdgeProduct i j h := by
  have hi (a : Fin (n + 1)) := hf.integrable_recoveryReading_nodeProduct j.pos (i, a, h)
  have hd := hf.integrable_dk_kEdgeProduct i j h
  refine (forwardSlope_integral_prod labelNode j
    (fun a => (nodeLaw a).prod (nodeLaw h)) hi).trans ?_
  rw [integral_prod _ hd]
  apply integral_congr_ae
  filter_upwards [ae_mem_Icc_nodeLaw j.pos i, ae_all_iff.mpr (fun a => (hi a).prod_right_ae),
    hd.prod_right_ae] with t ht hft hdt
  rw [integral_prod_symm _ hdt]
  simp_rw [fun a => integral_prod_symm _ (hft a)]
  rw [← integral_forwardSlope labelNode j (fun a => (hft a).integral_prod_right)]
  apply integral_congr_ae
  filter_upwards [ae_mem_Icc_nodeLaw j.pos h] with z hz
  exact hf.isWeakReading_recoveryReading.toReadingLaws.forwardSlope_k_nodeLaw j ht hz

theorem cellZ_recoveryNodes (hf : IsWeakReading f V) (C : Cell n) (b : EdgeChoice) :
    cellZ (recoveryNodes f) C b =
      ∫ u, dz (recoveryReading f) (physicalParams u)
        ∂zEdgeProduct (endpoint C.1 b.1) (endpoint C.2.1 b.2) C.2.2 :=
  hf.zSlope_recoveryNodes (endpoint C.1 b.1) (endpoint C.2.1 b.2) C.2.2

theorem cellK_recoveryNodes (hf : IsWeakReading f V) (C : Cell n) (b : EdgeChoice) :
    cellK (recoveryNodes f) C b =
      ∫ u, dk (recoveryReading f) (physicalParams u)
        ∂kEdgeProduct (endpoint C.1 b.1) C.2.1 (endpoint C.2.2 b.2) :=
  hf.kSlope_recoveryNodes (endpoint C.1 b.1) C.2.1 (endpoint C.2.2 b.2)

theorem zSlope_recoveryNodes_mem (hf : IsWeakReading f V) (i j : Fin (n + 1)) (h : Fin n) :
    zSlope (recoveryNodes f) i j h ∈ Icc (-V) V := by
  rw [hf.zSlope_recoveryNodes]
  refine (convex_Icc _ _).integral_mem isClosed_Icc ?_ (hf.integrable_dz_zEdgeProduct i j h)
  filter_upwards [ae_physicalParams_mem_Q_zEdgeProduct i j h] with u hu
  exact abs_le.mp (hf.isWeakReading_recoveryReading.toReadingLaws.abs_dz_le hu)

theorem kSlope_recoveryNodes_mem (hf : IsWeakReading f V) (i : Fin (n + 1)) (j : Fin n)
    (h : Fin (n + 1)) : kSlope (recoveryNodes f) i j h ∈ Icc 0 1 := by
  rw [hf.kSlope_recoveryNodes]
  refine (convex_Icc _ _).integral_mem isClosed_Icc ?_ (hf.integrable_dk_kEdgeProduct i j h)
  filter_upwards [ae_physicalParams_mem_Q_kEdgeProduct i j h] with u hu
  exact hf.isWeakReading_recoveryReading.toReadingLaws.dk_mem hu

theorem nodalLaws_recoveryNodes (hf : IsWeakReading f V) (hn : 0 < n) :
    NodalLaws (n := n) (recoveryNodes f) V where
  price := hf.price
  left := hf.recoveryNodes_left hn
  right := hf.recoveryNodes_right hn
  reverse := hf.recoveryNodes_reverse hn
  k_slope := hf.kSlope_recoveryNodes_mem
  z_slope := hf.zSlope_recoveryNodes_mem

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
