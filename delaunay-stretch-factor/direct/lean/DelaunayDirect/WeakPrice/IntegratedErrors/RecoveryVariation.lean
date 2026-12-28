module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryEdgeAverage
import Mathlib.MeasureTheory.Measure.Sub

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

section Integral

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : α → ℝ} {L : ℝ}

private theorem abs_integral_sub_integral_le_of_measure_le (h : μ ≤ ν)
    (hν : Integrable g ν) (hL : ∀ᵐ x ∂ν, |g x| ≤ L) :
    |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ L * tvDist μ ν := by
  have hd : ν - μ ≤ ν := Measure.sub_le
  have he := integral_add_measure (hν.mono_measure hd) (hν.mono_measure h)
  rw [Measure.sub_add_cancel_of_le h] at he
  have hm : (ν - μ).real univ = ν.real univ - μ.real univ := by
    rw [eq_sub_iff_add_eq, ← measureReal_add_apply, Measure.sub_add_cancel_of_le h]
  rw [abs_sub_comm, he, add_sub_cancel_right, ← Real.norm_eq_abs, tvDist_of_le h, ← hm]
  apply norm_integral_le_of_norm_le_const
  simp only [Real.norm_eq_abs]
  exact ae_mono hd hL

theorem abs_integral_sub_integral_le_tvDist (hμ : Integrable g μ) (hν : Integrable g ν)
    (hLμ : ∀ᵐ x ∂μ, |g x| ≤ L) (hLν : ∀ᵐ x ∂ν, |g x| ≤ L) :
    |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ L * tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [← integral_add_compl hs.measurableSet hμ, ← integral_add_compl hs.measurableSet hν,
    add_sub_add_comm, ← tvDist_restrict_add_compl hs.measurableSet, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact abs_integral_sub_integral_le_of_measure_le hs.le_on hν.integrableOn
      (ae_restrict_of_ae hLν)
  · rw [abs_sub_comm, tvDist_comm]
    exact abs_integral_sub_integral_le_of_measure_le hs.ge_on_compl hμ.integrableOn
      (ae_restrict_of_ae hLμ)

end Integral

section Product

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem tvDist_prod_same_right (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ρ : Measure β) [IsProbabilityMeasure ρ] :
    tvDist (μ.prod ρ) (ν.prod ρ) = tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hc : (s ×ˢ (univ : Set β))ᶜ = sᶜ ×ˢ univ := by ext p; simp
  have ht : IsHahnDecomposition (μ.prod ρ) (ν.prod ρ) (s ×ˢ univ) := by
    refine ⟨hs.measurableSet.prod .univ, ?_, ?_⟩
    · rw [← Measure.prod_restrict, ← Measure.prod_restrict]
      exact Measure.prod_mono hs.le_on le_rfl
    · rw [hc, ← Measure.prod_restrict, ← Measure.prod_restrict]
      exact Measure.prod_mono hs.ge_on_compl le_rfl
  rw [ht.tvDist_eq, hs.tvDist_eq, hc]
  simp only [measureReal_prod_prod, probReal_univ, mul_one]

theorem tvDist_prod_same_left (ρ : Measure β) [IsProbabilityMeasure ρ]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (ρ.prod μ) (ρ.prod ν) = tvDist μ ν := by
  have he : MeasurableEmbedding (Prod.swap : β × α → α × β) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  rw [← Grid.tvDist_map_embedding (ρ.prod μ) (ρ.prod ν) he,
    Measure.prod_swap, Measure.prod_swap, tvDist_prod_same_right]

theorem tvDist_prod_le (μ ν : Measure α) (ρ σ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
    tvDist (μ.prod ρ) (ν.prod σ) ≤ tvDist μ ν + tvDist ρ σ := by
  refine (tvDist_triangle _ (ν.prod ρ) _).trans ?_
  rw [tvDist_prod_same_right, tvDist_prod_same_left]

end Product

namespace Grid

variable {n : ℕ}

def edgeLawVariation (i : Fin n) : ℝ :=
  max (tvDist (edgeLaw i) (nodeLaw i.castSucc)) (tvDist (edgeLaw i) (nodeLaw i.succ))

def cellLawVariation (C : Cell n) : ℝ :=
  edgeLawVariation C.1 + edgeLawVariation C.2.1 + edgeLawVariation C.2.2

theorem tvDist_edgeLaw_nodeLaw_endpoint_le (i : Fin n) (b : Bool) :
    tvDist (edgeLaw i) (nodeLaw (endpoint i b)) ≤ edgeLawVariation i := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem edgeLawVariation_nonneg (i : Fin n) : 0 ≤ edgeLawVariation i :=
  tvDist_nonneg.trans (tvDist_edgeLaw_nodeLaw_endpoint_le i false)

theorem cellLawVariation_nonneg (C : Cell n) : 0 ≤ cellLawVariation C :=
  add_nonneg (add_nonneg (edgeLawVariation_nonneg _) (edgeLawVariation_nonneg _))
    (edgeLawVariation_nonneg _)

theorem edgeLawVariation_le_add (i : Fin n) :
    edgeLawVariation i ≤ tvDist (edgeLaw i) (nodeLaw i.castSucc) +
      tvDist (edgeLaw i.rev) (nodeLaw i.rev.castSucc) := by
  rw [edgeLawVariation, tvDist_edgeLaw_nodeLaw_succ]
  exact max_le (le_add_of_nonneg_right tvDist_nonneg) (le_add_of_nonneg_left tvDist_nonneg)

private theorem tvDist_prod_edgeProduct_le (C : Cell n) {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (ht : tvDist (edgeLaw C.1) μ ≤ edgeLawVariation C.1)
    (hk : tvDist (edgeLaw C.2.1) ν ≤ edgeLawVariation C.2.1)
    (hz : tvDist (edgeLaw C.2.2) ρ ≤ edgeLawVariation C.2.2) :
    tvDist (μ.prod (ν.prod ρ)) (edgeProduct C) ≤ cellLawVariation C := by
  rw [tvDist_comm, cellLawVariation, add_assoc]
  refine (tvDist_prod_le _ _ _ _).trans (add_le_add ht ?_)
  exact (tvDist_prod_le _ _ _ _).trans (add_le_add hk hz)

theorem tvDist_nodeProduct_edgeProduct_le (C : Cell n) (a : Corner) :
    tvDist (nodeProduct (corner C a)) (edgeProduct C) ≤ cellLawVariation C :=
  tvDist_prod_edgeProduct_le C (tvDist_edgeLaw_nodeLaw_endpoint_le C.1 a.1)
    (tvDist_edgeLaw_nodeLaw_endpoint_le C.2.1 a.2.1)
    (tvDist_edgeLaw_nodeLaw_endpoint_le C.2.2 a.2.2)

theorem tvDist_tEdgeProduct_edgeProduct_le (C : Cell n) (b : EdgeChoice) :
    tvDist (tEdgeProduct C.1 (endpoint C.2.1 b.1) (endpoint C.2.2 b.2))
      (edgeProduct C) ≤ cellLawVariation C :=
  tvDist_prod_edgeProduct_le C (by simp [edgeLawVariation_nonneg])
    (tvDist_edgeLaw_nodeLaw_endpoint_le C.2.1 b.1)
    (tvDist_edgeLaw_nodeLaw_endpoint_le C.2.2 b.2)

theorem tvDist_kEdgeProduct_edgeProduct_le (C : Cell n) (d : EdgeChoice) :
    tvDist (kEdgeProduct (endpoint C.1 d.1) C.2.1 (endpoint C.2.2 d.2))
      (edgeProduct C) ≤ cellLawVariation C :=
  tvDist_prod_edgeProduct_le C (tvDist_edgeLaw_nodeLaw_endpoint_le C.1 d.1)
    (by simp [edgeLawVariation_nonneg]) (tvDist_edgeLaw_nodeLaw_endpoint_le C.2.2 d.2)

theorem tvDist_zEdgeProduct_edgeProduct_le (C : Cell n) (e : EdgeChoice) :
    tvDist (zEdgeProduct (endpoint C.1 e.1) (endpoint C.2.1 e.2) C.2.2)
      (edgeProduct C) ≤ cellLawVariation C :=
  tvDist_prod_edgeProduct_le C (tvDist_edgeLaw_nodeLaw_endpoint_le C.1 e.1)
    (tvDist_edgeLaw_nodeLaw_endpoint_le C.2.1 e.2) (by simp [edgeLawVariation_nonneg])

theorem abs_integral_sub_edgeAverage_le (C : Cell n) {μ : Measure (ℝ × ℝ × ℝ)}
    [IsFiniteMeasure μ] {g : Params → ℝ} {L : ℝ}
    (hQ : ∀ᵐ u ∂μ, physicalParams u ∈ Q) (hd : tvDist μ (edgeProduct C) ≤ cellLawVariation C)
    (hμ : Integrable (fun u => g (physicalParams u)) μ)
    (he : Integrable (fun u => g (physicalParams u)) (edgeProduct C))
    (hL : ∀ P ∈ Q, |g P| ≤ L) :
    |(∫ u, g (physicalParams u) ∂μ) - edgeAverage g C| ≤ L * cellLawVariation C := by
  have h₀ := (abs_nonneg _).trans (hL _ (cellCenter_mem_Q C))
  exact (abs_integral_sub_integral_le_tvDist hμ he (hQ.mono fun _ hu => hL _ hu)
    ((ae_physicalParams_mem_Q_edgeProduct C).mono fun _ hu => hL _ hu)).trans
      (mul_le_mul_of_nonneg_left hd h₀)

end Grid

end DelaunayDirect.WeakPrice.IntegratedErrors
