module

public import DelaunayDirect.WeakPrice.IntegratedErrors.RecoveryVariation

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory ProbabilityTheory

theorem sq_integral_abs_le_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) :
    (∫ x, |g x| ∂μ) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂μ := by
  have h := variance_nonneg (fun x => ‖g x‖) μ
  rw [variance_eq_sub hg.norm, sub_nonneg] at h
  simpa only [Pi.pow_apply, Real.norm_eq_abs, sq_abs] using h

namespace Grid

variable {n : ℕ}

theorem nodeLaw_eq_withDensity_nodeDensity {j : Fin (n + 1)}
    (h₀ : 0 < j.val) (h₁ : j.val < n) :
    nodeLaw j = (volume.restrict (Icc 0 1)).withDensity
      (fun x => ENNReal.ofReal (nodeDensity j x)) := by
  rw [nodeLaw_of_interior h₀ h₁, nodeDensity, dite_eq_left ⟨h₀, h₁⟩]
  rfl

theorem edgeDensity_eq_nodeDensity_mul_ratio {i : Fin n} (hi : 0 < i.val) (x : ℝ) :
    edgeDensity i x = nodeDensity i.castSucc x * ((n : ℝ) * x / i.val) := by
  rw [edgeDensity, nodeDensity_castSucc, ← pow_sub_one_mul hi.ne' x]
  field_simp

theorem edgeLaw_eq_withDensity_nodeLaw {i : Fin n} (hi : 0 < i.val) :
    edgeLaw i = (nodeLaw i.castSucc).withDensity
      (fun x => ENNReal.ofReal ((n : ℝ) * x / i.val)) := by
  rw [edgeLaw, nodeLaw_eq_withDensity_nodeDensity (j := i.castSucc) hi i.isLt,
    ← withDensity_mul _ (continuous_nodeDensity _).measurable.ennreal_ofReal (by fun_prop)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hx₀ := hx.1
  rw [Pi.mul_apply, edgeDensity_eq_nodeDensity_mul_ratio hi, ENNReal.ofReal_mul' (by positivity)]

theorem edgeLaw_absolutelyContinuous_nodeLaw_castSucc {i : Fin n} (hi : 0 < i.val) :
    edgeLaw i ≪ nodeLaw i.castSucc := by
  rw [edgeLaw_eq_withDensity_nodeLaw hi]
  exact withDensity_absolutelyContinuous _ _

theorem rnDeriv_edgeLaw_nodeLaw_castSucc {i : Fin n} (hi : 0 < i.val) :
    (edgeLaw i).rnDeriv (nodeLaw i.castSucc) =ᵐ[nodeLaw i.castSucc]
      fun x => ENNReal.ofReal ((n : ℝ) * x / i.val) := by
  rw [edgeLaw_eq_withDensity_nodeLaw hi]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

theorem tvDist_edgeLaw_nodeLaw_castSucc_eq_integral {i : Fin n} (hi : 0 < i.val) :
    tvDist (edgeLaw i) (nodeLaw i.castSucc) =
      ∫ x, |(n : ℝ) * x / i.val - 1| ∂nodeLaw i.castSucc := by
  rw [tvDist_eq_integral_abs_rnDeriv_of_ac (edgeLaw_absolutelyContinuous_nodeLaw_castSucc hi)]
  apply integral_congr_ae
  filter_upwards [rnDeriv_edgeLaw_nodeLaw_castSucc hi, ae_mem_Icc_nodeLaw i.pos i.castSucc]
    with x hr hx
  have hx₀ := hx.1
  rw [hr, ENNReal.toReal_ofReal (by positivity), abs_sub_comm]

theorem sq_tvDist_edgeLaw_nodeLaw_castSucc_le {i : Fin n} (hi : 0 < i.val) :
    tvDist (edgeLaw i) (nodeLaw i.castSucc) ^ 2 ≤
      (n - (i.val : ℝ)) / ((i.val : ℝ) * (n + 1 : ℝ)) := by
  rw [tvDist_edgeLaw_nodeLaw_castSucc_eq_integral hi, ← integral_ratio_sub_one_sq_nodeLaw hi]
  apply sq_integral_abs_le_integral_sq
  simp_rw [div_eq_mul_inv]
  exact (((memLp_id_nodeLaw i.pos i.castSucc 2).const_mul (n : ℝ)).mul_const
    (i.val : ℝ)⁻¹).sub (memLp_const 1)

theorem tvDist_edgeLaw_nodeLaw_castSucc_le_inv_sqrt {i : Fin n} (hi : 0 < i.val) :
    tvDist (edgeLaw i) (nodeLaw i.castSucc) ≤ 1 / Real.sqrt (i.val : ℝ) := by
  calc
    _ ≤ Real.sqrt (1 / (i.val : ℝ)) := by
      apply Real.le_sqrt_of_sq_le
      refine (sq_tvDist_edgeLaw_nodeLaw_castSucc_le hi).trans ?_
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
    _ = _ := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

def endpointVariationBound (j : ℕ) : ℝ :=
  if j = 0 then 2 else 1 / Real.sqrt (j : ℝ)

@[simp] theorem endpointVariationBound_zero : endpointVariationBound 0 = 2 := by
  simp [endpointVariationBound]

@[simp] theorem endpointVariationBound_succ (j : ℕ) :
    endpointVariationBound (j + 1) = 1 / Real.sqrt (j + 1 : ℝ) := by
  simp [endpointVariationBound]

theorem tvDist_edgeLaw_nodeLaw_castSucc_le (i : Fin n) :
    tvDist (edgeLaw i) (nodeLaw i.castSucc) ≤ endpointVariationBound i.val := by
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · rw [show i.castSucc = 0 from Fin.ext hi, tvDist_edgeLaw_nodeLaw_zero, hi,
      endpointVariationBound_zero]
  · rw [endpointVariationBound, ite_eq_right hi.ne']
    exact tvDist_edgeLaw_nodeLaw_castSucc_le_inv_sqrt hi

theorem edgeLawVariation_le (i : Fin n) :
    edgeLawVariation i ≤ endpointVariationBound i.val + endpointVariationBound i.rev.val :=
  (edgeLawVariation_le_add i).trans
    (add_le_add (tvDist_edgeLaw_nodeLaw_castSucc_le i) (tvDist_edgeLaw_nodeLaw_castSucc_le i.rev))

end Grid

end DelaunayDirect.WeakPrice.IntegratedErrors
