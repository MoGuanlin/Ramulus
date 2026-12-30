import DelaunayDirect.SaturatedTrials.SmoothSum
import DelaunayDirect.SaturatedTrials.VariationRates

namespace DelaunayDirect.SaturatedTrials

open Real Filter Topology FaceData

noncomputable section

variable {m : ℕ}

private theorem sum_mul_prefix {n k : ℕ} (a : Fin n → ℝ) (b : Fin k → ℝ)
    (r : Fin k → Fin n → Prop) [∀ j i, Decidable (r j i)] :
    (∑ i, a i * ∑ j with r j i, b j) = ∑ j, (∑ i with r j i, a i) * b j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm' fun _ _ => by simp

namespace Pattern

def angleRate (P : Pattern m) (v : ℝ) (d : Rates m) (f : Fin (m + 1)) :=
  d.A f - d.B f + Q v (P.φ f.castSucc) * (-sin (P.A f) * d.A f) -
    Q v (P.φ f.succ) * (-sin (P.B f) * d.B f)

def faceDifferential (P : Pattern m) (v : ℝ) (d : Rates m) (f : Fin (m + 1)) :=
  P.angleRate v d f - P.suffixP v f.castSucc * (cos (P.A f) * d.A f) +
    P.suffixP v f.succ * (cos (P.B f) * d.B f) - P.H v f * d.p f

theorem faceDifferential_eq (P : Pattern m) (v : ℝ) (d : Rates m) (f : Fin (m + 1)) :
    P.faceDifferential v d f =
      (1 - Q v (P.φ f.castSucc) * sin (P.A f) - P.suffixP v f.castSucc * cos (P.A f)) * d.A f -
      (1 - Q v (P.φ f.succ) * sin (P.B f) - P.suffixP v f.succ * cos (P.B f)) * d.B f -
      P.H v f * d.p f := by
  unfold faceDifferential angleRate
  ring

def qRate (P : Pattern m) (v : ℝ) (d : Rates m) (c : ℝ) (i : Fin (m + 2)) :=
  v * (cos (P.φ i) * (c + ∑ f : Fin (m + 1) with f.castSucc < i, d.p f))

variable {P : Pattern m}

theorem Strict.trial_contribution (hp : P.Strict) (v : ℝ) (d : Rates m) (j : Fin m) :
    (∑ f with j.succ ≤ f, (P f).w * P.b v f) * P.trialRate d j =
      (P j.castSucc).w * (P.suffixP v j.castSucc.succ * (cos (P.B j.castSucc) * d.B j.castSucc)) -
      (P j.succ).w * (P.suffixP v j.castSucc.succ * (cos (P.A j.succ) * d.A j.succ)) := by
  obtain ⟨hb, ha⟩ := hp.trial_sines j
  rw [← hp.width_mul_suffixP, trialRate, mul_sub]
  congr 1
  · rw [trialWidth]
    field_simp
  · rw [hp.trialWidth_eq]
    field_simp

theorem Strict.weight_contribution (hp : P.Strict) (v : ℝ) (d : Rates m) :
    (∑ f, (P f).w * P.b v f * ∑ j : Fin m with j.succ ≤ f, P.trialRate d j) =
      (∑ f, (P f).w * (P.suffixP v f.succ * (cos (P.B f) * d.B f))) -
      (∑ f, (P f).w * (P.suffixP v f.castSucc * (cos (P.A f) * d.A f))) := by
  rw [sum_mul_prefix (fun f => (P f).w * P.b v f) (P.trialRate d) (fun j f => j.succ ≤ f)]
  conv_rhs =>
    lhs; rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    rhs; rw [Fin.sum_univ_succ]
  simp only [Fin.succ_last, Fin.castSucc_zero, suffixP_last, suffixP_zero, zero_mul, mul_zero,
    add_zero, zero_add, Fin.castSucc_succ, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => hp.trial_contribution v d j

theorem Feasible.direction_contribution (hp : P.Feasible) (v : ℝ) (d : Rates m) (c : ℝ) :
    (∑ f, (P f).w * cos (P.A f) * P.qRate v d c f.castSucc) -
      (∑ f, (P f).w * cos (P.B f) * P.qRate v d c f.succ) =
      -(∑ f, (P f).w * P.H v f * d.p f) := by
  rw [collect_cosines P.A P.B (fun f => (P f).w) hp.apex_angles.1 hp.apex_angles.2]
  apply congrArg Neg.neg
  calc
    (∑ i, P.coeff i * P.qRate v d c i) =
        v * ∑ i, P.coeff i * cos (P.φ i) *
          (c + ∑ f : Fin (m + 1) with f.castSucc < i, d.p f) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold qRate
      ring
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.cos_sum, zero_mul, zero_add]
      rw [sum_mul_prefix (fun i => P.coeff i * cos (P.φ i)) d.p (fun f i => f.castSucc < i),
        Finset.mul_sum]
      simp only [hp.weight_mul_H, mul_assoc]

namespace HasRates

variable {q : ℝ → Variables m} {d : Rates m}

theorem coeff (h : P.HasRates q d) (hp : P.Strict) (i : Fin (m + 2)) :
    DifferentiableAt ℝ (fun t => (q t).coeff (P 0).w i) 0 := by
  cases i using Fin.cases with
  | zero => simp only [Variables.coeff_zero]; exact differentiableAt_const _
  | succ f =>
    cases f using Fin.lastCases with
    | last =>
      simp only [Fin.succ_last, Variables.coeff_last]
      exact (h.weight hp _).differentiableAt
    | cast j =>
      simp only [Variables.coeff_trial]
      exact (((h.weight hp _).fun_mul (h.cos_B hp.toFeasible _)).fun_sub
        ((h.weight hp _).fun_mul (h.cos_A hp.toFeasible _))).differentiableAt

theorem rotation (h : P.HasRates q d) (hp : P.Strict) :
    DifferentiableAt ℝ (fun t => (q t).rotation (P 0).w) 0 := by
  have hx : ((q 0).vector (P 0).w).1 ≠ 0 := by
    rw [h.base, hp.coords_vector]
    exact hp.X_pos.ne'
  unfold Variables.rotation
  refine DifferentiableAt.arctan (DifferentiableAt.fun_div ?_ ?_ hx)
  · simp only [Variables.vector, vectorSum]
    exact DifferentiableAt.fun_sum fun i _ => (h.coeff hp i).mul (h.dir i).cos.differentiableAt
  · simp only [Variables.vector, vectorSum]
    exact DifferentiableAt.fun_sum fun i _ => (h.coeff hp i).mul (h.dir i).sin.differentiableAt

theorem hasDerivAt_Q (h : P.HasRates q d) (hp : P.Strict) (v : ℝ) :
    ∃ c : ℝ, ∀ i, HasDerivAt (fun t => Q v ((q t).φ (P 0).w i)) (P.qRate v d c i) 0 := by
  let c := d.initialDir + deriv (fun t => (q t).rotation (P 0).w) 0
  refine ⟨c, fun i => ?_⟩
  have hφ : HasDerivAt (fun t => (q t).φ (P 0).w i)
      (c + ∑ f : Fin (m + 1) with f.castSucc < i, d.p f) 0 := by
    refine ((h.dir i).fun_add (h.rotation hp).hasDerivAt).congr_deriv ?_
    exact add_right_comm _ _ _
  simpa only [h.base, hp.coords_φ, Q, qRate] using hφ.sin.const_mul v

theorem weighted_b (h : P.HasRates q d) (hp : P.Strict) (v : ℝ) {c : ℝ}
    (hQ : ∀ i, HasDerivAt (fun t => Q v ((q t).φ (P 0).w i)) (P.qRate v d c i) 0)
    (f : Fin (m + 1)) :
    HasDerivAt (fun t => (q t).weight (P 0).w f * (q t).b (P 0).w v f)
      ((P f).w * P.b v f * (∑ j : Fin m with j.succ ≤ f, P.trialRate d j) +
        (P f).w * P.angleRate v d f +
        ((P f).w * cos (P.A f) * P.qRate v d c f.castSucc -
          (P f).w * cos (P.B f) * P.qRate v d c f.succ)) 0 := by
  have hb := (((h.A f).fun_sub (h.B f)).fun_add
    ((hQ f.castSucc).fun_mul (h.cos_A hp.toFeasible f))).fun_sub
    ((hQ f.succ).fun_mul (h.cos_B hp.toFeasible f))
  refine ((h.weight hp f).fun_mul hb).congr_deriv ?_
  rw [h.base, hp.coords_weight, hp.coords_A, hp.coords_B, hp.coords_φ]
  unfold b faceTerm angleRate
  ring

theorem smoothPart (h : P.HasRates q d) (hp : P.Strict) (v : ℝ) :
    HasDerivAt (fun t => (q t).smoothPart (P 0).w v)
      (∑ f, (P f).w * P.faceDifferential v d f) 0 := by
  obtain ⟨c, hQ⟩ := h.hasDerivAt_Q hp v
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun f _ => h.weighted_b hp v hQ f
  have he := (hp.eventually_sum_b v).comp_tendsto h.tendsto
  refine (hs.congr_of_eventuallyEq he.symm).congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hp.weight_contribution, hp.direction_contribution]
  simp only [faceDifferential, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_assoc]
  ring

theorem smoothPart_single (h : P.HasRates q d) (hp : P.Strict) (v : ℝ) (f : Fin (m + 1))
    (hzero : ∀ g, g ≠ f → d.A g = 0 ∧ d.B g = 0 ∧ d.p g = 0) :
    HasDerivAt (fun t => (q t).smoothPart (P 0).w v)
      ((P f).w * P.faceDifferential v d f) 0 := by
  refine (h.smoothPart hp v).congr_deriv (Finset.sum_eq_single_of_mem f (Finset.mem_univ f) ?_)
  intro g _ hgf
  obtain ⟨ha, hb, ht⟩ := hzero g hgf
  simp only [faceDifferential_eq, ha, hb, ht, mul_zero, sub_zero]

end HasRates

end Pattern

end

end DelaunayDirect.SaturatedTrials
