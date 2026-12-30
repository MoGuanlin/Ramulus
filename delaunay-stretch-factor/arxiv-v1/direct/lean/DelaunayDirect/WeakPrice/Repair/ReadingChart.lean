module

public import DelaunayDirect.WeakPrice.Repair.RepairedJets

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open MeasureTheory Real Set

variable {T Z : ℝ}

theorem z_r (Z : ℝ) : z (r Z) = Z := by
  unfold z r
  ring

theorem r_mem (hz : Z ∈ Icc 0 1) : r Z ∈ Icc (-1) 1 := by
  unfold r
  constructor <;> linarith only [hz.1, hz.2]

theorem r_one_sub (Z : ℝ) : r (1 - Z) = -r Z := by
  unfold r
  ring

theorem hasDerivAt_r (Z : ℝ) : HasDerivAt r 2 Z :=
  (((hasDerivAt_id' Z).const_mul 2).sub_const 1).congr_deriv (mul_one _)

theorem abs_r_sub_r (Y Z : ℝ) : |r Y - r Z| = 2 * |Y - Z| := by
  rw [show r Y - r Z = 2 * (Y - Z) by unfold r; ring, abs_mul, abs_of_pos two_pos]

theorem a_zero : a 0 = π := by simp [a, φ]

theorem a_one : a 1 = 0 := by simp [a, φ]

theorem a_eq_arctan (ht : T ∈ Icc 0 1) : a T = π / 2 - 2 * arctan (r T) := by
  rcases ht.2.eq_or_lt with rfl | h
  · rw [a_one, show r 1 = 1 by norm_num [r], arctan_one]
    ring
  have he := arctan_add (show 1 * r T < 1 by unfold r; linarith)
  have hq : (1 + r T) / (1 - 1 * r T) = T / (1 - T) := by
    rw [show 1 + r T = 2 * T by unfold r; ring,
      show 1 - 1 * r T = 2 * (1 - T) by unfold r; ring]
    exact mul_div_mul_left _ _ two_ne_zero
  rw [arctan_one, hq] at he
  rw [a, φ, ite_eq_right h.ne, ← he]
  ring

theorem strictAntiOn_a : StrictAntiOn a (Icc 0 1) := by
  intro T ht U hu h
  rw [a_eq_arctan ht, a_eq_arctan hu]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (arctan_strictMono (show r T < r U by unfold r; linarith)) two_pos) _

theorem a_mem (ht : T ∈ Icc 0 1) : a T ∈ Icc 0 π := by
  rw [mem_Icc, ← a_one, ← a_zero]
  exact ⟨strictAntiOn_a.antitoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2,
    strictAntiOn_a.antitoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1⟩

theorem one_add_r_sq (T : ℝ) : 1 + r T ^ 2 = 2 * lambda T := by
  unfold r lambda
  ring

theorem half_le_lambda (T : ℝ) : 1 / 2 ≤ lambda T := by
  linarith only [one_add_r_sq T, sq_nonneg (r T)]

theorem lambda_pos (T : ℝ) : 0 < lambda T :=
  lt_of_lt_of_le (by norm_num) (half_le_lambda T)

theorem ell_pos (ht : T ∈ Ioo 0 1) : 0 < ell T :=
  div_pos (mul_pos (mul_pos two_pos ht.1) (sub_pos.mpr ht.2)) (lambda_pos T)

theorem sin_a (ht : T ∈ Icc 0 1) : sin (a T) = ell T := by
  rw [a_eq_arctan ht, sin_pi_div_two_sub, cos_two_mul, cos_sq_arctan, one_add_r_sq, ell,
    show 2 * (1 / (2 * lambda T)) = 1 / lambda T by ring, div_sub_one (lambda_pos T).ne']
  congr 1
  unfold lambda
  ring

theorem cos_a (ht : T ∈ Icc 0 1) : cos (a T) = -cosPhi T := by
  rw [a_eq_arctan ht, cos_pi_div_two_sub, sin_two_mul, sin_arctan, cos_arctan,
    mul_assoc, div_mul_div_comm, ← sq, sq_sqrt (by positivity), one_add_r_sq, cosPhi, r]
  ring

theorem hasDerivWithinAt_a (ht : T ∈ Icc 0 1) :
    HasDerivWithinAt a (-2 / lambda T) (Icc 0 1) T := by
  have hd := ((hasDerivAt_r T).arctan.const_mul 2).const_sub (π / 2)
  refine (hd.hasDerivWithinAt.congr_of_mem (fun _ h => a_eq_arctan h) ht).congr_deriv ?_
  rw [one_add_r_sq]
  ring

theorem hasDerivAt_a (ht : T ∈ Ioo 0 1) : HasDerivAt a (-2 / lambda T) T :=
  (hasDerivWithinAt_a (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem two_div_lambda_le_four (T : ℝ) : 2 / lambda T ≤ 4 :=
  (div_le_iff₀ (lambda_pos T)).mpr (by linarith only [half_le_lambda T])

theorem lipschitzOnWith_a : LipschitzOnWith 4 a (Icc 0 1) := by
  refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun T => -2 / lambda T) (fun _ ht => hasDerivWithinAt_a ht) ?_
  intro T _
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos two_pos, abs_of_pos (lambda_pos T)]
  norm_num
  exact two_div_lambda_le_four T

def readingChart (q : Triple) : Triple := (a q.1, q.2.1, r q.2.2)

def readingChartInv (X : Triple) : Triple :=
  (z (tan (π / 4 - X.1 / 2)), X.2.1, z X.2.2)

theorem readingChart_mapsTo_centeredBox : MapsTo readingChart Q centeredBox :=
  fun _ hq => ⟨a_mem hq.1, hq.2.1, r_mem hq.2.2⟩

theorem lipschitzOnWith_readingChart : LipschitzOnWith 4 readingChart Q := by
  refine LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => ?_
  have ha := lipschitzOnWith_a.dist_le_mul _ hq.1 _ hq'.1
  have hs : dist q.2 q'.2 ≤ dist q q' := le_max_right _ _
  have hk : dist q.2.1 q'.2.1 ≤ dist q q' := (le_max_left _ _).trans hs
  have hz : dist q.2.2 q'.2.2 ≤ dist q q' := (le_max_right _ _).trans hs
  rw [readingChart, readingChart, Prod.dist_eq, Prod.dist_eq]
  refine max_le (ha.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
    (max_le (hk.trans (le_mul_of_one_le_left dist_nonneg (by norm_num))) ?_)
  rw [Real.dist_eq, abs_r_sub_r, ← Real.dist_eq]
  exact mul_le_mul (by norm_num) hz dist_nonneg (by positivity)

theorem readingChart_leftInvOn : LeftInvOn readingChartInv readingChart Q := by
  intro q hq
  have he : π / 4 - a q.1 / 2 = arctan (r q.1) := by rw [a_eq_arctan hq.1]; ring
  simp only [readingChartInv, readingChart, he, tan_arctan, z_r]

theorem readingChart_bijOn : BijOn readingChart Q centeredBox := by
  refine ⟨readingChart_mapsTo_centeredBox, readingChart_leftInvOn.injOn, ?_⟩
  have ha := intermediate_value_Icc' zero_le_one lipschitzOnWith_a.continuousOn
  rw [a_one, a_zero] at ha
  rintro ⟨A, k, R⟩ hX
  obtain ⟨T, ht, he⟩ := ha hX.1
  exact ⟨(T, k, z R), ⟨ht, hX.2.1, z_mem (abs_le.mpr hX.2.2)⟩,
    by simp only [readingChart, he, r_z]⟩

theorem differentiableOn_readingChartInv :
    DifferentiableOn ℝ readingChartInv centeredBox := by
  intro X hX
  have hu : π / 4 - X.1 / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    constructor <;> linarith only [hX.1.1, hX.1.2, pi_pos]
  have ht : DifferentiableAt ℝ (fun Y : Triple => tan (π / 4 - Y.1 / 2)) X :=
    (differentiableAt_tan_of_mem_Ioo hu).comp
      (f := fun Y : Triple => π / 4 - Y.1 / 2) X (by fun_prop)
  apply DifferentiableAt.differentiableWithinAt
  unfold readingChartInv z
  fun_prop

theorem quasiMeasurePreserving_readingChart :
    QuasiMeasurePreserving readingChart (volume.restrict Q) (volume.restrict centeredBox) := by
  have := volume_triple_isAddHaarMeasure
  have hm : AEMeasurable readingChart (volume.restrict Q) :=
    lipschitzOnWith_readingChart.continuousOn.aemeasurable measurableSet_Q
  refine ⟨hm, Measure.AbsolutelyContinuous.mk ?_⟩
  intro S hS hnull
  rw [Measure.restrict_apply hS] at hnull
  rw [Measure.map_apply_of_aemeasurable hm hS, Measure.restrict_apply' measurableSet_Q,
    ← readingChart_leftInvOn.image_image' (inter_subset_right (s := readingChart ⁻¹' S)),
    image_preimage_inter, readingChart_bijOn.image_eq]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (differentiableOn_readingChartInv.mono inter_subset_right) hnull

theorem Feasible.ae_repairedH_tests_readingChart {l : Level} {R : Rounding l} {F : Nodal l}
    {V : ℝ} (hF : Feasible R F V) :
    ∀ᵐ q ∂volume.restrict Q,
      let J := jetAt (repairedH F V) (readingChart q)
      HasJet (repairedH F V) (a q.1) q.2.1 (r q.2.2) J ∧
        CenteredTests (V + 3 * l.ε) (ell q.1) (-cosPhi q.1) q.2.1 (r q.2.2) J ∧
        |J.d₁| ≤ l.B + 2 + 22 * l.μ / l.s + 10 * l.s ∧ |J.d₁| ≤ 2 * l.B := by
  filter_upwards [ae_restrict_mem measurableSet_Q,
    quasiMeasurePreserving_readingChart.ae hF.ae_repairedH_tests] with q hq h
  rw [← sin_a hq.1, ← cos_a hq.1]
  exact h

end DelaunayDirect.WeakPrice.Repair
