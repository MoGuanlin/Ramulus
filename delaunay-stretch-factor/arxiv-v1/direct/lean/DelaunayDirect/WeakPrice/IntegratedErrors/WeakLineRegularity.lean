module

public import DelaunayDirect.WeakPrice.IntegratedErrors.WeakAngularEndpoints
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Order.ProjIcc

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

variable {a b t k z V : ℝ} {f g : Params → ℝ}

namespace ReadingLaws

theorem absolutelyContinuousOnInterval_z (hf : ReadingLaws f V)
    (ht : t ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    AbsolutelyContinuousOnInterval (fun z => f (t, k, z)) a b :=
  ((hf.lipschitzOnWith_z ht hk).mono (uIcc_subset_Icc ha hb)).absolutelyContinuousOnInterval

theorem lipschitzOnWith_transverse (hf : ReadingLaws f V) (ht : t ∈ Icc 0 1) :
    LipschitzOnWith (1 + V.toNNReal) (fun q => f (t, q)) transverseBox := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  have hk := (hf.lipschitzOnWith_k ht hp.2).dist_le_mul _ hp.1 _ hq.1
  have hz := (hf.lipschitzOnWith_z ht hq.1).dist_le_mul _ hp.2 _ hq.2
  refine (dist_triangle (f (t, p)) (f (t, q.1, p.2)) (f (t, q))).trans
    ((add_le_add hk hz).trans ?_)
  rw [NNReal.coe_add, add_mul, Prod.dist_eq]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

end ReadingLaws

theorem IsWeakReading.continuousOn_angularExtension (hf : IsWeakReading f V) :
    ContinuousOn (angularExtension f) Q :=
  continuousOn_prod_of_continuousOn_lipschitzOnWith' _ (1 + V.toNNReal)
    (fun _ ht => hf.readingLaws_angularExtension.lipschitzOnWith_transverse ht)
    (fun _ hq => hf.continuousOn_angularExtension_t hq)

theorem lineDeriv_congr {u v : ℝ → ℝ} (h : EqOn u v (Icc a b)) (x : ℝ) :
    lineDeriv u a b x = lineDeriv v a b x := by
  unfold lineDeriv
  split
  · exact (h.mono Ioo_subset_Icc_self).deriv isOpen_Ioo ‹_›
  · rfl

theorem dt_eqOn (h : EqOn f g Q) : EqOn (dt f) (dt g) Q := by
  intro P hP
  apply lineDeriv_congr
  exact fun _ ht => h ⟨ht, hP.2⟩

theorem dk_eqOn (h : EqOn f g Q) : EqOn (dk f) (dk g) Q := by
  intro P hP
  apply lineDeriv_congr
  exact fun _ hk => h ⟨hP.1, hk, hP.2.2⟩

theorem dz_eqOn (h : EqOn f g Q) : EqOn (dz f) (dz g) Q := by
  intro P hP
  apply lineDeriv_congr
  exact fun _ hz => h ⟨hP.1, hP.2.1, hz⟩

theorem Secants.congr {u v : ℝ → ℝ} {lo hi : ℝ} (hu : Secants u a b lo hi)
    (h : EqOn v u (Icc a b)) : Secants v a b lo hi := by
  intro x y hx hy hxy
  rw [h hy, h hx]
  exact hu hx hy hxy

theorem ReadingLaws.congr (hf : ReadingLaws f V) (h : EqOn g f Q) : ReadingLaws g V := by
  refine ⟨hf.price, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k ht hk
    exact (h ⟨ht, hk, left_mem_Icc.mpr zero_le_one⟩).trans (hf.left ht hk)
  · intro t k ht hk
    exact (h ⟨ht, hk, right_mem_Icc.mpr zero_le_one⟩).trans (hf.right ht hk)
  · intro t k z hP
    have hr : (t, -k, 1 - z) ∈ Q :=
      ⟨hP.1, ⟨neg_le_neg hP.2.1.2, neg_le.mp hP.2.1.1⟩, Icc.one_sub_mem hP.2.2⟩
    rw [h hP, h hr, hf.reverse hP]
  · intro t z ht hz
    exact (hf.k_secants ht hz).congr fun _ hk => h ⟨ht, hk, hz⟩
  · intro t k ht hk
    exact (hf.z_secants ht hk).congr fun _ hz => h ⟨ht, hk, hz⟩

theorem IsWeakReading.congr (hf : IsWeakReading f V) (h : EqOn g f Q) :
    IsWeakReading g V := by
  refine ⟨hf.toReadingLaws.congr h, ?_, ?_⟩
  · have hs : EqOn g f angularStrip := h.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
    rw [locallyLipschitzOn_iff_restrict, domRestrict_eq_domRestrict_iff.mpr hs]
    exact hf.locallyLipschitz.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Q, hf.residuals] with P hP hr
    simp only [E, B, M, h hP, dt_eqOn h hP, dk_eqOn h hP, dz_eqOn h hP]
    exact hr

def projectQ (P : Params) : Params :=
  (projIcc 0 1 zero_le_one P.1, projIcc (-1) 1 (by norm_num) P.2.1,
    projIcc 0 1 zero_le_one P.2.2)

theorem projectQ_mem (P : Params) : projectQ P ∈ Q :=
  ⟨(projIcc 0 1 zero_le_one P.1).property, (projIcc (-1) 1 (by norm_num) P.2.1).property,
    (projIcc 0 1 zero_le_one P.2.2).property⟩

theorem projectQ_of_mem {P : Params} (hP : P ∈ Q) : projectQ P = P := by
  simp only [projectQ, projIcc_of_mem _ hP.1, projIcc_of_mem _ hP.2.1, projIcc_of_mem _ hP.2.2]

theorem continuous_projectQ : Continuous projectQ := by
  unfold projectQ
  fun_prop

def recoveryReading (f : Params → ℝ) : Params → ℝ := angularExtension f ∘ projectQ

theorem recoveryReading_eqOn (f : Params → ℝ) : EqOn (recoveryReading f) (angularExtension f) Q :=
  fun _ hP => congrArg (angularExtension f) (projectQ_of_mem hP)

namespace IsWeakReading

theorem continuous_recoveryReading (hf : IsWeakReading f V) : Continuous (recoveryReading f) :=
  hf.continuousOn_angularExtension.comp_continuous continuous_projectQ projectQ_mem

theorem isWeakReading_recoveryReading (hf : IsWeakReading f V) :
    IsWeakReading (recoveryReading f) V :=
  hf.isWeakReading_angularExtension.congr (recoveryReading_eqOn f)

theorem line_partial_bounds (hf : IsWeakReading f V) {P : Params} (hP : P ∈ Q) :
    w P.1 * dt f P ∈ Icc 0 8 ∧ dk f P ∈ Icc 0 1 ∧ |dz f P| ≤ 2 :=
  ⟨hf.weighted_dt_mem hP.2 P.1, hf.toReadingLaws.dk_mem hP,
    (hf.toReadingLaws.abs_dz_le hP).trans hf.price.2⟩

theorem angularExtension_eqOn_Q (hf : IsWeakReading f V) (hc : ContinuousOn f Q) :
    EqOn (angularExtension f) f Q := by
  refine EqOn.of_subset_closure (angularExtension_eqOn f) hf.continuousOn_angularExtension hc
    (prod_mono Ioo_subset_Icc_self Subset.rfl) ?_
  rw [angularStrip, closure_prod_eq, closure_Ioo zero_ne_one]
  exact prod_mono Subset.rfl subset_closure

theorem absolutelyContinuousOnInterval_t_of_continuousOn (hf : IsWeakReading f V)
    (hc : ContinuousOn f Q) {q : ℝ × ℝ} (hq : q ∈ transverseBox)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    AbsolutelyContinuousOnInterval (fun t => f (t, q)) a b := by
  refine ((hf.absolutelyContinuousOnInterval_angularExtension_t hq).mono ?_).congr ?_
  · rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hb
  · exact fun _ ht => hf.angularExtension_eqOn_Q hc ⟨uIcc_subset_Icc ha hb ht, hq⟩

end IsWeakReading

end DelaunayDirect.WeakPrice.IntegratedErrors
