module

public import DelaunayStretch.NumericInterface
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration
open scoped Topology

namespace Calibration

theorem hasDerivAt_Q (v : ℝ) : HasDerivAt Q (Qd v) v := by
  have h := ((hasDerivAt_id' v).const_mul 1.23426).add ((hasDerivAt_pow 2 v).const_mul 0.00289)
  have h' := (h.sub ((hasDerivAt_pow 3 v).const_mul 0.08949)).sub
    ((hasDerivAt_pow 4 v).const_mul 0.00161)
  refine (h'.sub ((hasDerivAt_pow 5 v).const_mul 0.05408)).congr_deriv ?_
  norm_num [Qd]
  ring

theorem hasDerivAt_Qd (v : ℝ) : HasDerivAt Qd (Qdd v) v := by
  have h := ((hasDerivAt_id' v).const_mul (2 * 0.00289)).const_add 1.23426
  have h' := (h.sub ((hasDerivAt_pow 2 v).const_mul (3 * 0.08949))).sub
    ((hasDerivAt_pow 3 v).const_mul (4 * 0.00161))
  refine (h'.sub ((hasDerivAt_pow 4 v).const_mul (5 * 0.05408))).congr_deriv ?_
  norm_num [Qdd]
  ring

end Calibration

namespace ODERootData

variable (R : ODERootData)

def analyticPrice (v : ℝ) : ℝ := R.f (R.phaseOf v) - R.U_star * v * sin (R.phaseOf v)

def g (v : ℝ) : ℝ :=
  if v ≤ -0.42 then R.linePrice v else if v ≤ R.b_star then R.polyPrice v else R.analyticPrice v

def IncidentSlope (v m : ℝ) : Prop :=
  (v ∈ Icc (-1) (-0.42) ∧ m = 1.18) ∨
  (v ∈ Icc (-0.42) R.b_star ∧ m = Qd v) ∨
  (v ∈ Icc R.b_star 1 ∧ m = -R.U_star * sin (R.phaseOf v))

theorem hasDerivAt_linePrice (v : ℝ) : HasDerivAt R.linePrice 1.18 v :=
  ((((hasDerivAt_id' v).add_const 0.42).const_mul 1.18).const_add
    (R.a_star + Q (-0.42))).congr_deriv (mul_one _)

theorem hasDerivAt_polyPrice (v : ℝ) : HasDerivAt R.polyPrice (Qd v) v :=
  (hasDerivAt_Q v).const_add R.a_star

theorem linePrice_join : R.linePrice (-0.42) = R.polyPrice (-0.42) := by
  simp [linePrice, polyPrice]

theorem g_eq_linePrice {v : ℝ} (h : v ≤ -0.42) : R.g v = R.linePrice v := ite_eq_left h

theorem g_eq_polyPrice {v : ℝ} (h : v ∈ Icc (-0.42) R.b_star) : R.g v = R.polyPrice v := by
  rcases h.1.eq_or_lt with rfl | hlt
  · exact (R.g_eq_linePrice le_rfl).trans R.linePrice_join
  · rw [g, ite_eq_right hlt.not_ge, ite_eq_left h.2]

theorem hasDerivWithinAt_g_line {v : ℝ} (h : v ∈ Icc (-1 : ℝ) (-0.42)) :
    HasDerivWithinAt R.g 1.18 (Icc (-1) (-0.42)) v :=
  (R.hasDerivAt_linePrice v).hasDerivWithinAt.congr_of_mem (fun _ hw => R.g_eq_linePrice hw.2) h

theorem hasDerivWithinAt_g_poly {v : ℝ} (h : v ∈ Icc (-0.42) R.b_star) :
    HasDerivWithinAt R.g (Qd v) (Icc (-0.42) R.b_star) v :=
  (R.hasDerivAt_polyPrice v).hasDerivWithinAt.congr_of_mem (fun _ => R.g_eq_polyPrice) h

theorem exists_incidentSlope {v : ℝ} (h : v ∈ Icc (-1 : ℝ) 1) :
    ∃ m, R.IncidentSlope v m := by
  rcases Icc_subset_Icc_union_Icc (b := -0.42) h with h₀ | h₁
  · exact ⟨_, Or.inl ⟨h₀, rfl⟩⟩
  rcases Icc_subset_Icc_union_Icc (b := R.b_star) h₁ with h₁ | h₂
  · exact ⟨_, Or.inr (Or.inl ⟨h₁, rfl⟩)⟩
  · exact ⟨_, Or.inr (Or.inr ⟨h₂, rfl⟩)⟩

end ODERootData

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {v θ : ℝ}
include C

theorem Λ_mem_analyticRange (h : θ ∈ pricePhases) : R.Λ θ ∈ R.analyticRange :=
  C.Λ_image ▸ mem_image_of_mem R.Λ h

theorem analyticPrice_Λ (h : θ ∈ pricePhases) :
    R.analyticPrice (R.Λ θ) = R.f θ - R.U_star * R.Λ θ * sin θ := by
  rw [ODERootData.analyticPrice, C.phaseOf_Λ h]

theorem eventually_hasDerivAt_analyticPrice (h : v ∈ R.analyticRange) :
    ∀ᶠ w in 𝓝 v, HasDerivAt R.analyticPrice (-R.U_star * sin (R.phaseOf w)) w := by
  refine (C.eventually_phaseOf h).mono ?_
  rintro w ⟨hθ, heq, hd⟩
  have hf := (C.hasDerivAt_f (interior_subset hθ)).comp w hd
  rw [heq] at hf
  refine (hf.sub (((hasDerivAt_id' w).const_mul R.U_star).mul hd.sin)).congr_deriv ?_
  ring

theorem hasDerivAt_analyticPrice (h : v ∈ R.analyticRange) :
    HasDerivAt R.analyticPrice (-R.U_star * sin (R.phaseOf v)) v :=
  (C.eventually_hasDerivAt_analyticPrice h).self_of_nhds

theorem hasDerivAt_deriv_analyticPrice (h : v ∈ R.analyticRange) :
    HasDerivAt (deriv R.analyticPrice)
      (-R.U_star * cos (R.phaseOf v) / deriv R.Λ (R.phaseOf v)) v := by
  have heq : deriv R.analyticPrice =ᶠ[𝓝 v] fun w => -R.U_star * sin (R.phaseOf w) :=
    (C.eventually_hasDerivAt_analyticPrice h).mono fun _ hw => hw.deriv
  refine (((C.hasDerivAt_phaseOf h).sin.const_mul (-R.U_star)).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [div_eq_mul_inv, mul_assoc]

theorem deriv2_analyticPrice_neg (h : v ∈ R.analyticRange) :
    deriv (deriv R.analyticPrice) v < 0 := by
  have ht := C.phaseOf_mem h
  rw [(C.hasDerivAt_deriv_analyticPrice h).deriv, neg_mul]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (R.normalizer_pos (pricePhases_subset_grid ht)))
    (C.deriv_Λ_pos ht)

theorem strictAntiOn_deriv_analyticPrice : StrictAntiOn (deriv R.analyticPrice) R.analyticRange :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ h => (C.hasDerivAt_deriv_analyticPrice h).continuousAt.continuousWithinAt)
    fun _ h => C.deriv2_analyticPrice_neg (interior_subset h)

theorem deriv_analyticPrice_Λ (h : θ ∈ pricePhases) :
    deriv R.analyticPrice (R.Λ θ) = -R.U_star * sin θ := by
  rw [(C.hasDerivAt_analyticPrice (C.Λ_mem_analyticRange h)).deriv, C.phaseOf_Λ h]

theorem neg_deriv2_analyticPrice_Λ (h : θ ∈ pricePhases) :
    -deriv (deriv R.analyticPrice) (R.Λ θ) =
      R.U_star * cos θ / lamd θ (R.sigma θ) (R.Λ θ) := by
  rw [(C.hasDerivAt_deriv_analyticPrice (C.Λ_mem_analyticRange h)).deriv, C.phaseOf_Λ h,
    (C.hasDerivAt_Λ h).deriv, neg_mul, neg_div, neg_neg]

theorem priced_range {a b : ℝ} (ha : a ∈ pricePhases) (hb : b ∈ pricePhases)
    (h : θ ∈ Icc a b) : R.Λ θ ∈ Icc (R.Λ a) (R.Λ b) ∧
      deriv R.analyticPrice (R.Λ θ) ∈ Icc (-R.U_star * sin b) (-R.U_star * sin a) := by
  have hθ : θ ∈ pricePhases := ⟨ha.1.trans h.1, h.2.trans hb.2⟩
  have him : MapsTo R.Λ pricePhases R.analyticRange := fun _ => C.Λ_mem_analyticRange
  have hv := (C.along (pricePhases_subset_grid ha) (pricePhases_subset_grid hb) h).2
  have hd := C.strictAntiOn_deriv_analyticPrice.antitoneOn
  rw [← C.deriv_analyticPrice_Λ hb, ← C.deriv_analyticPrice_Λ ha]
  exact ⟨hv, hd (him hθ) (him hb) hv.2, hd (him ha) (him hθ) hv.1⟩

theorem join_lt_b_star : -0.42 < R.b_star := by linarith [C.b_star_mem.1]

theorem b_star_lt_one : R.b_star < 1 := by linarith [C.b_star_mem.2]

theorem polyPrice_b_star : R.polyPrice R.b_star = R.analyticPrice R.b_star := by
  rw [ODERootData.polyPrice, ODERootData.a_star, sub_add_cancel]
  exact (C.analyticPrice_Λ (by norm_num [pricePhases] : (-0.81 : ℝ) ∈ pricePhases)).symm

theorem g_eq_analyticPrice (h : R.b_star ≤ v) : R.g v = R.analyticPrice v := by
  rcases h.eq_or_lt with rfl | hlt
  · exact (R.g_eq_polyPrice ⟨C.join_lt_b_star.le, le_rfl⟩).trans C.polyPrice_b_star
  · rw [ODERootData.g, ite_eq_right (C.join_lt_b_star.trans hlt).not_ge, ite_eq_right hlt.not_ge]

theorem g_Λ (h : θ ∈ pricePhases) :
    R.g (R.Λ θ) = R.f θ - R.U_star * R.Λ θ * sin θ :=
  (C.g_eq_analyticPrice (C.Λ_mem_analyticRange h).1).trans (C.analyticPrice_Λ h)

theorem eventuallyEq_g_analyticPrice (h : R.b_star < v) :
    R.g =ᶠ[𝓝 v] R.analyticPrice :=
  (eventually_gt_nhds h).mono fun _ hw => C.g_eq_analyticPrice hw.le

theorem hasDerivAt_g_analytic (h : v ∈ Ioc R.b_star (R.Λ 0.31)) :
    HasDerivAt R.g (-R.U_star * sin (R.phaseOf v)) v :=
  (C.hasDerivAt_analyticPrice (Ioc_subset_Icc_self h)).congr_of_eventuallyEq
    (C.eventuallyEq_g_analyticPrice h.1)

theorem hasDerivAt_deriv_g_analytic (h : v ∈ Ioc R.b_star (R.Λ 0.31)) :
    HasDerivAt (deriv R.g) (-R.U_star * cos (R.phaseOf v) / deriv R.Λ (R.phaseOf v)) v :=
  (C.hasDerivAt_deriv_analyticPrice (Ioc_subset_Icc_self h)).congr_of_eventuallyEq
    (C.eventuallyEq_g_analyticPrice h.1).deriv

theorem hasDerivWithinAt_g_analytic (h : v ∈ Icc R.b_star 1) :
    HasDerivWithinAt R.g (-R.U_star * sin (R.phaseOf v)) (Icc R.b_star 1) v :=
  (C.hasDerivAt_analyticPrice (C.price_subset_analyticRange h)).hasDerivWithinAt.congr_of_mem
    (fun _ hw => C.g_eq_analyticPrice hw.1) h

theorem continuousOn_g : ContinuousOn R.g (Icc (-1) 1) := by
  have h₀ : ContinuousOn R.g (Icc (-1) (-0.42)) :=
    fun _ h => (R.hasDerivWithinAt_g_line h).continuousWithinAt
  have h₁ : ContinuousOn R.g (Icc (-0.42) R.b_star) :=
    fun _ h => (R.hasDerivWithinAt_g_poly h).continuousWithinAt
  have h₂ : ContinuousOn R.g (Icc R.b_star 1) :=
    fun _ h => (C.hasDerivWithinAt_g_analytic h).continuousWithinAt
  have h₀₁ : ContinuousOn R.g (Icc (-1) R.b_star) :=
    (h₀.union_of_isClosed h₁ isClosed_Icc isClosed_Icc).mono Icc_subset_Icc_union_Icc
  exact (h₀₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc).mono Icc_subset_Icc_union_Icc

theorem isCompact_incidentSlope : IsCompact {p : ℝ × ℝ | R.IncidentSlope p.1 p.2} := by
  have hg : {p : ℝ × ℝ | R.IncidentSlope p.1 p.2} =
      graphOn (fun _ => (1.18 : ℝ)) (Icc (-1 : ℝ) (-0.42)) ∪
      (graphOn Qd (Icc (-0.42) R.b_star) ∪
        graphOn (fun x => -R.U_star * sin (R.phaseOf x)) (Icc R.b_star 1)) := by
    ext p
    simp only [mem_ofPred_eq, ODERootData.IncidentSlope, mem_union, mem_graphOn, eq_comm]
  rw [hg]
  have hp : ContinuousOn Qd (Icc (-0.42) R.b_star) :=
    fun x _ => (hasDerivAt_Qd x).continuousAt.continuousWithinAt
  have ha : ContinuousOn (fun x => -R.U_star * sin (R.phaseOf x)) (Icc R.b_star 1) :=
    fun _ h => ((C.hasDerivAt_phaseOf (C.price_subset_analyticRange h)).sin.const_mul
      (-R.U_star)).continuousAt.continuousWithinAt
  exact (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk continuousOn_const)).union
    ((isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hp)).union
      (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk ha)))

end UpperNumericCertificate
end DelaunayStretch
