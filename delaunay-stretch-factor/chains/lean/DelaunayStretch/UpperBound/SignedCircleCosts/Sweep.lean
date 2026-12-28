module

public import DelaunayStretch.UpperBound.SignedCircleCosts.Visits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set
open scoped ContDiff InnerProductSpace Topology

variable {O : Disk} {a b φ ψ θ s t : ℝ}

def sweepDir (a φ θ : ℝ) : ℝ := φ + sin a - sin θ

def sweepParam (O : Disk) (a φ θ : ℝ) : ℝ := visitParam O θ (sweepDir a φ θ)

def sweepVisit (O : Disk) (a φ θ : ℝ) : Pt := visit O θ (sweepDir a φ θ)

@[simp] theorem sweepDir_start (a φ : ℝ) : sweepDir a φ a = φ := add_sub_cancel_right _ _

theorem sweepDir_end (hturn : ψ - φ = sin a - sin b) : sweepDir a φ b = ψ := by
  unfold sweepDir
  linarith

theorem abs_sin_sub_sin_lt (hst : s < t) : |sin t - sin s| < t - s := by
  have hp := half_pos (sub_pos.mpr hst)
  have h := abs_sin_lt_abs hp.ne'
  rw [abs_of_pos hp] at h
  rw [sin_sub_sin, abs_mul, abs_mul, abs_two]
  exact (mul_le_of_le_one_right (mul_nonneg zero_le_two (abs_nonneg _))
    (abs_cos_le_one _)).trans_lt (by linarith)

theorem same_sign_turn_lt {e : ℝ} (he : |e| = 1) (hab : a < b)
    (hturn : ψ - φ = e * sin a - e * sin b) : |ψ - φ| < b - a := by
  rw [hturn, ← mul_sub, abs_mul, he, one_mul, abs_sub_comm]
  exact abs_sin_sub_sin_lt hab

theorem same_sign_turn_le {e : ℝ} (he : |e| = 1) (hab : a ≤ b)
    (hturn : ψ - φ = e * sin a - e * sin b) : |ψ - φ| ≤ b - a := by
  rcases hab.lt_or_eq with h | rfl
  · exact (same_sign_turn_lt he h hturn).le
  · simp [hturn]

theorem sweep_turn_lt (a φ : ℝ) (hst : s < t) :
    |sweepDir a φ t - sweepDir a φ s| < t - s := by
  rw [abs_sub_comm, show sweepDir a φ s - sweepDir a φ t = sin t - sin s by
    unfold sweepDir; ring]
  exact abs_sin_sub_sin_lt hst

theorem sweep_gate_between (ha : Gate O a φ) (hb : Gate O b ψ)
    (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2) (hturn : ψ - φ = sin a - sin b)
    (hθ : θ ∈ Ioo a b) : Gate O θ (sweepDir a φ θ) ∧ |sweepDir a φ θ| < π / 2 := by
  have hl := sweep_turn_lt a φ hθ.1
  have hr := sweep_turn_lt a φ hθ.2
  rw [sweepDir_start] at hl
  rw [sweepDir_end hturn] at hr
  exact gate_between ha hb hφ hψ hθ.1 hθ.2 hl.le hr.le (fun _ => hl) (fun _ => hr)

theorem sweep_gates (ha : Gate O a φ) (hb : Gate O b ψ)
    (hφ : |φ| ≤ π / 2) (hψ : |ψ| ≤ π / 2) (hturn : ψ - φ = sin a - sin b) :
    ∀ θ ∈ Icc a b, Gate O θ (sweepDir a φ θ) := by
  rintro θ ⟨hl, hr⟩
  rcases hl.lt_or_eq with hl | rfl
  · rcases hr.lt_or_eq with hr | rfl
    · exact (sweep_gate_between ha hb hφ hψ hturn ⟨hl, hr⟩).1
    · rwa [sweepDir_end hturn]
  · rwa [sweepDir_start]

theorem Gate.straddles (h : Gate O θ φ) (hθ : θ ∈ Ioo 0 π) : Straddles O θ φ := by
  rcases h with ⟨_, hs⟩ | ⟨hp, _, _⟩
  · exact hs
  · exact (hp.elim hθ.1.ne' hθ.2.ne).elim

theorem sweep_straddles (hg : ∀ θ ∈ Icc a b, Gate O θ (sweepDir a φ θ))
    (hθ : θ ∈ Ioo a b) : θ ∈ Ioo 0 π ∧ Straddles O θ (sweepDir a φ θ) := by
  have hab := (hθ.1.trans hθ.2).le
  have hi : θ ∈ Ioo 0 π := ⟨(hg a ⟨le_rfl, hab⟩).angle.1.trans_lt hθ.1,
    hθ.2.trans_le (hg b ⟨hab, le_rfl⟩).angle.2⟩
  exact ⟨hi, (hg θ (Ioo_subset_Icc_self hθ)).straddles hi⟩

theorem Gate.x_visit_eq (h : Gate O θ φ) :
    x (visit O θ φ) = x O.center - (O.radius * cos θ - y O.center * sin φ) / cos φ := by
  have he := chord_projection O θ φ (visitParam O θ φ) φ
  rw [← visit, h.y_visit, sub_self, cos_zero, sin_zero] at he
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, div_eq_iff h.cos_pos.ne']
  linarith only [he]

theorem continuousOn_x_sweepVisit (hg : ∀ θ ∈ Icc a b, Gate O θ (sweepDir a φ θ)) :
    ContinuousOn (fun θ => x (sweepVisit O a φ θ)) (Icc a b) := by
  have hc : Continuous (sweepDir a φ) := continuous_const.sub continuous_sin
  have hf : ContinuousOn (fun θ => x O.center -
      (O.radius * cos θ - y O.center * sin (sweepDir a φ θ)) / cos (sweepDir a φ θ))
      (Icc a b) := by
    refine continuousOn_const.sub (ContinuousOn.div ?_ (continuous_cos.comp hc).continuousOn
      (fun θ hθ => (hg θ hθ).cos_pos.ne'))
    exact ((continuous_const.mul continuous_cos).sub
      (continuous_const.mul (continuous_sin.comp hc))).continuousOn
  exact hf.congr fun θ hθ => (hg θ hθ).x_visit_eq

theorem hasDerivAt_sweepDir (a φ θ : ℝ) : HasDerivAt (sweepDir a φ) (-cos θ) θ :=
  (hasDerivAt_sin θ).const_sub _

theorem neg_cos_mem (hθ : θ ∈ Icc (π / 2) π) : -cos θ ∈ Icc (0 : ℝ) 1 := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (half_pos pi_pos).le hθ.2 hθ.1
  rw [cos_pi_div_two] at hc
  exact ⟨neg_nonneg.mpr hc, neg_le.mpr (neg_one_le_cos θ)⟩

theorem hasDerivAt_halfWidth (O : Disk) (θ : ℝ) :
    HasDerivAt (halfWidth O) (O.radius * cos θ) θ :=
  (hasDerivAt_sin θ).const_mul _

theorem contDiffAt_sweepParam (h : Straddles O θ (sweepDir a φ θ)) :
    ContDiffAt ℝ ω (sweepParam O a φ) θ := by
  have hd : ContDiffAt ℝ ω (sweepDir a φ) θ := contDiffAt_const.sub contDiff_sin.contDiffAt
  exact (((contDiffAt_const.mul contDiff_cos.contDiffAt).mul hd.sin).sub contDiffAt_const).div
    ((contDiffAt_const.mul contDiff_sin.contDiffAt).mul hd.cos) h.den_pos.ne'

def sweepParamSpeed (O : Disk) (a φ θ : ℝ) : ℝ := deriv (sweepParam O a φ) θ / O.radius

theorem hasDerivAt_sweepParam (h : Straddles O θ (sweepDir a φ θ)) :
    HasDerivAt (sweepParam O a φ) (O.radius * sweepParamSpeed O a φ θ) θ := by
  rw [sweepParamSpeed, mul_div_cancel₀ _ O.radius_pos.ne']
  exact ((contDiffAt_sweepParam h).differentiableAt (by simp)).hasDerivAt

def frameVector (ψ u v : ℝ) : Pt :=
  !₂[u * cos ψ - v * sin ψ, u * sin ψ + v * cos ψ]

theorem inner_frameVector (ψ u v p q : ℝ) :
    ⟪frameVector ψ u v, frameVector ψ p q⟫_ℝ = u * p + v * q := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, frameVector]
  linear_combination (u * p + v * q) * sin_sq_add_cos_sq ψ

theorem norm_frameVector_sq (ψ u v : ℝ) :
    ‖frameVector ψ u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_frameVector, sq, sq]

def sweepVelocity (O : Disk) (a φ θ : ℝ) : Pt :=
  let c := -cos θ
  let l := sweepParam O a φ θ
  frameVector (sweepDir a φ θ) (sin θ * (1 - c * l))
    (c ^ 2 - c * l + halfWidth O θ * sweepParamSpeed O a φ θ)

private theorem hasDerivAt_pt {f : ℝ → Pt} {v : Pt}
    (hx : HasDerivAt (fun t => x (f t)) (x v) θ)
    (hy : HasDerivAt (fun t => y (f t)) (y v) θ) : HasDerivAt f v θ := by
  have hd : HasDerivAt (fun t => (f t).ofLp) v.ofLp θ :=
    hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt θ hd

theorem hasDerivAt_sweepVisit (h : Straddles O θ (sweepDir a φ θ)) :
    HasDerivAt (sweepVisit O a φ) (O.radius • sweepVelocity O a φ θ) θ := by
  have hd := hasDerivAt_sweepDir a φ θ
  have hr := (hasDerivAt_cos θ).const_mul O.radius
  have ht := (hasDerivAt_halfWidth O θ).mul (hasDerivAt_sweepParam h)
  apply hasDerivAt_pt
  · refine (((hr.mul hd.cos).const_sub (x O.center)).sub (ht.mul hd.sin)).congr_deriv ?_
    simp [x, sweepVelocity, frameVector, halfWidth]
    ring
  · refine (((hr.mul hd.sin).const_sub (y O.center)).add (ht.mul hd.cos)).congr_deriv ?_
    simp [y, sweepVelocity, frameVector, halfWidth]
    ring

theorem y_sweepVelocity (h : Straddles O θ (sweepDir a φ θ)) :
    y (sweepVelocity O a φ θ) = 0 := by
  have hy : HasDerivAt (fun t => y (sweepVisit O a φ t)) (O.radius * y (sweepVelocity O a φ θ)) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_sweepVisit h)
  have hz : HasDerivAt (fun t => y (sweepVisit O a φ t)) 0 θ := by
    refine (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_
    have hd := (hasDerivAt_halfWidth O θ).mul (hasDerivAt_sweepDir a φ θ).cos
    filter_upwards [hd.continuousAt.eventually_ne h.den_pos.ne'] with t ht
    change halfWidth O t * cos (sweepDir a φ t) ≠ 0 at ht
    rw [sweepVisit, visit, y_chordPoint, mul_right_comm (halfWidth O t), visitParam,
      mul_div_cancel₀ _ ht]
    ring
  exact (mul_eq_zero.mp (hy.unique hz)).resolve_left O.radius_pos.ne'

private theorem frameVector_proj (ψ u v : ℝ) :
    x (frameVector ψ u v) * cos ψ + y (frameVector ψ u v) * sin ψ = u := by
  simp [x, y, frameVector]
  linear_combination u * sin_sq_add_cos_sq ψ

theorem x_sweepVelocity_pos (hθ : θ ∈ Ioo 0 π) (h : Straddles O θ (sweepDir a φ θ)) :
    0 < x (sweepVelocity O a φ θ) := by
  have hp : x (sweepVelocity O a φ θ) * cos (sweepDir a φ θ) +
      y (sweepVelocity O a φ θ) * sin (sweepDir a φ θ) =
        sin θ * (1 - -cos θ * sweepParam O a φ θ) := frameVector_proj _ _ _
  rw [y_sweepVelocity h, zero_mul, add_zero] at hp
  apply pos_of_mul_pos_left _ (h.cos_pos (Ioo_subset_Icc_self hθ)).le
  rw [hp]
  refine mul_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (sub_pos.mpr ((le_abs_self _).trans_lt ?_))
  rw [abs_mul, abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans_lt (abs_lt.mpr h.param_mem)

theorem norm_sweepVelocity (hθ : θ ∈ Ioo 0 π) (h : Straddles O θ (sweepDir a φ θ)) :
    ‖sweepVelocity O a φ θ‖ = x (sweepVelocity O a φ θ) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (x_sweepVelocity_pos hθ h).le).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change x _ ^ 2 + y (sweepVelocity O a φ θ) ^ 2 = _
  rw [y_sweepVelocity h, zero_pow two_ne_zero, add_zero]

theorem hasDerivAt_x_sweepVisit (hθ : θ ∈ Ioo 0 π) (h : Straddles O θ (sweepDir a φ θ)) :
    HasDerivAt (fun t => x (sweepVisit O a φ t)) (O.radius * ‖sweepVelocity O a φ θ‖) θ := by
  rw [norm_sweepVelocity hθ h]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_sweepVisit h)

end DelaunayStretch.SignedCircleCosts
