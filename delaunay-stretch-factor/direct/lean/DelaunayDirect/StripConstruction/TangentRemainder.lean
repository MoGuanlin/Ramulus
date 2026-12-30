import DelaunayDirect.StripConstruction.MidpointSlope
import DelaunayDirect.StripConstruction.PairRemainder

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

namespace GroupProfile

variable (p : GroupProfile) (C : ℝ) (V : ℝ → ℝ)

def pairProfileBound : ℝ :=
  sSup ((fun r => max |p.odeSlopeRate C V r|
    (|V r| + |p.odeSlope C V r| + |1 + C * cos (r + p.β r)|)) '' Icc (82 / 100) p.x_star)

def pairDropConst : ℝ := (2 + p.pairErrorConst) * p.pairProfileBound C V

variable {C V} {a : ℝ}

theorem pairProfile_le (hV : IsRegularODE a C domR V) {r : ℝ}
    (hr : r ∈ Icc (82 / 100) p.x_star) :
    |p.odeSlopeRate C V r| ≤ p.pairProfileBound C V ∧
    |V r| + |p.odeSlope C V r| + |1 + C * cos (r + p.β r)| ≤ p.pairProfileBound C V := by
  have hv : ContinuousOn V domR := fun x hx => (hV.2 x hx).2.continuousWithinAt
  have hq : ContinuousOn (fun x => 1 + C * cos (x + p.β x)) domR :=
    continuousOn_const.add (continuousOn_const.mul
      (continuous_cos.comp_continuousOn' (continuousOn_id.add p.beta_continuousOn)))
  have hc := (p.continuousOn_odeSlopeRate hv C).abs.sup
    ((hv.abs.add (p.continuousOn_odeSlope hv C).abs).add hq.abs)
  have hsub : Icc (82 / 100) p.x_star ⊆ domR :=
    Icc_subset_Icc le_rfl (interior_subset p.x_interior).2
  exact max_le_iff.mp (le_csSup (isCompact_Icc.bddAbove_image (hc.mono hsub))
    (mem_image_of_mem _ hr))

theorem pairProfileBound_nonneg (hV : IsRegularODE a C domR V) :
    0 ≤ p.pairProfileBound C V :=
  (abs_nonneg _).trans (p.pairProfile_le hV
    (right_mem_Icc.mpr (interior_subset p.x_interior).1)).1

theorem pairDropConst_nonneg (hV : IsRegularODE a C domR V) :
    0 ≤ p.pairDropConst C V :=
  mul_nonneg (add_nonneg zero_le_two p.pairErrorConst_pos.le) (p.pairProfileBound_nonneg hV)

end GroupProfile

theorem tangent_error_on_Icc {V f g : ℝ → ℝ} {μ t K z : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K)
    (hV : ∀ x ∈ Icc (μ - t) (μ + t), HasDerivAt V (f x) x)
    (hf : ∀ x ∈ Icc (μ - t) (μ + t), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc (μ - t) (μ + t), |g x| ≤ K)
    (hz : z ∈ Icc (μ - t) (μ + t)) :
    |V z - (V μ + (z - μ) * deriv V μ)| ≤ K * t ^ 2 := by
  let I := Icc (μ - t) (μ + t)
  have hI : Convex ℝ I := convex_Icc _ _
  have hμ : μ ∈ I := ⟨sub_le_self _ ht, le_add_of_nonneg_right ht⟩
  have hdist (x : ℝ) (hx : x ∈ I) : ‖x - μ‖ ≤ t := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hx.1, hx.2]
  have hdiff (x : ℝ) (hx : x ∈ I) : ‖f x - f μ‖ ≤ K * t := by
    have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hf y hy).hasDerivWithinAt)
      (fun y hy => (Real.norm_eq_abs _).trans_le (hg y hy)) hμ hx
    exact h.trans (mul_le_mul_of_nonneg_left (hdist x hx) hK)
  have he (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt
      (fun y => V y - (V μ + (y - μ) * f μ)) (f x - f μ) I x := by
    have ha := (((hasDerivAt_id' x).sub_const μ).mul_const (f μ)).const_add (V μ)
    exact ((hV x hx).fun_sub ha).hasDerivWithinAt.congr_deriv (by rw [one_mul])
  have h := hI.norm_image_sub_le_of_norm_hasDerivWithin_le he hdiff hμ hz
  have h' := h.trans (mul_le_mul_of_nonneg_left (hdist z hz) (mul_nonneg hK ht))
  simpa only [Real.norm_eq_abs, sub_self, zero_mul, add_zero, sub_zero, mul_assoc, sq,
    (hV μ hμ).deriv] using h'

namespace PairSchedule

variable {p : GroupProfile} {n : ℕ} (s : PairSchedule p n)
variable {a C : ℝ} {V : ℝ → ℝ}

theorem pair_interval (i : Fin n) :
    Icc (s.μ i - s.t) (s.μ i + s.t) ⊆ Icc s.start.r p.x_star := by
  rw [μ, add_sub_cancel_right, add_assoc, ← two_mul, ← s.direction_succ]
  exact Icc_subset_Icc (s.direction_mem _).1 (s.direction_mem _).2

theorem tangent_errors (hV : IsRegularODE a C domR V) (hm : p.Minimizes C V) (i : Fin n) :
    let μ := s.μ i
    |V (μ - s.t) - (V μ - s.t * deriv V μ)| ≤ p.pairProfileBound C V * s.t ^ 2 ∧
    |V (μ + s.t) - (V μ + s.t * deriv V μ)| ≤ p.pairProfileBound C V * s.t ^ 2 := by
  have hi := (s.pair_interval i).trans (p.segment_interior s.hr)
  have hc := (s.pair_interval i).trans (Icc_subset_Icc s.hr.1.le le_rfl)
  have h {z : ℝ} (hz : z ∈ Icc (s.μ i - s.t) (s.μ i + s.t)) :=
    tangent_error_on_Icc s.t_pos.le (p.pairProfileBound_nonneg hV)
      (fun _ hx => p.hasDerivAt_of_min hV hm (hi hx))
      (fun _ hx => p.hasDerivAt_odeSlope hV hm (hi hx))
      (fun _ hx => (p.pairProfile_le hV (hc hx)).1) hz
  have hle := (sub_le_self (s.μ i) s.t_pos.le).trans (le_add_of_nonneg_right s.t_pos.le)
  constructor
  · simpa only [sub_sub_cancel_left, neg_mul, ← sub_eq_add_neg] using h (left_mem_Icc.mpr hle)
  · simpa only [add_sub_cancel_left] using h (right_mem_Icc.mpr hle)

theorem drop_le (hV : IsRegularODE a C domR V) (hm : p.Minimizes C V) (i : Fin n) :
    |PairControl.drop C V (s.μ i) (s.q i).v s.t| ≤ p.pairDropConst C V * s.t ^ 2 := by
  have hd := p.hasDerivAt_of_min hV hm (s.midpoint_interior i)
  have hc : PairControl.linearCoeff C V (s.μ i) (s.q i).v = 0 :=
    PairControl.linearCoeff_eq_zero hd
  obtain ⟨hl, hr⟩ := s.tangent_errors hV hm i
  have hb : |V (s.μ i)| + |deriv V (s.μ i)| + |1 + C * cos (s.μ i + (s.q i).v)| ≤
      p.pairProfileBound C V := by
    rw [hd.deriv]
    exact (p.pairProfile_le hV
      ⟨(s.hr.1.trans (s.midpoint_mem i).1).le, (s.midpoint_mem i).2.le⟩).2
  refine (s.drop_le_of_cancel i hc).trans ((add_le_add (add_le_add hl hr)
    (mul_le_mul_of_nonneg_left hb (mul_nonneg p.pairErrorConst_pos.le (sq_nonneg _)))).trans ?_)
  rw [GroupProfile.pairDropConst]
  exact le_of_eq (by ring)

theorem drop_le_mesh (hV : IsRegularODE a C domR V) (hm : p.Minimizes C V) (i : Fin n) :
    |PairControl.drop C V (s.μ i) (s.q i).v s.t| ≤ p.pairDropConst C V / (n : ℝ) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.t_pos.le s.t_lt_one_div.le 2)
    (p.pairDropConst_nonneg hV)
  rw [one_div_pow, mul_one_div] at h
  exact (s.drop_le hV hm i).trans h

theorem drop_le_mesh_ofMatch (M : MatchingRootBounds) (u : PairSchedule (GroupProfile.ofMatch M) n)
    (i : Fin n) :
    let C := M.C_circ
    let V := M.V_fam C
    |PairControl.drop C V (u.μ i) (u.q i).v u.t| ≤
      (GroupProfile.ofMatch M).pairDropConst C V / (n : ℝ) ^ 2 :=
  u.drop_le_mesh M.hmatch.2.1 (GroupProfile.ofMatch_minimizes M) i

end PairSchedule
end DelaunayDirect.StripConstruction
