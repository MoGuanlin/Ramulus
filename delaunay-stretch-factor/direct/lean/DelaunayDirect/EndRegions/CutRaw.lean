import DelaunayDirect.EndRegions.CutImmediate
import DelaunayDirect.EndRegions.ImmediateSlopes

noncomputable section
namespace DelaunayDirect.EndRegions.Cut

open DirectModel Real Set SignedTable

variable {M : MatchingRootBounds} {u φ z : ℝ}

def angle (u : ℝ) := e (P_pi2 - u)
def projected (u : ℝ) := u + angle u

lemma angle_zero (M : MatchingRootBounds) : angle 0 = T M := by
  rw [angle, sub_zero, ← T_add_sin M, e_of_add_sin]

lemma projected_zero (M : MatchingRootBounds) : projected 0 = T M := by
  rw [projected, zero_add, angle_zero M]

lemma angle_bounds (hu : u ∈ Icc 0 (F M - T M)) : angle u ∈ Ioc 0 (T M) := by
  have hp : 0 < P_pi2 - u := by
    linarith only [hu.2, width M, T_add_sin M, sin_lt (T_pos M)]
  exact ⟨e_zero.ge.trans_lt (e_strictMono hp),
    (e_strictMono.monotone (sub_le_sub_left hu.1 P_pi2)).trans_eq (angle_zero M)⟩

lemma angle_mem (hu : u ∈ Icc 0 (F M - T M)) : angle u ∈ Ioc 0 bCap :=
  Ioc_subset_Ioc_right (T_bounds M).2.le (angle_bounds hu)

lemma angle_deriv (hu : u ∈ Icc 0 (F M - T M)) :
    HasDerivAt angle (-(1 / (1 + cos (angle u)))) u := by
  have ha := angle_mem hu
  have hq : P_pi2 - u ∈ Icc 0 (bCap + sin bCap) :=
    ⟨e_strictMono.le_iff_le.mp (e_zero.le.trans ha.1.le),
      e_strictMono.le_iff_le.mp (ha.2.trans_eq (e_of_add_sin bCap).symm)⟩
  exact ((e_hasDerivAt hq).comp u ((hasDerivAt_id' u).const_sub P_pi2)).congr_deriv
    (mul_neg_one _)

lemma projected_deriv (hu : u ∈ Icc 0 (F M - T M)) :
    HasDerivAt projected (cos (angle u) / (1 + cos (angle u))) u := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (angle_mem hu))
  apply ((hasDerivAt_id' u).fun_add (angle_deriv hu)).congr_deriv
  field_simp
  ring

lemma projected_strictMonoOn (M : MatchingRootBounds) :
    StrictMonoOn projected (Icc 0 (F M - T M)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hu => (projected_deriv hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (angle_mem (interior_subset hu)))
  rw [(projected_deriv (interior_subset hu)).deriv]
  positivity

lemma projected_mem (hu : u ∈ Icc 0 (F M - T M)) : projected u ∈ Icc (T M) (F M) := by
  have h₀ := left_mem_Icc.mpr (sub_nonneg.mpr (cuts M).2.1.le)
  refine ⟨(projected_zero M).ge.trans ((projected_strictMonoOn M).monotoneOn h₀ hu hu.1), ?_⟩
  exact (add_le_add le_rfl (angle_bounds hu).2).trans (le_sub_iff_add_le.mp hu.2)

variable (P : ProfileBounds M)

def raw (u : ℝ) := rawSupport M (G P) u (u + 2 * T M) P_pi2

lemma raw_eval (hα : φ + z * sin (T M) = P_pi2) :
    raw P (φ - T M) = convertReward M φ z (T M) (w P φ z (T M)) := by
  rw [raw, show φ - T M + 2 * T M = φ + T M by ring, ← hα,
    rawSupport_eval M (G P) φ z (T_mem_cap M), w]

lemma raw_zero : raw P 0 = 0 := by
  change P_pi2 + 0 - P_pi2 - M.C_circ * sin 0 + 2 * sin (angle 0) * G P (projected 0) = 0
  rw [projected_zero M, G_left P le_rfl, sin_zero]
  ring

def rawSlope (u : ℝ) :=
  1 - M.C_circ * cos u + 2 * sin (angle u) * G' P (projected u) -
    2 * m P (projected u) (angle u)

theorem raw_deriv (hu : u ∈ Icc 0 (F M - T M)) :
    HasDerivWithinAt (raw P) (rawSlope P u) (Icc 0 (F M - T M)) u := by
  have hg := (G_hasDerivWithinAt P (projected_mem hu)).comp u
    (projected_deriv hu).hasDerivWithinAt (fun _ hx => projected_mem hx)
  have hb := (((hasDerivAt_id' u).const_add P_pi2).sub_const P_pi2).fun_sub
    ((hasDerivAt_sin u).const_mul M.C_circ)
  have hs := ((angle_deriv hu).sin.const_mul 2).hasDerivWithinAt.mul hg
  apply (hb.hasDerivWithinAt.add hs).congr_deriv
  rw [rawSlope, m, Gslope_middle P (projected_mem hu), massWith]
  simp only [Function.comp_apply]
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self (angle_mem hu))
  field_simp
  ring

lemma rawSlope_nonpos (hu : u ∈ Icc 0 (F M - T M)) : rawSlope P u ≤ 0 := by
  have h := raw_u_nonpos P (projected_mem hu) (angle_mem hu)
  rwa [show projected u - angle u = u from add_sub_cancel_right _ _] at h

theorem raw_antitone : AntitoneOn (raw P) (Icc 0 (F M - T M)) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun _ h => (raw_deriv P h).continuousWithinAt)
    (fun _ h => (raw_deriv P (interior_subset h)).mono interior_subset)
    (fun _ h => rawSlope_nonpos P (interior_subset h))

end DelaunayDirect.EndRegions.Cut
