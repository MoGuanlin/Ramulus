import DelaunayDirect.NumericInterface
import DelaunayDirect.SignChanges.TrigBounds

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

def faceBase (C t r p G g : ℝ) : ℝ :=
  -(1 - cos t) * (1 + C * cos (r + t)) + 2 * cos t * p * (G + sin t * g)

def stationBase (A f j G g : ℝ) : ℝ :=
  2 * ((sin A * cos f * j - cos A * sin f) * G - sin A * sin f * (1 - j) * g)

def rawDerivative (C r t B B' : ℝ) : ℝ :=
  2 * cos t * (B - sin t * B') - (1 - cos t) * (1 + C * cos (r + t))

theorem contact_eq (C T t v' : ℝ) :
    faceBase C t T 1 0 (C * sin T + v') =
      rawDerivative C T (π - t) (C * cos T - 1) v' := by
  unfold faceBase rawDerivative
  rw [cos_pi_sub, sin_pi_sub, show T + (π - t) = T - t + π by ring,
    cos_add_pi, cos_sub, cos_add]
  ring

theorem rawDerivative_nonneg {C r B β τ : ℝ}
    (hβ : ∀ j ∈ Ioo 0 P_pi2, odeObj C r B β ≤ odeObj C r B j)
    (hτ : τ ∈ Ioo 0 P_pi2) : 0 ≤ rawDerivative C r τ B (odeRHS C r B) := by
  have hle : odeRHS C r B ≤ odeObj C r B τ := by
    refine csInf_le ⟨odeObj C r B β, ?_⟩ ⟨τ, hτ, rfl⟩
    rintro _ ⟨j, hj, rfl⟩
    exact hβ j hj
  have hs : 0 < sin τ := sin_pos_of_pos_of_lt_pi hτ.1 (by
    unfold P_pi2 at hτ
    linarith [hτ.1, hτ.2])
  have hc : 0 < cos τ := cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, pi_pos], hτ.2⟩
  calc
    0 ≤ 2 * cos τ * sin τ * (odeObj C r B τ - odeRHS C r B) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hle)
    _ = rawDerivative C r τ B (odeRHS C r B) := by
      unfold odeObj rawDerivative
      rw [← sin_mul_tan_half hτ]
      field_simp
      ring

theorem contact_nonneg {C T t β : ℝ}
    (ht : t ∈ Icc (2066 / 1000 : ℝ) (2079 / 1000))
    (hβ : ∀ j ∈ Ioo 0 P_pi2, odeObj C T (C * cos T - 1) β ≤ odeObj C T (C * cos T - 1) j) :
    0 ≤ faceBase C t T 1 0 (C * sin T + odeRHS C T (C * cos T - 1)) := by
  rw [contact_eq]
  apply rawDerivative_nonneg hβ
  unfold P_pi2
  exact ⟨by linarith [pi_gt_three, ht.2], by linarith [pi_lt_four, ht.1]⟩

theorem profile_contact (M : MatchingRootBounds) (P : ProfileBounds M) {t : ℝ}
    (ht : t ∈ Icc (2066 / 1000 : ℝ) (2079 / 1000)) :
    let C := M.C_circ
    let T := r0_of M.a0
    let F := π - T
    let G := G_of C P.V_ext T
    let g := C * sin T + odeRHS C T (P.V_ext T)
    let E := faceBase C t (π - T - (F - T)) (sin T / sin F) G g
    stationBase F T ((1 - cos F) / (1 + cos T)) G g = 0 ∧
      E = faceBase C t T 1 0 (C * sin T + odeRHS C T (C * cos T - 1)) ∧ 0 ≤ E := by
  let T := r0_of M.a0
  have hb : T ∈ domExt M.a0 := ⟨le_rfl, by linarith [M.hr0_bounds.2]⟩
  have hs : 0 < sin T := by
    apply sin_pos_of_pos_of_lt_pi <;> unfold T <;> linarith [M.hr0_bounds.1, M.hr0_bounds.2, pi_gt_three]
  have hc : 1 + cos T ≠ 0 := by nlinarith [sin_sq_add_cos_sq T, sq_pos_of_pos hs]
  have hv := P.hV_ext_reg.1
  have hβ := P.hbeta_ext_min T hb
  have hG : G_of M.C_circ P.V_ext T = 0 := by unfold G_of T; rw [hv]; ring
  dsimp only
  unfold T at *
  rw [hv] at hβ
  rw [hG, hv, cos_pi_sub, sub_neg_eq_add, div_self hc, sin_pi_sub, div_self hs.ne',
    sub_sub_cancel]
  exact ⟨by simp [stationBase], rfl, contact_nonneg ht hβ⟩

end

end DelaunayDirect.SignChanges
