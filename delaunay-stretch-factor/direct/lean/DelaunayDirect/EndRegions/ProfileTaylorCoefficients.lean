import DelaunayDirect.EndRegions.ProfilePicard
import DelaunayDirect.EndRegions.ProfileTaylorSeries

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set
open scoped ContDiff

variable {c r p : ℝ} {V P : ℝ → ℝ} {J : Set ℝ} {N : ℕ}

def profileTimeH (c : ℝ) (x : (ℝ × ℝ) × ℝ) :=
  profileH x.1.2 (c * cos x.1.1) (c * sin x.1.1) x.2

def profileTimeHp (c : ℝ) (x : (ℝ × ℝ) × ℝ) :=
  profileHp x.1.2 (c * cos x.1.1) (c * sin x.1.1) x.2

private lemma profileTime_smooth (c r v : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (profileTimeH c) ((r, v), p) ∧
    ContDiffAt ℝ ∞ (profileTimeHp c) ((r, v), p) := by
  have h₀ := hp.1.ne'
  have h₁ := (profile_denom_pos hp).ne'
  unfold profileTimeH profileTimeHp profileH profileHp
  constructor <;> fun_prop (disch := simp [h₀, h₁])

lemma profileTimeHp_partial (c r v : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (d : ℝ) :
    fderiv ℝ (profileTimeHp c) ((r, v), p) ((0, 0), d) =
      profileHpp v (c * sin r) p * d := by
  have h := ((profileTime_smooth c r v hp).2.differentiableAt (by simp)).hasFDerivAt
  have hd : fderiv ℝ (profileTimeHp c) ((r, v), p) ((0, 0), 1) = profileHpp v (c * sin r) p :=
    (h.comp_hasDerivAt p ((hasDerivAt_const p (r, v)).prodMk (hasDerivAt_id' p))).unique
      (profileHp_hasDerivAt v (c * cos r) (c * sin r) hp)
  rw [show ((0, 0), d) = d • (((0, 0), 1) : (ℝ × ℝ) × ℝ) by simp [Prod.smul_mk],
    map_smul, hd, smul_eq_mul, mul_comm]

private lemma coeff_congr {f g : ℝ → ℝ} (he : EqOn f g J) (hr : r ∈ J) (k : ℕ) :
    profileCoeff J r f k = profileCoeff J r g k := by
  rw [profileCoeff, profileCoeff, taylorCoeffWithin, taylorCoeffWithin,
    iteratedDerivWithin_congr he hr]

theorem profile_state_coeff (hJ : UniqueDiffOn ℝ J) (hr : r ∈ J)
    (hV : ContDiffWithinAt ℝ ∞ V J r) (hP : ContDiffWithinAt ℝ ∞ P J r)
    (hp : P r ∈ Ioo (0 : ℝ) 1)
    (he : EqOn (derivWithin V J) (fun x => profileTimeH c ((x, V x), P x)) J) (k : ℕ) :
    profileCoeff J r V (k + 1) = profileSeriesCoeff (profileTimeH c) r
      (profileCoeff J r V) (profileCoeff J r P) k k / (k + 1 : ℝ) := by
  rw [profileCoeff_succ, coeff_congr he hr]
  have h := profileCoeff_sub_series hJ hr hV hP (profileTime_smooth c r (V r) hp).1
    (Nat.le_succ k)
  rw [ite_eq_left le_rfl, show (((0, 0), 0) : (ℝ × ℝ) × ℝ) = 0 by rfl, map_zero] at h
  rw [sub_eq_zero.mp h]

theorem profile_stationary_coeff (hJ : UniqueDiffOn ℝ J) (hr : r ∈ J)
    (hV : ContDiffWithinAt ℝ ∞ V J r) (hP : ContDiffWithinAt ℝ ∞ P J r)
    (hp : P r ∈ Ioo (0 : ℝ) 1) (c : ℝ) (k : ℕ) :
    profileCoeff J r (fun x => profileTimeHp c ((x, V x), P x)) (k + 1) =
      profileSeriesCoeff (profileTimeHp c) r (profileCoeff J r V) (profileCoeff J r P)
        (k + 1) k + profileHpp (V r) (c * sin r) (P r) * profileCoeff J r P (k + 1) := by
  have h := profileCoeff_sub_series (n := k) hJ hr hV hP (profileTime_smooth c r (V r) hp).2
    le_rfl
  rw [ite_eq_right (Nat.not_succ_le_self k), profileTimeHp_partial c r (V r) hp] at h
  exact sub_eq_iff_eq_add'.mp h

structure IsProfileTaylor (c r : ℝ) (v p : ℕ → ℝ) (N : ℕ) : Prop where
  curvature : 0 < profileHpp (v 0) (c * sin r) (p 0)
  state : ∀ k < N, v (k + 1) = profileSeriesCoeff (profileTimeH c) r v p k k / (k + 1 : ℝ)
  coord : ∀ k, k + 1 < N → p (k + 1) =
    -profileSeriesCoeff (profileTimeHp c) r v p (k + 1) k / profileHpp (v 0) (c * sin r) (p 0)

theorem IsProfileTaylor.unique {v p w q : ℕ → ℝ}
    (h : IsProfileTaylor c r v p N) (h' : IsProfileTaylor c r w q N)
    (hv : v 0 = w 0) (hp : p 0 = q 0) :
    (∀ i ≤ N, v i = w i) ∧ (∀ i < N, p i = q i) := by
  have step (i : ℕ) (hi : i ≤ N) : v i = w i ∧ (i < N → p i = q i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => exact ⟨hv, fun _ => hp⟩
      | succ k =>
        have prev (j : ℕ) (hj : j ≤ k) : v j = w j ∧ p j = q j := by
          have hj' := (Nat.lt_succ_of_le hj).trans_le hi
          have hprev := ih j (Nat.lt_succ_of_le hj) hj'.le
          exact ⟨hprev.1, hprev.2 hj'⟩
        have hV (j : ℕ) (hj : j ≤ k) := (prev j hj).1
        have hP (j : ℕ) (hj : j ≤ k) := (prev j hj).2
        have he : v (k + 1) = w (k + 1) := by
          rw [h.state k hi, h'.state k hi, profileSeriesCoeff_congr _ _ hV hP]
        refine ⟨he, fun hk => ?_⟩
        have hV' (j : ℕ) (hj : j ≤ k + 1) : v j = w j := by
          rcases hj.eq_or_lt with rfl | hj'
          · exact he
          exact hV j (Nat.le_of_lt_succ hj')
        rw [h.coord k hk, h'.coord k hk, profileSeriesCoeff_congr _ _ hV' hP, hv, hp]
  exact ⟨fun i hi => (step i hi).1, fun i hi => (step i hi.le).2 hi⟩

theorem profile_solution_taylor (hJ : UniqueDiffOn ℝ J)
    (hode : IsIntegralCurveOn V (odeRHS c) J) (hv : ∀ x ∈ J, 0 < V x)
    (hb : ∀ x ∈ J, 1 < c * sin x) :
    let P := fun x => odeP c x (V x)
    ContDiffOn ℝ ∞ V J ∧ ContDiffOn ℝ ∞ P J ∧
    ∀ r ∈ J, ∀ N, IsProfileTaylor c r (profileCoeff J r V) (profileCoeff J r P) N := by
  intro P
  have hV := profile_contDiffOn_of_ode (V := V) (fun x hx => ⟨hv x hx, hode x hx⟩) hJ hb
  have hP : ContDiffOn ℝ ∞ P J := by
    intro x hx
    exact (odeP_contDiffAt (hv x hx) (hb x hx)).comp_contDiffWithinAt
      (f := fun y => (c, y, V y)) x
      (contDiffWithinAt_const.prodMk (contDiffWithinAt_id.prodMk (hV x hx)))
  have he : EqOn (derivWithin V J) (fun x => profileTimeH c ((x, V x), P x)) J :=
    fun x hx => ((hode x hx).derivWithin (hJ x hx)).trans (odeRHS_eq_profileH (hv x hx) (hb x hx))
  have hz : EqOn (fun x => profileTimeHp c ((x, V x), P x)) (fun _ => 0) J :=
    fun x hx => profileP_stationary (c * cos x) (hv x hx) (hb x hx)
  refine ⟨hV, hP, fun r hr N => ?_⟩
  have hp : P r ∈ Ioo (0 : ℝ) 1 := odeP_mem (hv r hr) (hb r hr)
  have hd := profileHpp_pos (hv r hr) (hb r hr) hp
  refine ⟨by simpa using hd, fun k _ => profile_state_coeff hJ hr (hV r hr) (hP r hr) hp he k,
    fun k _ => ?_⟩
  have h := profile_stationary_coeff hJ hr (hV r hr) (hP r hr) hp c k
  have he₀ : profileCoeff J r (fun _ => 0) (k + 1) = 0 := by
    simp [profileCoeff, taylorCoeffWithin]
  rw [coeff_congr hz hr, he₀] at h
  rw [profileCoeff_zero, profileCoeff_zero, eq_div_iff hd.ne', mul_comm]
  exact eq_neg_of_add_eq_zero_right h.symm

end DelaunayDirect.EndRegions
