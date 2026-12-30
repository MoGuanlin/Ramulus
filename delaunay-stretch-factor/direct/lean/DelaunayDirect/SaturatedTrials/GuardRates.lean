import DelaunayDirect.SaturatedTrials.GuardCoordinates
import DelaunayDirect.SaturatedTrials.VariationRates

namespace DelaunayDirect.SaturatedTrials

open Real GuardInverse FaceData

noncomputable section

variable {m : ℕ} {P : Pattern m} {f : Fin (m + 1)}

namespace Pattern

def residualRate (P : Pattern m) (r : Rates m) (δ : Fin (m + 2) → ℝ) (f : Fin (m + 1)) :=
  r.p f + (δ f.succ * sin (P.B f) + P.z f.succ * (cos (P.B f) * r.B f)) -
    (δ f.castSucc * sin (P.A f) + P.z f.castSucc * (cos (P.A f) * r.A f))

def activeGuardRate (P : Pattern m) (r : Rates m) (f : Fin (m + 1)) :=
  r.A f - r.B f - P.ε f * r.p f

def guardChange (P : Pattern m) (r : Rates m) (δ : P.FreeTrial → ℝ) : GuardChange P :=
  (fun j => if P.Tight j.succ then P.activeGuardRate r j.succ else r.A j.succ,
    r.finish, P.residualRate r (P.extendFree δ), δ, r.initialDir)

namespace HasRates

variable {q : ℝ → Variables m} {r : Rates m}

theorem residual (h : P.HasRates q r) (hp : P.Feasible)
    {z : ℝ → Fin (m + 2) → ℝ} {δ : Fin (m + 2) → ℝ} (h₀ : z 0 = P.z)
    (hz : ∀ i, HasDerivAt (fun t => z t i) (δ i) 0) (f : Fin (m + 1)) :
    HasDerivAt (fun t => faceResidual (q t).A (q t).B (q t).p (z t) f)
      (P.residualRate r δ f) 0 := by
  have hb := (hz f.succ).fun_mul (h.sin_B hp f)
  have ha := (hz f.castSucc).fun_mul (h.sin_A hp f)
  simpa only [h₀, h.base, hp.coords_A, hp.coords_B, residualRate, faceResidual] using
    ((h.p f).fun_add hb).fun_sub ha

theorem activeGuard (h : P.HasRates q r) (f : Fin (m + 1)) :
    HasDerivAt (fun t => P.activeGuard (q t) f) (P.activeGuardRate r f) 0 :=
  ((h.A f).fun_sub (h.B f)).fun_sub ((h.p f).const_mul (P.ε f))

end HasRates

end Pattern

namespace GuardChange

variable (u : GuardChange P)

theorem smul_slot (t : ℝ) (f : Fin (m + 1)) : (t • u).slot f = t * u.slot f := by
  cases f using Fin.cases <;> simp [slot]

theorem smul_ΔB (t : ℝ) (f : Fin (m + 1)) : (t • u).ΔB f = t * u.ΔB f := by
  cases f using Fin.lastCases <;> simp [ΔB]

theorem smul_d (t : ℝ) (f : Fin (m + 1)) : (t • u).d f = t * u.d f := rfl

theorem smul_Δz (t : ℝ) (i : Fin (m + 2)) : (t • u).Δz i = t * u.Δz i := by
  cases i using Fin.cases with
  | zero => simp [Δz, Pattern.extendFree]
  | succ f =>
    cases f using Fin.lastCases with
    | last => simp [Δz, Pattern.extendFree]
    | cast j =>
      simp only [Δz, Pattern.extendFree, withApices_trial]
      split <;> simp

theorem hasDerivAt_z (i : Fin (m + 2)) :
    HasDerivAt (fun t : ℝ => (t • u).z i) (u.Δz i) 0 := by
  simp only [z, smul_Δz]
  exact (hasDerivAt_mul_const _).const_add _

def inputRate (f : Fin (m + 1)) : FaceInput :=
  (u.slot f, u.d f, u.ΔB f, u.Δz f.castSucc, u.Δz f.succ)

theorem shared_rate (j : Fin m) :
    (u.inputRate j.castSucc).zOut = (u.inputRate j.succ).zIn := by
  change u.Δz j.castSucc.succ = u.Δz j.succ.castSucc
  rw [Fin.castSucc_succ]

theorem hasDerivAt_input (f : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ => (t • u).input f) (u.inputRate f) 0 := by
  simp only [input, smul_slot, smul_d, smul_ΔB]
  exact (hasDerivAt_mul_const _).prodMk ((hasDerivAt_mul_const _).prodMk
    (((hasDerivAt_mul_const _).const_add _).prodMk
      ((u.hasDerivAt_z f.castSucc).prodMk (u.hasDerivAt_z f.succ))))

def startRate (f : Fin (m + 1)) :=
  if P.Tight f then ((0 : GuardChange P).input f).startRate (P.ε f) (P.A f) (u.inputRate f)
  else u.slot f

def rates : Rates m where
  start j := u.startRate j.succ
  finish := u.2.1
  p f := ((0 : GuardChange P).input f).turnRate (P.A f) (u.inputRate f) (u.startRate f)
  initialDir := u.2.2.2.2

theorem rates_B (f : Fin (m + 1)) : u.rates.B f = u.ΔB f := rfl

theorem turnRate_eq_iff (r : Rates m) (hb : r.B f = u.ΔB f) :
    ((0 : GuardChange P).input f).turnRate (P.A f) (u.inputRate f) (r.A f) = r.p f ↔
      P.residualRate r u.Δz f = u.d f := by
  rw [zero_input, FaceInput.turnRate, ← eq_sub_iff_add_eq, sub_eq_iff_eq_add,
    sub_add_eq_add_sub, eq_comm, Pattern.residualRate, hb]
  rfl

end GuardChange

namespace Pattern.Strict

variable (h : P.Strict) (u : GuardChange P)
include h

theorem rates_A (f : Fin (m + 1)) : u.rates.A f = u.startRate f := by
  cases f using Fin.cases with
  | zero =>
    have hs : ¬P.Tight 0 := h.outer_guards.1.ne
    simp [GuardChange.startRate, hs, GuardChange.slot]
  | succ j => rw [Rates.A_succ]; rfl

theorem rates_A_slack (hs : ¬P.Tight f) : u.rates.A f = u.slot f := by
  rw [h.rates_A, GuardChange.startRate, ite_eq_right hs]

theorem hasDerivAt_guard_A (f : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ => (t • u).A f) (u.startRate f) 0 := by
  by_cases ht : P.Tight f
  · have hb : (((0 : ℝ) • u).input f).AtBase (P.ε f) (P.A f) (P.p f) := by
      rw [zero_smul]
      exact h.guard_base ht
    simpa only [GuardChange.A, GuardChange.startRate, ite_eq_left ht, zero_smul] using
      hb.hasDerivAt_start (u.hasDerivAt_input f)
  · simp only [GuardChange.A, GuardChange.startRate, ite_eq_right ht, GuardChange.smul_slot]
    exact (hasDerivAt_mul_const _).const_add _

theorem hasDerivAt_guard_p (f : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ => (t • u).recover.p f) (u.rates.p f) 0 := by
  simpa only [zero_smul, h.zero_A, GuardChange.recover_p, GuardChange.rates] using
    FaceInput.hasDerivAt_turn (u.hasDerivAt_input f) (h.hasDerivAt_guard_A u f)

theorem hasRates_recover :
    P.HasRates (fun t : ℝ => (t • u).recover) u.rates := by
  refine ⟨?_, ?_, ?_, h.hasDerivAt_guard_p u, ?_⟩
  · rw [zero_smul, h.recover_zero]
  · intro j
    simp only [h.recover_A]
    exact h.hasDerivAt_guard_A u j.succ
  · intro j
    simp only [h.recover_B, GuardChange.input, FaceInput.B, GuardChange.ΔB, Fin.snoc_castSucc]
    exact (hasDerivAt_mul_const _).const_add _
  · exact (hasDerivAt_mul_const _).const_add _

theorem startRate_eq_iff (r : Rates m) (hb : r.B f = u.ΔB f)
    (hd : P.residualRate r u.Δz f = u.d f) :
    u.startRate f = r.A f ↔
      (if P.Tight f then P.activeGuardRate r f else r.A f) = u.slot f := by
  unfold GuardChange.startRate
  split
  · rename_i ht
    rw [(h.guard_base ht).startRate_eq_iff, (u.turnRate_eq_iff r hb).mpr hd,
      activeGuardRate, hb]
    rfl
  · exact eq_comm

theorem residualRate_recover (f : Fin (m + 1)) : P.residualRate u.rates u.Δz f = u.d f := by
  apply (u.turnRate_eq_iff u.rates (u.rates_B f)).mp
  rw [h.rates_A]
  rfl

theorem slot_recover (f : Fin (m + 1)) :
    (if P.Tight f then P.activeGuardRate u.rates f else u.rates.A f) = u.slot f :=
  (h.startRate_eq_iff u u.rates (u.rates_B f) (h.residualRate_recover u f)).mp
    (h.rates_A u f).symm

theorem activeGuardRate_recover (ht : P.Tight f) : P.activeGuardRate u.rates f = u.slot f := by
  simpa only [ite_eq_left ht] using h.slot_recover u f

theorem hasDerivAt_recover_residual (f : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ =>
      let q := (t • u).recover
      faceResidual q.A q.B q.p (t • u).z f) (u.d f) 0 := by
  have h₀ : ((0 : ℝ) • u).z = P.z := by
    rw [zero_smul]
    exact funext (GuardChange.zero_z P)
  exact ((h.hasRates_recover u).residual h.toFeasible (z := fun t => (t • u).z)
    h₀ u.hasDerivAt_z f).congr_deriv (h.residualRate_recover u f)

theorem hasDerivAt_recover_activeGuard (ht : P.Tight f) :
    HasDerivAt (fun t : ℝ => P.activeGuard (t • u).recover f) (u.slot f) 0 :=
  ((h.hasRates_recover u).activeGuard f).congr_deriv (h.activeGuardRate_recover u ht)

theorem guardChange_rates : P.guardChange u.rates u.2.2.2.1 = u := by
  refine Prod.ext (funext fun j => ?_)
    (Prod.ext rfl (Prod.ext (funext (h.residualRate_recover u)) rfl))
  simpa only [guardChange, GuardChange.slot, Fin.cons_succ] using h.slot_recover u j.succ

theorem guardChange_slot (r : Rates m) (δ : P.FreeTrial → ℝ) (f : Fin (m + 1)) :
    (P.guardChange r δ).slot f =
      if P.Tight f then P.activeGuardRate r f else r.A f := by
  cases f using Fin.cases with
  | zero =>
    have hs : ¬P.Tight 0 := h.outer_guards.1.ne
    simp [GuardChange.slot, hs]
  | succ j => rw [GuardChange.slot, Fin.cons_succ]; rfl

theorem rates_guardChange (r : Rates m) (δ : P.FreeTrial → ℝ) :
    (P.guardChange r δ).rates = r := by
  let v := P.guardChange r δ
  have hb (f) : r.B f = v.ΔB f := rfl
  have hd (f) : P.residualRate r v.Δz f = v.d f := rfl
  have ha (f) : v.startRate f = r.A f :=
    (h.startRate_eq_iff v r (hb f) (hd f)).mpr (h.guardChange_slot r δ f).symm
  have hp (f) : v.rates.p f = r.p f := by
    change ((0 : GuardChange P).input f).turnRate (P.A f) (v.inputRate f) (v.startRate f) = _
    rw [ha]
    exact (v.turnRate_eq_iff r (hb f)).mpr (hd f)
  have hs : v.rates.start = r.start := funext fun j => (ha j.succ).trans (r.A_succ j)
  exact congrArg₂ (fun a p => Rates.mk a r.finish p r.initialDir) hs (funext hp)

end Pattern.Strict

end

end DelaunayDirect.SaturatedTrials
