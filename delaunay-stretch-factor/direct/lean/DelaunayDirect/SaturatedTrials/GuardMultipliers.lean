import DelaunayDirect.SaturatedTrials.GuardOptimality

namespace DelaunayDirect.SaturatedTrials

noncomputable section

variable {m : ℕ} {P : Pattern m}

namespace Rates

variable (r s : Rates m) (a b : ℝ)

def combine : Rates m where
  start := a • r.start + b • s.start
  finish := a • r.finish + b • s.finish
  p := a • r.p + b • s.p
  initialDir := a * r.initialDir + b * s.initialDir

theorem combine_A (f : Fin (m + 1)) :
    (r.combine s a b).A f = a * r.A f + b * s.A f := by
  cases f using Fin.cases <;> simp [combine]

theorem combine_B (f : Fin (m + 1)) :
    (r.combine s a b).B f = a * r.B f + b * s.B f := by
  cases f using Fin.lastCases <;> simp [combine]

theorem combine_p (f : Fin (m + 1)) :
    (r.combine s a b).p f = a * r.p f + b * s.p f := rfl

end Rates

namespace Pattern

variable (P : Pattern m)

theorem extendFree_combine (δ η : P.FreeTrial → ℝ) (a b : ℝ) (i : Fin (m + 2)) :
    P.extendFree (a • δ + b • η) i = a * P.extendFree δ i + b * P.extendFree η i := by
  cases i using Fin.cases with
  | zero => simp [extendFree]
  | succ f =>
    cases f using Fin.lastCases with
    | last => simp [extendFree]
    | cast j =>
      simp only [extendFree, withApices_trial]
      split <;> simp

theorem guardChange_combine (r s : Rates m) (δ η : P.FreeTrial → ℝ) (a b : ℝ) :
    P.guardChange (r.combine s a b) (a • δ + b • η) =
      a • P.guardChange r δ + b • P.guardChange s η := by
  refine Prod.ext (funext fun j => ?_) (Prod.ext rfl (Prod.ext (funext fun f => ?_) rfl))
  · simp only [guardChange, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, activeGuardRate, Rates.combine_A, Rates.combine_B, Rates.combine_p]
    split <;> ring
  · change P.residualRate (r.combine s a b) (P.extendFree (a • δ + b • η)) f =
      a * P.residualRate r (P.extendFree δ) f + b * P.residualRate s (P.extendFree η) f
    simp only [residualRate, extendFree_combine, Rates.combine_A, Rates.combine_B, Rates.combine_p]
    ring

theorem faceDifferential_combine (v : ℝ) (r s : Rates m) (a b : ℝ) (f : Fin (m + 1)) :
    P.faceDifferential v (r.combine s a b) f =
      a * P.faceDifferential v r f + b * P.faceDifferential v s f := by
  simp only [faceDifferential_eq, Rates.combine_A, Rates.combine_B, Rates.combine_p]
  ring

namespace Strict

variable {P} (hp : P.Strict)
include hp

theorem rates_combine (u w : GuardChange P) (a b : ℝ) :
    (a • u + b • w).rates = u.rates.combine w.rates a b := by
  have he := P.guardChange_combine u.rates w.rates u.2.2.2.1 w.2.2.2.1 a b
  rw [hp.guardChange_rates, hp.guardChange_rates] at he
  rw [← he, hp.rates_guardChange]

theorem differential_combine (v : ℝ) (u w : GuardChange P) (a b : ℝ) :
    (a • u + b • w).differential v = a * u.differential v + b * w.differential v := by
  simp only [GuardChange.differential, hp.rates_combine, faceDifferential_combine,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => by ring

def differentialLinear (hp : P.Strict) (v : ℝ) : GuardChange P →ₗ[ℝ] ℝ where
  toFun u := u.differential v
  map_add' u w := by simpa using hp.differential_combine v u w 1 1
  map_smul' a u := by simpa using hp.differential_combine v u u a 0

theorem differentialLinear_apply (v : ℝ) (u : GuardChange P) :
    hp.differentialLinear v u = u.differential v := rfl

end Strict

end Pattern

namespace GuardChange

variable (u : GuardChange P)

def freePart : GuardChange P :=
  u - (∑ f, u.d f • residualUnit P f) - ∑ f with P.Tight f, u.slot f • slotUnit P f

theorem freePart_d : u.freePart.d = 0 := by
  funext f
  simp [freePart, d, residualUnit, slotUnit, Prod.fst_sum, Prod.snd_sum,
    Finset.sum_apply, Pi.single_apply, mul_ite]

theorem freePart_fixesGuards : u.freePart.FixesGuards := by
  intro f hf
  cases f using Fin.cases with
  | zero => simp [slot]
  | succ j =>
    simp [freePart, slot, residualUnit, slotUnit, Prod.fst_sum, Finset.sum_apply, mul_ite]
    rw [ite_eq_left hf, sub_self]

end GuardChange

open GuardChange

namespace Pattern

def Y (P : Pattern m) (v : ℝ) (f : Fin (m + 1)) :=
  -(residualUnit P f).differential v / (P f).w

def ρ (P : Pattern m) (v : ℝ) (f : Fin (m + 1)) :=
  if P.Tight f then -(slotUnit P f).differential v / (P f).w else 0

theorem ρ_of_slack (v : ℝ) {f : Fin (m + 1)} (hs : ¬P.Tight f) : P.ρ v f = 0 :=
  ite_eq_right hs

namespace Strict

variable (hp : P.Strict)
include hp

theorem weight_mul_Y (v : ℝ) (f : Fin (m + 1)) :
    (P f).w * P.Y v f = -(residualUnit P f).differential v :=
  mul_div_cancel₀ _ (hp.weight_pos f).ne'

theorem weight_mul_ρ (v : ℝ) {f : Fin (m + 1)} (ht : P.Tight f) :
    (P f).w * P.ρ v f = -(slotUnit P f).differential v := by
  rw [ρ, ite_eq_left ht, mul_div_cancel₀ _ (hp.weight_pos f).ne']

theorem freePart_differential (v : ℝ) (u : GuardChange P) :
    u.freePart.differential v = u.differential v +
      (∑ f, (P f).w * P.Y v f * u.d f) +
      ∑ f with P.Tight f, (P f).w * P.ρ v f * u.slot f := by
  rw [← hp.differentialLinear_apply v u.freePart]
  simp only [freePart, map_sub, map_sum, map_smul, smul_eq_mul]
  simp only [hp.differentialLinear_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (congrArg (u.differential v + ·) ?_) ?_
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [hp.weight_mul_Y, neg_mul, mul_comm]
  · refine Finset.sum_congr rfl fun f hf => ?_
    rw [hp.weight_mul_ρ v (Finset.mem_filter.mp hf).2, neg_mul, mul_comm]

end Strict

end Pattern

namespace Attainment

variable {k : ℕ} {V v : ℝ} {P : Pattern (k - 1)} {W : DirectModel.PhysWord}
  (h : Attainment V k v P W)
include h

theorem abs_Y_le (f : Fin (k - 1 + 1)) : |P.Y v f| ≤ 1 := by
  have hw := h.strict.weight_pos f
  rw [Pattern.Y, abs_div, abs_neg, abs_of_pos hw, div_le_one hw]
  exact h.residual_partial f

theorem ρ_nonneg (f : Fin (k - 1 + 1)) : 0 ≤ P.ρ v f := by
  unfold Pattern.ρ
  split
  · rename_i ht
    exact div_nonneg (neg_nonneg.mpr (h.guard_partial ht)) (h.strict.weight_pos f).le
  · exact le_rfl

theorem guard_differential (u : GuardChange P) :
    u.differential v + (∑ f, (P f).w * P.Y v f * u.d f) +
      (∑ f with P.Tight f, (P f).w * P.ρ v f * u.slot f) = 0 := by
  rw [← h.strict.freePart_differential]
  exact h.free_differential u.freePart_fixesGuards u.freePart_d

theorem weighted_differential (r : Rates (k - 1)) (δ : P.FreeTrial → ℝ) :
    (∑ f, (P f).w * P.faceDifferential v r f) +
      (∑ f, (P f).w * P.Y v f * P.residualRate r (P.extendFree δ) f) +
      (∑ f with P.Tight f, (P f).w * P.ρ v f * P.activeGuardRate r f) = 0 := by
  have he := h.guard_differential (P.guardChange r δ)
  rw [GuardChange.differential, h.strict.rates_guardChange] at he
  refine Eq.trans ?_ he
  congr 1
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [h.strict.guardChange_slot, ite_eq_left (Finset.mem_filter.mp hf).2]

theorem sum_stationarity (r : Rates (k - 1)) (δ : P.FreeTrial → ℝ) :
    (∑ f, (P f).w * (P.faceDifferential v r f +
      P.Y v f * P.residualRate r (P.extendFree δ) f + P.ρ v f * P.activeGuardRate r f)) = 0 := by
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]
  refine Eq.trans ?_ (h.weighted_differential r δ)
  congr 1
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro f hf hn
  have hs : ¬P.Tight f := fun ht => hn (Finset.mem_filter.mpr ⟨hf, ht⟩)
  rw [Pattern.ρ_of_slack v hs, mul_zero, zero_mul]

end Attainment

end

end DelaunayDirect.SaturatedTrials
