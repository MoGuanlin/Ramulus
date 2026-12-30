module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.AverageValue
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.StepGeometry

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set Core

variable {b n j : ℕ} {y σ t k z V : ℝ}

namespace Core

def tailVertex : Vertex n ↪ Vertex (n + 1) where
  toFun := Sum.elim (fun a => if a then .inr 0 else .inl false) (fun i => .inr i.succ)
  inj' := by
    rintro (a | i) (c | l)
    · cases a <;> cases c <;> simp
    · cases a <;> simp [(Fin.succ_ne_zero l).symm]
    · cases c <;> simp
    · simp

def prependLabel (x : ℝ) (f : Vertex n → ℝ) : Vertex (n + 1) → ℝ :=
  Sum.elim (fun a => if a then x else f (.inl false))
    (Fin.cons (f (.inl true)) fun i => f (.inr i))

theorem prependLabel_tailVertex (x : ℝ) (f : Vertex n → ℝ) (v : Vertex n) :
    prependLabel x f (tailVertex v) = f v := by
  rcases v with a | i
  · cases a <;> rfl
  · rfl

end Core

namespace ForwardStep

variable (S : ForwardStep b y σ t k z) (hj : j < stepLimit b)
variable (r : Continuation b j (Φ y σ t k z).1 (Φ y σ t k z).2.1 (Φ y σ t k z).2.2.2)

def prependCore : Core b (r.n + 1) where
  hb := S.hb
  hn := Nat.succ_le_of_lt (r.steps.trans_lt hj)
  move := Fin.cons true r.core.move
  t := Fin.cons t r.core.t
  L := Fin.cons (exp σ) r.core.L
  ht := Fin.cases S.angle_mem r.core.ht
  hL := Fin.cases S.length_mem r.core.hL
  length_step := by
    intro i
    cases i using Fin.cases with
    | zero => exact r.initial.trans (S.exp_Φ.trans S.outgoing_eq.symm)
    | succ i => exact r.core.length_step i
  hinge := by
    intro i l e
    cases l using Fin.cases with
    | zero => exact (Fin.succ_ne_zero i e).elim
    | succ l =>
      have he : i = l.castSucc := Fin.succ_injective _ e
      cases i using Fin.cases with
      | zero => exact (r.first l (congrArg Fin.val he.symm)).trans_eq S.tPlus_spec.2
      | succ i => exact r.core.hinge i l he

theorem endpoint_prepend (i : Fin (r.n + 1)) (a : Bool) :
    (S.prependCore hj r).endpoint i.succ a = tailVertex (r.core.endpoint i a) := by
  induction i using Fin.induction with
  | zero => cases a <;> rfl
  | succ i ih =>
    rw [endpoint_succ, Fin.castSucc_succ, ih, r.core.endpoint_succ,
      show (S.prependCore hj r).move i.succ = r.core.move i from rfl]
    split <;> rfl

theorem prependLabel_mem {f : Vertex r.n → ℝ} (hf : f ∈ r.core.extensions (Φ y σ t k z).2.2.1) :
    prependLabel (exp σ * k) f ∈ (S.prependCore hj r).extensions k := by
  obtain ⟨ha, hu⟩ := (r.core.admissible_iff f).mp hf.1
  refine ⟨((S.prependCore hj r).admissible_iff _).mpr ⟨fun i => ?_, fun i => ?_⟩, hf.2.1, rfl⟩
  · cases i using Fin.cases with
    | zero =>
      change |f (.inl false) - exp σ * k| ≤ exp σ
      rw [hf.2.1, zero_sub, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_le.mpr S.hk)
    | succ i =>
      rw [S.endpoint_prepend hj r, S.endpoint_prepend hj r, prependLabel_tailVertex,
        prependLabel_tailVertex]
      exact ha i
  · cases i using Fin.cases with
    | zero =>
      change |exp σ * k - f (.inl true)| ≤ 1
      rw [hf.2.2, r.initial, S.label_eq, sub_add_cancel_left, abs_neg, abs_one]
    | succ i =>
      rw [moving, Fin.castSucc_succ, S.endpoint_prepend hj r, prependLabel_tailVertex]
      exact hu i

def prepend : Continuation b (j + 1) σ t z where
  n := r.n + 1
  steps := Nat.succ_le_succ r.steps
  budget := hj
  core := S.prependCore hj r
  initial := rfl
  first := by
    intro i hi
    rw [show i = 0 from Fin.ext hi]
    exact le_rfl
  terminal := r.terminal
  frac := Fin.cons ⟨z, S.hz⟩ r.frac
  start := rfl

theorem vertex_prepend : (S.prepend hj r).vertex = tailVertex r.vertex :=
  S.endpoint_prepend hj r (Fin.last r.n) r.terminal

theorem terminal_label_prepend (f : Vertex r.n → ℝ) :
    prependLabel (exp σ * k) f (S.prepend hj r).vertex = f r.vertex := by
  rw [S.vertex_prepend hj r, prependLabel_tailVertex]

theorem length_prepend : (S.prepend hj r).length = firstTravel y σ t z + r.length := by
  have h : (S.prependCore hj r).transit 0 ⟨z, S.hz⟩ (r.frac 0) = firstTravel y σ t z :=
    S.transit_eq rfl rfl rfl r.start
  unfold Continuation.length
  erw [Fin.sum_univ_succ (n := r.n), add_assoc]
  exact congrArg (· + r.length) h

theorem payoff_prepend (V : ℝ) (f : Vertex r.n → ℝ) :
    (S.prepend hj r).payoff V (prependLabel (exp σ * k) f) =
      Aplus σ t * r.payoff V f - V * stepSize σ * firstTravel y σ t z := by
  unfold Continuation.payoff
  rw [S.terminal_label_prepend hj r, S.length_prepend hj r, S.exp_Φ, stepSize, exp_neg]
  have := S.Aplus_pos
  field_simp
  ring

include S hj in
theorem Qj_one_triangle (V : ℝ) :
    Aplus σ t * valueAt (Qj b V j) (Φ y σ t k z) - Qj b V (j + 1) σ t k z ≤
      V * stepSize σ * firstTravel y σ t z := by
  obtain ⟨r, f, hf, he⟩ := (Qj_isGreatest (V := V) S.hb hj.le S.Φ_mem).1
  have h : (S.prepend hj r).payoff V (prependLabel (exp σ * k) f) ≤ Qj b V (j + 1) σ t k z :=
    (Qj_isGreatest S.hb (Nat.succ_le_of_lt hj) S.initial_mem).2
      ⟨S.prepend hj r, _, S.prependLabel_mem hj r hf, rfl⟩
  rw [S.payoff_prepend hj r, he] at h
  exact sub_le_comm.mp h

end ForwardStep

theorem stepMean_mul (b : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    stepMean b (fun j => c * f j) = c * stepMean b f := by
  rw [stepMean, stepMean, ← Finset.mul_sum, mul_div_assoc]

theorem stepMean_shift_sub (b : ℕ) (f : ℕ → ℝ) :
    stepMean b (fun j => f (j + 1)) - stepMean b f =
      (f (stepLimit b) - f 0) / H₀ b := by
  rw [← stepMean_sub, stepMean, Finset.sum_range_sub]

variable (hb : 32 ≤ b) (hV : V ∈ Icc (3 / 2) (8 / 5))
variable (bound : LiftBound b) (scores : CappedScoreBound b V)
include hV bound scores

include hb in
theorem Qj_budget_gap (hp : (σ, t, k, z) ∈ valueBox b) :
    |Qj b V (stepLimit b) σ t k z - Qj b V 0 σ t k z| ≤ 4 := by
  have h {j : ℕ} (hj : j ≤ stepLimit b) : |Qj b V j σ t k z| ≤ 2 :=
    Qj_bound hb hj bound scores hV hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  exact (abs_sub _ _).trans ((add_le_add (h le_rfl) (h (Nat.zero_le _))).trans (by norm_num))

theorem ForwardStep.coreValue_one_triangle (S : ForwardStep b y σ t k z) :
    (stepSize σ)⁻¹ * (Aplus σ t * valueAt (coreValue b V) (Φ y σ t k z) -
      coreValue b V σ t k z) ≤ V * firstTravel y σ t z + 4 * exp σ / H₀ b := by
  let f (j : ℕ) := Qj b V j σ t k z
  let g (j : ℕ) := valueAt (Qj b V j) (Φ y σ t k z)
  have avg : stepMean b (fun j => Aplus σ t * g j - f (j + 1)) ≤
      V * stepSize σ * firstTravel y σ t z :=
    (stepMean_mono fun _ hj => S.Qj_one_triangle hj V).trans_eq (stepMean_const b _)
  rw [stepMean_sub, stepMean_mul] at avg
  have gap : f (stepLimit b) - f 0 ≤ 4 :=
    (le_abs_self _).trans (Qj_budget_gap S.hb hV bound scores S.initial_mem)
  have shift := (stepMean_shift_sub b f).trans_le
    (div_le_div_of_nonneg_right gap (H₀_pos b).le)
  change (stepSize σ)⁻¹ * (Aplus σ t * stepMean b g - stepMean b f) ≤ _
  calc
    _ ≤ (stepSize σ)⁻¹ * (V * stepSize σ * firstTravel y σ t z + 4 / H₀ b) :=
      mul_le_mul_of_nonneg_left (by linarith only [avg, shift]) (inv_pos.mpr S.stepSize_mem.1).le
    _ = _ := by
      rw [stepSize, exp_neg, inv_inv]
      have := H₀_pos b
      field_simp

include hb

theorem coreValue_spec : CoreValueSpec b V (coreValue b V) where
  measurable := measurable_coreValue hb V
  bound := fun {_ _ _ _} => coreValue_bound hb bound scores hV
  mono_t := fun {_ _ _} => coreValue_mono_t hb V
  k_secant := fun {_ _ _ _ _} => coreValue_k_secant hb V
  z_lipschitz := fun {_ _ _ _ _} => coreValue_z_lipschitz hb (by linarith only [hV.1])
  reverse := fun {_ _ _ _} => coreValue_reverse hb V
  endpoints := fun {_ _ _ _} => coreValue_endpoints hb bound scores hV.1
  one_triangle := by
    intro σ t k z y hσ ht hk hz _ hlabel hradius
    have S : ForwardStep b y σ t k z := ⟨hb, hσ, ht, hk, hz, hlabel, hradius⟩
    exact (S.coreValue_one_triangle hV bound scores).trans
      (add_le_add (mul_le_mul_of_nonneg_left S.travel_le (by linarith only [hV.1])) le_rfl)

end DelaunayDirect.WeakPrice.UnitPolygon
