module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ValueProperties

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Set

variable {b n j : ℕ} {σ t k z : ℝ}

namespace Core

variable (C : Core b n)

def reverse : Core b n := { C with move := fun i => !C.move i }

def swapInitial : Vertex n → Vertex n := Sum.map Bool.not id

theorem swapInitial_endpoint (i : Fin (n + 1)) (a : Bool) :
    swapInitial (C.reverse.endpoint i a) = C.endpoint i (!a) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [endpoint_succ, endpoint_succ, show C.reverse.move i = !C.move i from rfl]
    cases a <;> cases C.move i <;> simp [ih] <;> rfl

def reverseLabel (k : ℝ) (f : Vertex n → ℝ) (v : Vertex n) := f (swapInitial v) - C.L 0 * k

theorem reverseLabel_mem {f : Vertex n → ℝ} (hf : f ∈ C.extensions k) :
    C.reverseLabel k f ∈ C.reverse.extensions (-k) := by
  obtain ⟨ha, hu⟩ := (C.admissible_iff f).mp hf.1
  refine ⟨(C.reverse.admissible_iff _).mpr ⟨fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
  · rw [reverseLabel, reverseLabel, sub_sub_sub_cancel_right, swapInitial_endpoint,
      swapInitial_endpoint, abs_sub_comm]
    exact ha i
  · rw [reverseLabel, reverseLabel, sub_sub_sub_cancel_right, moving, swapInitial_endpoint,
      show C.reverse.move i = !C.move i from rfl, Bool.not_not]
    exact hu i
  · change f (.inl true) - C.L 0 * k = 0
    rw [hf.2.2, sub_self]
  · change f (.inl false) - C.L 0 * k = C.L 0 * -k
    rw [hf.2.1, zero_sub, mul_neg]

theorem reverse_fromHeld (i : Fin n) (u : unitInterval) :
    C.reverse.fromHeld i (unitInterval.symm u) = C.fromHeld i u := by
  cases h : C.move i <;> simp [fromHeld, reverse, h]

end Core

namespace Continuation

open Core

variable (r : Continuation b j σ t z)

def reverse : Continuation b j σ t (1 - z) :=
  { r with
    core := r.core.reverse
    terminal := !r.terminal
    frac := fun i => unitInterval.symm (r.frac i)
    start := by rw [unitInterval.coe_symm_eq, r.start] }

theorem length_reverse : r.reverse.length = r.length := by
  have he (a : Bool) : (endpointFraction (!a) : ℝ) = 1 - (endpointFraction a : ℝ) := by
    cases a <;> simp [endpointFraction]
  simp only [length, reverse, transit, reverse_fromHeld, he, unitInterval.coe_symm_eq, dist_sub_left]
  rfl

theorem payoff_reverse (V k : ℝ) (f : Vertex r.n → ℝ) :
    r.payoff V f = k + r.reverse.payoff V (r.core.reverseLabel k f) := by
  have hv : swapInitial r.reverse.vertex = r.vertex := by
    simp only [vertex, reverse, swapInitial_endpoint, Bool.not_not]
  unfold payoff reverseLabel
  erw [length_reverse, hv, r.initial]
  field_simp
  ring

end Continuation

theorem Qj_reverse (hb : 32 ≤ b) (hj : j ≤ stepLimit b) (V : ℝ) (hσ : σ ∈ σRange b)
    (ht : t ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
    Qj b V j σ t k z = k + Qj b V j σ t (-k) (1 - z) := by
  have neg {u : ℝ} (hu : u ∈ Icc (-1) 1) : -u ∈ Icc (-1) 1 :=
    abs_le.mp ((abs_neg u).trans_le (abs_le.mpr hu))
  have one {u v : ℝ} (hu : u ∈ Icc (-1) 1) (hv : v ∈ Icc 0 1) :
      Qj b V j σ t u v ≤ u + Qj b V j σ t (-u) (1 - v) := by
    have hp : (σ, t, u, v) ∈ valueBox b := ⟨hσ, ht, hu, hv⟩
    have hq : (σ, t, -u, 1 - v) ∈ valueBox b := ⟨hσ, ht, neg hu, Icc.one_sub_mem hv⟩
    obtain ⟨r, f, hf, he⟩ := (Qj_isGreatest (V := V) hb hj hp).1
    refine he.symm.trans_le ((r.payoff_reverse V u f).trans_le (add_le_add le_rfl ?_))
    exact (Qj_isGreatest hb hj hq).2 ⟨r.reverse, _, r.core.reverseLabel_mem hf, rfl⟩
  have h := one (neg hk) (Icc.one_sub_mem hz)
  rw [neg_neg, sub_sub_cancel] at h
  exact le_antisymm (one hk hz) (by linarith only [h])

end DelaunayDirect.WeakPrice.UnitPolygon
