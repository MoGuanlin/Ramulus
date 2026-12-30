module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.VertexComparison

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set

variable {b n j : ℕ} {σ t k z V : ℝ}

namespace Core

variable (C : Core b n)

def extensions (k : ℝ) : Set (Vertex n → ℝ) :=
  {f | C.Admissible f ∧ f (.inl false) = 0 ∧ f (.inl true) = C.L 0 * k}

theorem abs_label_le {f : Vertex n → ℝ} (hf : f ∈ C.extensions k) (v : Vertex n) :
    |f v| ≤ R b ^ 5 + n := by
  obtain ⟨ha, hu⟩ := (C.admissible_iff f).mp hf.1
  have h (i : Fin (n + 1)) (a : Bool) :
      |f (C.endpoint i a)| ≤ R b ^ 5 + i.val := by
    induction i using Fin.induction with
    | zero =>
      simp only [endpoint_zero, Fin.val_zero, Nat.cast_zero, add_zero]
      cases a
      · rw [hf.2.1, abs_zero]
        exact pow_nonneg (R_pos b).le _
      · simpa only [endpoint_zero, hf.2.1, zero_sub, abs_neg] using (ha 0).trans (C.hL 0).2
    | succ i ih =>
      rw [endpoint_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
      split
      · subst a
        have htri := abs_sub_le (f (.inr i)) (f (C.moving i)) 0
        rw [sub_zero, sub_zero, abs_sub_comm, add_comm] at htri
        exact htri.trans (add_le_add ih (hu i))
      · exact le_add_of_le_of_nonneg ih zero_le_one
  obtain ⟨i, a, rfl⟩ : ∃ i a, C.endpoint i a = v := by
    cases v with
    | inl a => exact ⟨0, a, rfl⟩
    | inr i => exact ⟨i.succ, C.move i, C.endpoint_move i⟩
  exact (h i a).trans (add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)))

def endpointFraction (a : Bool) : unitInterval := if a then 1 else 0

@[simp] theorem mark_endpointFraction (i : Fin (n + 1)) (a : Bool) :
    C.mark i (endpointFraction a) = .inl (C.endpoint i a) := by
  cases a <;> simp [endpointFraction]

end Core

structure Continuation (b j : ℕ) (σ t z : ℝ) where
  n : ℕ
  steps : n ≤ j
  budget : j ≤ stepLimit b
  core : Core b n
  initial : core.L 0 = exp σ
  first : ∀ i : Fin n, i.val = 0 → φ (core.t i) ≤ φ t
  terminal : Bool
  frac : Fin (n + 1) → unitInterval
  start : (frac 0 : ℝ) = z

namespace Continuation

open Core

variable (r : Continuation b j σ t z)

def vertex : Vertex r.n := r.core.endpoint (Fin.last r.n) r.terminal

def length : ℝ :=
  (∑ i : Fin r.n, r.core.transit i (r.frac i.castSucc) (r.frac i.succ)) +
    dist (r.frac (Fin.last r.n) : ℝ) (endpointFraction r.terminal : ℝ) * r.core.L (Fin.last r.n)

theorem travel :
    r.core.faces.Travel (r.core.mark 0 (r.frac 0)) (.inl r.vertex) r.length := by
  have last := r.core.travel_along (Fin.last r.n) (r.frac (Fin.last r.n))
    (endpointFraction r.terminal)
  rw [mark_endpointFraction] at last
  exact (r.core.travel_transits r.frac).join last id

theorem length_nonneg : 0 ≤ r.length := Faces.travel_nonneg r.travel

def payoff (V : ℝ) (f : Vertex r.n → ℝ) : ℝ := (f r.vertex - V * r.length) / exp σ

def score (V k : ℝ) : ℝ := r.payoff V (r.core.maxLabel k)

theorem payoff_le_score (hk : k ∈ Icc (-1) 1) {f : Vertex r.n → ℝ}
    (hf : f ∈ r.core.extensions k) : r.payoff V f ≤ r.score V k :=
  div_le_div_of_nonneg_right
    (sub_le_sub ((r.core.maxLabel_isGreatest hk).2 hf r.vertex) le_rfl) (exp_pos σ).le

def stop (hb : 32 ≤ b) (hj : j ≤ stepLimit b) (hσ : σ ∈ σRange b)
    (t : ℝ) (hz : z ∈ Icc 0 1) (a : Bool) : Continuation b j σ t z where
  n := 0
  steps := Nat.zero_le _
  budget := hj
  core := Core.stop hb (mem_σRange_iff.mp hσ)
  initial := rfl
  first := fun i => i.elim0
  terminal := a
  frac := fun _ => ⟨z, hz⟩
  start := rfl

theorem score_stop (hb : 32 ≤ b) (hj : j ≤ stepLimit b) (hσ : σ ∈ σRange b)
    (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) (a : Bool) :
    (stop hb hj hσ t hz a).score V k =
      (if a then k else 0) - V * dist z (endpointFraction a : ℝ) := by
  let C := Core.stop hb (mem_σRange_iff.mp hσ)
  have h := (C.maxLabel_isGreatest hk).1
  have he : C.maxLabel k (.inl a) = exp σ * (if a then k else 0) := by
    cases a
    · simpa using h.2.1
    · exact h.2.2
  have hl : (stop hb hj hσ t hz a).length = dist z (endpointFraction a : ℝ) * exp σ := by
    simp [length, stop, Core.stop, Finset.sum_of_isEmpty]
  rw [score, payoff, hl]
  change (C.maxLabel k (.inl a) - _) / _ = _
  rw [he, div_eq_iff (exp_pos σ).ne']
  ring

end Continuation

def feasibleScores (b : ℕ) (V : ℝ) (j : ℕ) (p : State) : Set ℝ :=
  {u | ∃ (r : Continuation b j p.1 p.2.1 p.2.2.2) (f : Core.Vertex r.n → ℝ),
    f ∈ r.core.extensions p.2.2.1 ∧ r.payoff V f = u}

def Qj (b : ℕ) (V : ℝ) (j : ℕ) (σ t k z : ℝ) : ℝ :=
  sSup (feasibleScores b V j (σ, t, k, z))

theorem Continuation.score_mem (r : Continuation b j σ t z) (hk : k ∈ Icc (-1) 1) :
    r.score V k ∈ feasibleScores b V j (σ, t, k, z) :=
  ⟨r, _, (r.core.maxLabel_isGreatest hk).1, rfl⟩

theorem feasibleScores_nonempty (hb : 32 ≤ b) (hj : j ≤ stepLimit b)
    {p : State} (hp : p ∈ valueBox b) : (feasibleScores b V j p).Nonempty :=
  ⟨_, (Continuation.stop hb hj hp.1 p.2.1 hp.2.2.2 false).score_mem hp.2.2.1⟩

theorem feasibleScores_bddAbove (b j : ℕ) (p : State) (hV : 0 ≤ V) :
    BddAbove (feasibleScores b V j p) := by
  refine ⟨(R b ^ 5 + j) / exp p.1, ?_⟩
  rintro _ ⟨r, f, hf, rfl⟩
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  exact (sub_le_self _ (mul_nonneg hV r.length_nonneg)).trans
    (((le_abs_self _).trans (r.core.abs_label_le hf r.vertex)).trans
      (add_le_add le_rfl (Nat.cast_le.mpr r.steps)))

theorem Continuation.payoff_le_Qj (r : Continuation b j σ t z) (hV : 0 ≤ V)
    {f : Core.Vertex r.n → ℝ} (hf : f ∈ r.core.extensions k) :
    r.payoff V f ≤ Qj b V j σ t k z :=
  le_csSup (feasibleScores_bddAbove b j (σ, t, k, z) hV) ⟨r, f, hf, rfl⟩

theorem Continuation.score_le_Qj (r : Continuation b j σ t z) (hV : 0 ≤ V)
    (hk : k ∈ Icc (-1) 1) : r.score V k ≤ Qj b V j σ t k z :=
  r.payoff_le_Qj hV (r.core.maxLabel_isGreatest hk).1

end DelaunayDirect.WeakPrice.UnitPolygon
