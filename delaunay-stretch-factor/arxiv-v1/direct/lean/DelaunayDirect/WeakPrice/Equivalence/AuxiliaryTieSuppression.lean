module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTiedEdges

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Real Set

inductive TieSuppression :
    {n : ℕ} → AuxiliaryDevelopment n → {m : ℕ} → AuxiliaryTest m → Type
  | refl {n : ℕ} (T : AuxiliaryTest n) : TieSuppression T.toAuxiliaryDevelopment T
  | merge {n : ℕ} {D : AuxiliaryDevelopment (n + 1)} {m : ℕ} {T : AuxiliaryTest m}
      (j : Fin (n + 1)) (h : D.exitAngle j + D.entryAngle j = π)
      (rest : TieSuppression (D.tiedDevelopment j h) T) : TieSuppression D T

variable {n m : ℕ} {D : AuxiliaryDevelopment n} {T : AuxiliaryTest m}

namespace TieSuppression

variable (s : TieSuppression D T)

def hinge : Fin m ↪o Fin n := by
  induction s with
  | refl => exact OrderEmbedding.id _
  | merge j _ _ ih => exact ih.comp (Fin.succAboveOrderEmb j)

include s

theorem le : m ≤ n := by
  simpa only [ncard_range_of_injective s.hinge.injective, Nat.card_fin] using
    ncard_le_card (range s.hinge)

theorem eq_iff_strictlyLegal : m = n ↔ D.StrictlyLegal := by
  induction s with
  | refl T => exact iff_of_true rfl T.strictlyLegal
  | merge j h q _ =>
    exact iff_of_false (Nat.lt_succ_of_le q.le).ne (fun hs => (hs j).ne h)

theorem lower_total : T.boundary.L = D.boundary.L := by
  induction s with
  | refl => rfl
  | @merge _ E _ _ j h _ ih => exact ih.trans (E.tiedDevelopment_L j h)

def vertex : T.boundary.Vertex ≃o D.boundary.Vertex := by
  induction s with
  | refl => exact OrderIso.refl _
  | @merge _ E _ _ j h _ ih => exact ih.trans (E.tiedBoundary j h)

@[simp] theorem vertex_source : s.vertex T.boundary.source = D.boundary.source :=
  Fin.ext (Fin.coe_orderIso_apply s.vertex _)

@[simp] theorem vertex_target : s.vertex T.boundary.target = D.boundary.target :=
  Fin.ext ((Fin.coe_orderIso_apply s.vertex _).trans s.lower_total)

theorem d_H_le (x y : T.boundary.Vertex) :
    D.boundary.d_H D.develop (s.vertex x) (s.vertex y) ≤ T.boundary.d_H T.develop x y := by
  induction s with
  | refl => exact le_rfl
  | @merge _ E _ _ j h q ih =>
    exact (E.d_H_le_tiedDevelopment j h (q.vertex x) (q.vertex y)).trans (ih x y)

theorem terminalDistance_le : D.boundary.terminalDistance D.develop ≤ T.distance := by
  simpa only [AuxiliaryTest.distance, BoundaryLists.terminalDistance, s.vertex_source,
    s.vertex_target] using s.d_H_le T.boundary.source T.boundary.target

theorem charge_add_le (M : ℕ) :
    T.boundary.charge M + 4 * M * (n - m) ≤ D.boundary.charge M := by
  induction s with
  | refl => simp
  | @merge _ E _ _ j h q ih =>
    rw [Nat.succ_sub q.le, Nat.mul_succ, ← add_assoc]
    exact (Nat.add_le_add_right ih _).trans (E.charge_tiedDevelopment_add_le j h M)

theorem charge_le (M : ℕ) : T.boundary.charge M ≤ D.boundary.charge M :=
  (Nat.le_add_right _ _).trans (s.charge_add_le M)

end TieSuppression

def suppressStrict (D : AuxiliaryDevelopment n) (h : D.StrictlyLegal) :
    TieSuppression D ⟨D, h⟩ := .refl ⟨D, h⟩

def suppressSingleton (D : AuxiliaryDevelopment 0) :
    TieSuppression D (.singleton D) := .refl (.singleton D)

theorem exists_tieSuppression (D : AuxiliaryDevelopment n)
    (h : ∀ i, D.exitAngle i + D.entryAngle i ≤ π) :
    ∃ m ≤ n, ∃ T : AuxiliaryTest m, Nonempty (TieSuppression D T) := by
  induction n with
  | zero => exact ⟨0, le_rfl, .singleton D, ⟨D.suppressSingleton⟩⟩
  | succ n ih =>
    by_cases hs : D.StrictlyLegal
    · exact ⟨_, le_rfl, ⟨D, hs⟩, ⟨D.suppressStrict hs⟩⟩
    obtain ⟨j, hj⟩ := not_forall.mp hs
    have he := le_antisymm (h j) (le_of_not_gt hj)
    obtain ⟨m, hm, T, ⟨q⟩⟩ := ih _ ((D.tiedDevelopment_legal_iff j he).mpr h)
    exact ⟨m, hm.trans (Nat.le_succ _), T, ⟨.merge j he q⟩⟩

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
