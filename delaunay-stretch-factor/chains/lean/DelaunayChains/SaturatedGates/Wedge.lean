module

public import DelaunayChains.DiskChain
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side

variable {n : ℕ} (C : DiskChain n)

theorem rail_eq_zero_iff (i : Fin (n + 1)) (s : Side) :
    C.rail i s = 0 ↔ C.pos (tag i.castSucc s) = C.pos (tag i.succ s) := by
  constructor
  · intro h
    have hd : dist (C.pos (tag i.castSucc s)) (C.pos (tag i.succ s)) ≤ C.rail i s :=
      C.dist_le_weight (.rail i s)
    exact dist_eq_zero.mp (le_antisymm (hd.trans_eq h) dist_nonneg)
  · intro h
    rw [DiskChain.rail, h, sub_self, mul_zero]

theorem rail_pos_iff (i : Fin (n + 1)) (s : Side) :
    0 < C.rail i s ↔ C.pos (tag i.castSucc s) ≠ C.pos (tag i.succ s) := by
  rw [ne_eq, ← rail_eq_zero_iff]
  exact (C.weight_nonneg (.rail i s)).lt_iff_ne.trans ne_comm

def PositivePair (i : Fin (n + 1)) : Prop := ∀ s, 0 < C.rail i s

theorem one_positive_pair (A : DiskChain 0) : PositivePair A 0 := by
  intro s
  rw [rail_pos_iff, Fin.castSucc_zero, tag_zero,
    show (0 : Fin 1).succ = Fin.last 1 from rfl, tag_last]
  exact fun he => A.x_lt.ne (congrArg x he)

theorem gate_height_ne_zero (j : Fin n) (s : Side) : y (C.pos (.gate j s)) ≠ 0 := by
  cases s
  · exact (C.straddle j).1.ne'
  · exact (C.straddle j).2.ne

theorem first_positive_pair : PositivePair C 0 := by
  cases n with
  | zero => exact one_positive_pair C
  | succ n =>
    intro s
    rw [rail_pos_iff, Fin.castSucc_zero, tag_zero,
      show (0 : Fin (n + 2)).succ = (0 : Fin (n + 1)).castSucc.succ from rfl, tag_gate]
    intro he
    exact gate_height_ne_zero C 0 s ((congrArg y he.symm).trans
      ((congrArg y C.start.symm).trans (C.axis 0)))

theorem last_positive_pair : PositivePair C (Fin.last n) := by
  cases n with
  | zero => exact one_positive_pair C
  | succ n =>
    intro s
    rw [rail_pos_iff, Fin.succ_last, tag_last, ← Fin.succ_last, Fin.castSucc_succ, tag_gate]
    intro he
    exact gate_height_ne_zero C (Fin.last n) s ((congrArg y he).trans
      ((congrArg y C.finish.symm).trans (C.axis _)))

def axisCrossing (a b : Pt) : Pt := a + (y a / (y a - y b)) • (b - a)

theorem axisCrossing_eq_of_mem {a b p : Pt} (hab : y b < y a)
    (hp : p ∈ segment ℝ a b) (hy : y p = 0) : axisCrossing a b = p := by
  rw [segment_eq_image'] at hp
  obtain ⟨t, _, rfl⟩ := hp
  change y a + t * (y b - y a) = 0 at hy
  have ht : t = y a / (y a - y b) := by
    apply (eq_div_iff (sub_pos.mpr hab).ne').mpr
    linarith only [hy]
  rw [axisCrossing, ht]

theorem contact_eq_axisCrossing (k : Fin (n + 2)) :
    C.contact k = axisCrossing (C.pos (tag k upper)) (C.pos (tag k lower)) := by
  cases k using Fin.cases with
  | zero => simp [C.start, axisCrossing]
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [C.finish, axisCrossing]
    | cast j =>
      apply Eq.symm
      refine axisCrossing_eq_of_mem ?_ (C.contact_mem_G _) (C.axis _)
      rw [tag_gate, tag_gate]
      exact (C.straddle j).2.trans (C.straddle j).1

theorem contact_eq_of_rails_zero (i : Fin (n + 1))
    (hu : C.rail i upper = 0) (hl : C.rail i lower = 0) :
    C.contact i.castSucc = C.contact i.succ := by
  rw [contact_eq_axisCrossing, contact_eq_axisCrossing,
    (rail_eq_zero_iff C i upper).mp hu, (rail_eq_zero_iff C i lower).mp hl]

theorem no_double_zero (i : Fin (n + 1)) : ¬(C.rail i upper = 0 ∧ C.rail i lower = 0) := by
  rintro ⟨hu, hl⟩
  exact (C.contacts i.castSucc_lt_succ).ne (congrArg x (contact_eq_of_rails_zero C i hu hl))

def opposite : Side → Side
  | upper => lower
  | lower => upper

structure Wedge (i : Fin (n + 1)) (s : Side) : Prop where
  zero : C.rail i s = 0
  pos : 0 < C.rail i (opposite s)

theorem wedge_iff (i : Fin (n + 1)) (s : Side) : Wedge C i s ↔ C.rail i s = 0 := by
  refine ⟨Wedge.zero, fun h => ⟨h, ?_⟩⟩
  refine lt_of_le_of_ne (C.weight_nonneg (.rail i (opposite s))) fun he => no_double_zero C i ?_
  cases s
  · exact ⟨h, he.symm⟩
  · exact ⟨he.symm, h⟩

theorem positive_pair_or_wedge (i : Fin (n + 1)) : PositivePair C i ∨ ∃ s, Wedge C i s := by
  by_cases h : PositivePair C i
  · exact .inl h
  · obtain ⟨s, hs⟩ := not_forall.mp h
    exact .inr ⟨s, (wedge_iff C i s).mpr
      (le_antisymm (le_of_not_gt hs) (C.weight_nonneg (.rail i s)))⟩

variable {C} {i : Fin (n + 1)} {s : Side}

theorem Wedge.internal (h : Wedge C i s) : i ≠ 0 ∧ i ≠ Fin.last n := by
  constructor
  · rintro rfl
    exact (first_positive_pair C s).ne' h.zero
  · rintro rfl
    exact (last_positive_pair C s).ne' h.zero

theorem Wedge.apex_eq (h : Wedge C i s) :
    C.pos (tag i.castSucc s) = C.pos (tag i.succ s) :=
  (rail_eq_zero_iff C i s).mp h.zero

theorem gate_endpoints_ne (C : DiskChain n) (k : Fin (n + 2))
    (h₀ : k ≠ 0) (h₁ : k ≠ Fin.last (n + 1)) (s : Side) :
    C.pos (tag k s) ≠ C.pos (tag k (opposite s)) := by
  cases k using Fin.cases with
  | zero => exact (h₀ rfl).elim
  | succ k =>
    cases k using Fin.lastCases with
    | last => exact (h₁ (Fin.succ_last _)).elim
    | cast j =>
      have h := dist_pos.mp (C.g_pos j)
      cases s
      · exact h
      · exact h.symm

theorem Wedge.noncollinear (h : Wedge C i s) :
    ¬Collinear ℝ ({C.pos (tag i.castSucc s), C.pos (tag i.castSucc (opposite s)),
      C.pos (tag i.succ (opposite s))} : Set Pt) := by
  have hc : EuclideanGeometry.Cospherical (C.disk i).circle :=
    ⟨(C.disk i).center, (C.disk i).radius, fun p hp => ((C.disk i).mem_circle p).mp hp⟩
  have ⟨h₀, h₁⟩ := h.internal
  apply affineIndependent_iff_not_collinear_set.mp
  refine hc.affineIndependent_of_mem_of_ne (C.entrance_on i s) (C.entrance_on i (opposite s))
    (C.exit_on i (opposite s))
    (gate_endpoints_ne C _ (Fin.castSucc_ne_zero_iff.mpr h₀) i.castSucc_ne_last s) ?_
    ((rail_pos_iff C i _).mp h.pos)
  rw [h.apex_eq]
  exact gate_endpoints_ne C _ i.succ_ne_zero (i.succ_ne_last_iff.mpr h₁) s

end DelaunayChains.SaturatedGates
