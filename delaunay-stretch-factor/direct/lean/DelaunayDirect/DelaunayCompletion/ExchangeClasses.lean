module

public import DelaunayDirect.DelaunayCompletion.PeriodicSwap

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open CapFamily Real

variable {M : ℕ} {β : ℤ → ℝ} {r u v : ℤ}

namespace Inversion

noncomputable def classDrop (β : ℤ → ℝ) (c : ℕ × ℤ) : ℝ :=
  β c.1 - β ((c.1 : ℤ) + c.2)

theorem classDrop_rep (hM : 0 < M) (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π) (u v : ℤ) :
    classDrop β (rep M (u, v)) = β u - β v := by
  apply drop_eq_of_rep_eq hM turn
  exact rep_of_lt (slotResidue_lt hM u) (v - u)

end Inversion

open Inversion

namespace PeriodicSwap

def moveClass (M : ℕ) (r : ℤ) (c : ℕ × ℤ) : ℕ × ℤ :=
  rep M (move M r c.1, move M r ((c.1 : ℤ) + c.2))

theorem rep_move_congr (hM : 0 < M) (r : ℤ) {i j : ℤ}
    (he : rep M (u, v) = rep M (i, j)) :
    rep M (move M r u, move M r v) = rep M (move M r i, move M r j) := by
  obtain ⟨q, rfl, rfl⟩ := (rep_eq_iff hM).mp he
  rw [move_add_mul, move_add_mul, rep_add_mul]

theorem moveClass_rep (hM : 0 < M) (r u v : ℤ) :
    moveClass M r (rep M (u, v)) = rep M (move M r u, move M r v) := by
  apply rep_move_congr hM r
  exact rep_of_lt (slotResidue_lt hM u) (v - u)

variable (hM : 2 ≤ M)
include hM

theorem moveClass_leftInvOn (r : ℤ) (β : ℤ → ℝ) :
    Set.LeftInvOn (moveClass M r) (moveClass M r) (classes M β) := by
  rintro _ ⟨⟨u, v⟩, _, rfl⟩
  have hp : 0 < M := by omega
  rw [moveClass_rep hp, moveClass_rep hp, involutive hM r u, involutive hM r v]

variable (turn : ∀ k : ℤ, β (k + M) = β k + 2 * π)
include turn

theorem classDrop_moveClass (r : ℤ) (c : ℕ × ℤ) :
    classDrop (exchange M r β) (moveClass M r c) = classDrop β c := by
  rw [moveClass, classDrop_rep (by omega) (exchange_turn turn r),
    exchange_move hM, exchange_move hM]
  rfl

variable (hswap : Inversion β r (r + 1))
include hswap

theorem exchanged_not_mem :
    rep M (r, r + 1) ∉ classes M (exchange M r β) := by
  rw [rep_mem_classes_iff (by omega) (exchange_turn turn r)]
  intro hi
  have h := hi.2
  rw [exchange, Function.comp_apply, Function.comp_apply, move_right hM, move_left] at h
  exact hswap.2.asymm h

theorem inversion_exchange_iff (u v : ℤ) :
    Inversion (exchange M r β) u v ↔
      Inversion β (move M r u) (move M r v) ∧
        rep M (move M r u, move M r v) ≠ rep M (r, r + 1) := by
  have ho (h : move M r u < move M r v) :
      u < v ↔ rep M (move M r u, move M r v) ≠ rep M (r, r + 1) := by
    simpa only [involutive hM r u, involutive hM r v] using order_iff hM r h
  constructor
  · intro hi
    have hne : rep M (u, v) ≠ rep M (r, r + 1) := by
      intro he
      apply exchanged_not_mem hM turn hswap
      rw [← he]
      exact rep_mem_classes M hi
    have hlt := (order_iff hM r hi.1).mpr hne
    exact ⟨⟨hlt, hi.2⟩, (ho hlt).mp hi.1⟩
  · rintro ⟨hi, hne⟩
    exact ⟨(ho hi.1).mpr hne, hi.2⟩

theorem inversion_move_iff (u v : ℤ) :
    Inversion (exchange M r β) (move M r u) (move M r v) ↔
      Inversion β u v ∧ rep M (u, v) ≠ rep M (r, r + 1) := by
  rw [inversion_exchange_iff hM turn hswap, involutive hM r u, involutive hM r v]

theorem classes_bijOn :
    Set.BijOn (moveClass M r) (classes M β \ {rep M (r, r + 1)})
      (classes M (exchange M r β)) := by
  have hp : 0 < M := by omega
  refine Set.InvOn.bijOn (f' := moveClass M r)
    ⟨(moveClass_leftInvOn hM r β).mono Set.sdiff_subset, moveClass_leftInvOn hM r _⟩ ?_ ?_
  · rintro _ ⟨⟨⟨u, v⟩, hi, rfl⟩, hne⟩
    rw [moveClass_rep hp]
    exact rep_mem_classes M ((inversion_move_iff hM turn hswap u v).mpr ⟨hi, hne⟩)
  · rintro _ ⟨⟨u, v⟩, hi, rfl⟩
    rw [moveClass_rep hp]
    obtain ⟨hold, hne⟩ := (inversion_exchange_iff hM turn hswap u v).mp hi
    exact ⟨rep_mem_classes M hold, hne⟩

theorem exchange_count (hfin : (classes M β).Finite) :
    (classes M (exchange M r β)).Finite ∧
      (classes M (exchange M r β)).ncard + 1 = (classes M β).ncard := by
  have bij := classes_bijOn hM turn hswap
  refine ⟨bij.finite_iff_finite.mp hfin.sdiff, ?_⟩
  rw [← bij.ncard_eq]
  exact Set.ncard_sdiff_singleton_add_one (rep_mem_classes M hswap) hfin

theorem exchange_inversion_bounds
    (bound : ∀ i j, Inversion β i j → β i - β j < π / 2)
    (hi : Inversion (exchange M r β) u v) :
    exchange M r β u - exchange M r β v ∈ Set.Ioo 0 (π / 2) :=
  ⟨sub_pos.mpr hi.2, bound _ _ ((inversion_exchange_iff hM turn hswap u v).mp hi).1⟩

end PeriodicSwap

structure SortingInvariant (M : ℕ) (β : ℤ → ℝ) : Prop where
  two_le : 2 ≤ M
  turn : ∀ k : ℤ, β (k + M) = β k + 2 * π
  finite : (classes M β).Finite
  drop_lt : ∀ u v, Inversion β u v → β u - β v < π / 2

theorem CapBoundary.Admissible.initial_sortingInvariant {b : ℕ} {D : CapBoundary b}
    {h : ℝ} {m : ℤ → ℕ} {φ : ℤ → ℝ} (ha : D.Admissible h m φ) :
    SortingInvariant (start m b) (initialArg b m D.α φ) where
  two_le := by
    have hp := ha.step_period_pos
    unfold start at hp ⊢
    omega
  turn := initialArg_turn D.α φ ha.step_period_pos
  finite := ha.initial_inversion_count.1
  drop_lt _ _ hi := (ha.initial_inversion_bounds hi).2.2

open PeriodicSwap

theorem SortingInvariant.step (hs : SortingInvariant M β) (hi : Inversion β r (r + 1)) :
    let β' := exchange M r β
    β r - β (r + 1) ∈ Set.Ioo 0 (π / 2) ∧ SortingInvariant M β' ∧
      (classes M β').ncard + 1 = (classes M β).ncard := by
  obtain ⟨hfin, hcount⟩ := exchange_count hs.two_le hs.turn hi hs.finite
  exact ⟨⟨sub_pos.mpr hi.2, hs.drop_lt _ _ hi⟩,
    ⟨hs.two_le, exchange_turn hs.turn r, hfin,
      fun _ _ hj => (exchange_inversion_bounds hs.two_le hs.turn hi hs.drop_lt hj).2⟩, hcount⟩

end DelaunayDirect.DelaunayCompletion
