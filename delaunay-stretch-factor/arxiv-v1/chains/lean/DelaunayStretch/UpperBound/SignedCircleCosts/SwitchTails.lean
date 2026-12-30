module

public import DelaunayStretch.UpperBound.SignedCircleCosts.Switches
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Order
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Finset
open scoped Classical

variable {n : ℕ} {A : DiskChain n} {c : Fin (n + 2)} {i : Fin (n + 1)}

theorem strictAntiOn_right_widths
    (hd : ∀ i : Fin (n + 1), c < i.castSucc → A.h i.succ < A.h i.castSucc) :
    StrictAntiOn A.h (Set.Ioi c) := by
  apply strictAntiOn_of_succ_lt Set.ordConnected_Ioi
  intro k hk hc _
  obtain ⟨i, rfl⟩ := k.eq_castSucc_of_ne_last (by simpa using! hk)
  rw [Fin.orderSucc_castSucc]
  exact hd i hc

theorem strictMonoOn_left_widths
    (hd : ∀ i : Fin (n + 1), i.succ < c → A.h i.castSucc < A.h i.succ) :
    StrictMonoOn A.h (Set.Iio c) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Iio
  intro k hk _ hc
  obtain ⟨i, rfl⟩ := k.eq_castSucc_of_ne_last (by simpa using! hk)
  rw [Fin.orderSucc_castSucc] at hc ⊢
  exact hd i hc

end DelaunayStretch.SignedCircleCosts
