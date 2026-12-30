module

public import DelaunayDirect.UpperDirect.TerminalCyclicPentagon
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

theorem label_pairing_le_max (a b c f : ℝ) :
    |c - a| + |f - b| ≤ max (|b - a| + |f - c|) (|c - b| + |a - f|) := by
  rcases abs_choice (c - a) with hx | hx <;> rcases abs_choice (f - b) with hy | hy
  · apply le_max_of_le_right
    linarith only [hx, hy, le_abs_self (c - b), neg_le_abs (a - f)]
  · apply le_max_of_le_left
    linarith only [hx, hy, le_abs_self (b - a), neg_le_abs (f - c)]
  · apply le_max_of_le_left
    linarith only [hx, hy, neg_le_abs (b - a), le_abs_self (f - c)]
  · apply le_max_of_le_right
    linarith only [hx, hy, neg_le_abs (c - b), le_abs_self (a - f)]

section Crossing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B C F Z : V}

private theorem dist_lt_via_chord (hac : Sbtw ℝ A Z C) (hb : B ∉ line[ℝ, A, C]) :
    dist A B < dist A Z + dist Z B := by
  refine dist_lt_dist_add_dist_iff.mpr fun h => hb ?_
  rw [← affineSpan_pair_eq_of_right_mem_of_ne hac.wbtw.mem_affineSpan hac.ne_left]
  exact h.right_mem_affineSpan_of_left_ne hac.left_ne

theorem opposite_side_sum_lt_of_crossing (hac : Sbtw ℝ A Z C) (hbf : Sbtw ℝ B Z F)
    (hop : line[ℝ, A, C].SOppSide B F) :
    dist A B + dist C F < dist A C + dist B F := by
  have hf : F ∉ line[ℝ, C, A] := by
    rw [AffineSubspace.affineSpan_pair_comm]
    exact hop.right_notMem
  refine (add_lt_add (dist_lt_via_chord hac hop.left_notMem)
    (dist_lt_via_chord hac.symm hf)).trans_eq ?_
  rw [dist_comm C Z, dist_comm Z B, ← hac.wbtw.dist_add_dist, ← hbf.wbtw.dist_add_dist]
  ac_rfl

end Crossing

namespace Ordered

section Quadrilateral

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ} {ρ : ℝ} {A B C F : Fin (n + 1)}
  (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (ho : OppositeArcs A C B F)
include hθ hρ ho

theorem max_side_sums_lt_diagonal_sum :
    let v t := circleMap c ρ (θ t)
    max (dist (v A) (v B) + dist (v C) (v F)) (dist (v B) (v C) + dist (v F) (v A)) <
      dist (v A) (v C) + dist (v B) (v F) := by
  let v t := circleMap c ρ (θ t)
  obtain ⟨Z, hac, hbf⟩ := hθ.exists_strict_chord_intersection c hρ ho
  refine max_lt (opposite_side_sum_lt_of_crossing hac hbf
    (hθ.sOppSide_of_oppositeArcs c hρ ho)) ?_
  rw [dist_comm (v A) (v C), add_comm (dist (v C) (v A))]
  exact opposite_side_sum_lt_of_crossing hbf hac.symm
    (hθ.sOppSide_of_oppositeArcs c hρ ho.cross.symm)

variable (hab : |h B - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ B)))
  (hbc : |h C - h B| ≤ dist (circleMap c ρ (θ B)) (circleMap c ρ (θ C)))
  (hcf : |h F - h C| ≤ dist (circleMap c ρ (θ C)) (circleMap c ρ (θ F)))
  (hfa : |h A - h F| ≤ dist (circleMap c ρ (θ F)) (circleMap c ρ (θ A)))
include hab hbc hcf hfa

theorem diagonal_label_sum_lt :
    let v t := circleMap c ρ (θ t)
    |h C - h A| + |h F - h B| < dist (v A) (v C) + dist (v B) (v F) := by
  refine (label_pairing_le_max (h A) (h B) (h C) (h F)).trans_lt ?_
  exact (max_le_max (add_le_add hab hcf) (add_le_add hbc hfa)).trans_lt
    (hθ.max_side_sums_lt_diagonal_sum c hρ ho)

theorem strict_diagonal_of_oppositeArcs :
    let v t := circleMap c ρ (θ t)
    |h C - h A| < dist (v A) (v C) ∨ |h F - h B| < dist (v B) (v F) :=
  lt_or_lt_of_add_lt_add (hθ.diagonal_label_sum_lt c hρ ho hab hbc hcf hfa)

end Quadrilateral

variable {θ h : Fin 5 → ℝ} {ρ : ℝ} {i : Fin 5} (hθ : Ordered θ) (c : ℂ)
  (hρ : 0 < ρ) (hh : SideBounds ρ θ h)
include hθ hρ hh

theorem strict_second_diagonal
    (h₂ : |h (i + 2) - h i| ≤ dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 2)))) :
    let v t := circleMap c ρ (θ t)
    |h (i + 3) - h i| < dist (v i) (v (i + 3)) ∨
      |h (i + 4) - h (i + 2)| < dist (v (i + 2)) (v (i + 4)) := by
  have ho : ∀ j : Fin 5, OppositeArcs j (j + 3) (j + 2) (j + 4) := by decide
  have hs := (hθ.sideBounds_iff c hρ h).mp hh
  have h₂₃ := hs (i + 2)
  have h₃₄ := hs (i + 3)
  have h₄₀ := hs (i + 4)
  rw [add_assoc] at h₂₃ h₃₄ h₄₀
  rw [show (4 : Fin 5) + 1 = 0 from rfl, add_zero] at h₄₀
  exact hθ.strict_diagonal_of_oppositeArcs c hρ (ho i) h₂ h₂₃ h₃₄ h₄₀

theorem exists_pentagon_fan_of_diagonal
    (h₂ : |h (i + 2) - h i| ≤ dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 2)))) :
    let v t := circleMap c ρ (θ t)
    ∃ r : Fin 5, |h (r + 2) - h r| ≤ dist (v r) (v (r + 2)) ∧
      |h (r + 3) - h r| ≤ dist (v r) (v (r + 3)) := by
  rcases hθ.strict_second_diagonal c hρ hh h₂ with h₃ | h₄
  · exact ⟨i, h₂, h₃.le⟩
  · refine ⟨i + 2, ?_, ?_⟩
    · rw [add_assoc]
      exact h₄.le
    · rw [add_assoc, show (2 : Fin 5) + 3 = 0 from rfl, add_zero, abs_sub_comm, dist_comm]
      exact h₂

end Ordered

theorem hasPentagonFans_iff_diagonal : HasPentagonFans ↔
    ∀ (c : ℂ) ⦃ρ : ℝ⦄, 0 < ρ → ∀ ⦃θ h : Fin 5 → ℝ⦄, Ordered θ → SideBounds ρ θ h →
      let v t := circleMap c ρ (θ t)
      ∃ i : Fin 5, |h (i + 2) - h i| ≤ dist (v i) (v (i + 2)) := by
  constructor
  · intro hf c ρ hρ θ h hθ hh
    obtain ⟨r, h₂, _⟩ := hf c hρ hθ hh
    exact ⟨r, h₂⟩
  · intro hd c ρ hρ θ h hθ hh
    obtain ⟨i, h₂⟩ := hd c hρ hθ hh
    exact hθ.exists_pentagon_fan_of_diagonal c hρ hh h₂

end DelaunayDirect.TerminalRefinement
