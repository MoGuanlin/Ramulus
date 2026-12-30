module

public import DelaunayDirect.UpperDirect.TerminalCyclicQuadrilateral
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Fintype.Lattice
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

theorem label_bound_of_extremum {a b d : ℝ}
    (he : (b ≤ a ∧ b ≤ d) ∨ (a ≤ b ∧ d ≤ b)) :
    |d - a| ≤ max |b - a| |d - b| := by
  rcases he with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · simpa only [max_eq_right hd, max_eq_left ha] using abs_max_sub_max_le_max b d a b
  · simpa only [min_eq_right hd, min_eq_left ha] using abs_min_sub_min_le_max b d a b

theorem max_dist_lt_of_nonacute {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A B C : V} (hab : A ≠ B) (hbc : B ≠ C) (ha : π / 2 ≤ ∠ A B C) :
    max (dist A B) (dist B C) < dist A C := by
  have hs := dist_sq_add_dist_sq_le_dist_sq_iff_pi_div_two_le_angle.mpr ha
  rw [dist_comm C B] at hs
  have hp := dist_pos.mpr hab
  have hq := dist_pos.mpr hbc
  exact max_lt
    (lt_of_mul_self_lt_mul_self₀ dist_nonneg ((lt_add_of_pos_right _ (mul_pos hq hq)).trans_le hs))
    (lt_of_mul_self_lt_mul_self₀ dist_nonneg ((lt_add_of_pos_left _ (mul_pos hp hp)).trans_le hs))

theorem sum_gap {n : ℕ} (θ : Fin (n + 1) → ℝ) : ∑ i, gap θ i = 2 * π := by
  have hg (i : Fin (n + 1)) :
      gap θ i = (θ (i + 1) - θ i) + if i = Fin.last n then 2 * π else 0 := by
    by_cases hi : i = Fin.last n
    · subst i
      rw [gap, ite_eq_left rfl, Fin.last_add_one, ite_eq_left rfl, add_sub_right_comm]
    · simp [gap, hi]
  have hrot : ∑ i, θ (i + 1) = ∑ i, θ i := Equiv.sum_comp (Equiv.addRight 1) θ
  simp [hg, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrot]

private theorem pentagon_pair (u v : Fin 5) :
    u = v ∨ (∃ i, s(u, v) = s(i, i + 1)) ∨ ∃ i, s(u, v) = s(i + 1, i + 3) := by
  simp only [Sym2.eq_iff]
  decide +revert

namespace Ordered

variable {θ h : Fin 5 → ℝ} {ρ : ℝ} (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem nonadjacent_angle_sum (i : Fin 5) :
    let v t := circleMap c ρ (θ t)
    ∠ (v i) (v (i + 1)) (v (i + 2)) + ∠ (v (i + 2)) (v (i + 3)) (v (i + 4)) =
      π + gap θ (i + 4) / 2 := by
  have hs : ∑ j, gap θ (i + j) = 2 * π :=
    (Equiv.sum_comp (Equiv.addLeft i) (gap θ)).trans (sum_gap θ)
  rw [Fin.sum_univ_five, add_zero] at hs
  have hne : ∀ j : Fin 5, j ≠ j + 1 + 1 := by decide
  have h₁ := hθ.angle_at_succ c hρ (hne i)
  have h₃ := hθ.angle_at_succ c hρ (hne (i + 2))
  dsimp only at h₁ h₃ ⊢
  rw [add_assoc, show (1 : Fin 5) + 1 = 2 from rfl] at h₁
  rw [add_assoc i 2 1, show (2 : Fin 5) + 1 = 3 from rfl,
    add_assoc i 3 1, show (3 : Fin 5) + 1 = 4 from rfl] at h₃
  linarith only [hs, h₁, h₃]

theorem obtuse_of_nonadjacent (i : Fin 5) :
    let v t := circleMap c ρ (θ t)
    π / 2 < ∠ (v i) (v (i + 1)) (v (i + 2)) ∨
      π / 2 < ∠ (v (i + 2)) (v (i + 3)) (v (i + 4)) := by
  apply lt_or_lt_of_add_lt_add
  rw [add_halves, hθ.nonadjacent_angle_sum c hρ i]
  exact lt_add_of_pos_right _ (half_pos (hθ.gap_mem (i + 4)).1)

variable (hh : SideBounds ρ θ h)
include hh

theorem strict_diagonal_of_nonacute_extremum {i : Fin 5}
    (he : IsExtrOn h univ (i + 1))
    (ha : π / 2 ≤ ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1)))
      (circleMap c ρ (θ (i + 2)))) :
    |h (i + 2) - h i| < dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 2))) := by
  have hs := (hθ.sideBounds_iff c hρ h).mp hh
  have hs' := hs (i + 1)
  rw [add_assoc, show (1 : Fin 5) + 1 = 2 from rfl] at hs'
  have hv := hθ.vertices_injective c hρ
  have hne : ∀ j : Fin 5, j ≠ j + 1 ∧ j + 1 ≠ j + 2 := by decide
  refine lt_of_le_of_lt (label_bound_of_extremum (b := h (i + 1)) ?_)
    ((max_le_max (hs i) hs').trans_lt
      (max_dist_lt_of_nonacute (hv.ne (hne i).1) (hv.ne (hne i).2) ha))
  exact he.elim (fun hm => Or.inl ⟨hm (mem_univ _), hm (mem_univ _)⟩)
    (fun hm => Or.inr ⟨hm (mem_univ _), hm (mem_univ _)⟩)

theorem strict_diagonal_of_nonadjacent_extrema {i : Fin 5}
    (h₁ : IsExtrOn h univ (i + 1)) (h₃ : IsExtrOn h univ (i + 3)) :
    let v t := circleMap c ρ (θ t)
    |h (i + 2) - h i| < dist (v i) (v (i + 2)) ∨
      |h (i + 4) - h (i + 2)| < dist (v (i + 2)) (v (i + 4)) := by
  rcases hθ.obtuse_of_nonadjacent c hρ i with ha | ha
  · exact Or.inl (hθ.strict_diagonal_of_nonacute_extremum c hρ hh h₁ ha.le)
  · have hs := hθ.strict_diagonal_of_nonacute_extremum c hρ hh (i := i + 2)
    rw [add_assoc i 2 1, show (2 : Fin 5) + 1 = 3 from rfl,
      add_assoc i 2 2, show (2 : Fin 5) + 2 = 4 from rfl] at hs
    exact Or.inr (hs h₃ ha.le)

theorem strict_diagonal_of_adjacent_extrema {i : Fin 5}
    (hw : Wbtw ℝ (h i) (h (i + 3)) (h (i + 1))) :
    let v t := circleMap c ρ (θ t)
    |h i - h (i + 3)| < dist (v (i + 3)) (v i) ∨
      |h (i + 3) - h (i + 1)| < dist (v (i + 1)) (v (i + 3)) := by
  let v t := circleMap c ρ (θ t)
  have hne : ∀ j : Fin 5, j ≠ j + 3 ∧ j ≠ j + 1 ∧ j + 3 ≠ j + 1 := by decide
  obtain ⟨h₀₃, h₀₁, h₃₁⟩ := hne i
  have hn := hθ.not_collinear c hρ h₀₃ h₀₁ h₃₁
  apply lt_or_lt_of_add_lt_add
  rw [← Real.dist_eq, ← Real.dist_eq, hw.dist_add_dist, Real.dist_eq, abs_sub_comm,
    dist_comm (v (i + 3)) (v i), dist_comm (v (i + 1)) (v (i + 3))]
  exact ((hθ.sideBounds_iff c hρ h).mp hh i).trans_lt
    (dist_lt_dist_add_dist_iff.mpr fun hb => hn hb.collinear)

theorem exists_strict_diagonal :
    let v t := circleMap c ρ (θ t)
    ∃ i : Fin 5, |h (i + 2) - h i| < dist (v i) (v (i + 2)) := by
  obtain ⟨u, hu⟩ := Finite.exists_min h
  obtain ⟨v, hv⟩ := Finite.exists_max h
  rcases pentagon_pair u v with rfl | ⟨i, hi⟩ | ⟨i, hi⟩
  · have he (j) := (hv j).antisymm (hu j)
    refine ⟨0, ?_⟩
    rw [he (0 + 2), he 0, sub_self, abs_zero]
    exact dist_pos.mpr ((hθ.vertices_injective c hρ).ne (by decide))
  · have hw : Wbtw ℝ (h i) (h (i + 3)) (h (i + 1)) := by
      rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .of_le_of_le (hu _) (hv _)
      · exact (Wbtw.of_le_of_le (hu _) (hv _)).symm
    rcases hθ.strict_diagonal_of_adjacent_extrema c hρ hh hw with ha | hb
    · refine ⟨i + 3, ?_⟩
      rw [add_assoc, show (3 : Fin 5) + 2 = 0 from rfl, add_zero]
      exact ha
    · refine ⟨i + 1, ?_⟩
      rw [add_assoc]
      exact hb
  · have hu' := (isMinOn_univ_iff.mpr hu).isExtrOn
    have hv' := (isMaxOn_univ_iff.mpr hv).isExtrOn
    have he : IsExtrOn h univ (i + 1) ∧ IsExtrOn h univ (i + 3) := by
      rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu', hv'⟩
      · exact ⟨hv', hu'⟩
    rcases hθ.strict_diagonal_of_nonadjacent_extrema c hρ hh he.1 he.2 with ha | hb
    · exact ⟨i, ha⟩
    · refine ⟨i + 2, ?_⟩
      rw [add_assoc]
      exact hb

end Ordered

theorem hasPentagonFans : HasPentagonFans := by
  apply hasPentagonFans_iff_diagonal.mpr
  intro c ρ hρ θ h hθ hh
  obtain ⟨i, hi⟩ := hθ.exists_strict_diagonal c hρ hh
  exact ⟨i, hi.le⟩

end DelaunayDirect.TerminalRefinement
