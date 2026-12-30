module

public import DelaunayDirect.UpperDirect.TerminalCyclicExtrema
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

variable {n : ℕ} {i j : Fin (n + 1)}

def IsDiagonal (i j : Fin (n + 1)) : Prop :=
  i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i

instance (i j : Fin (n + 1)) : Decidable (IsDiagonal i j) := by
  unfold IsDiagonal
  infer_instance

theorem IsDiagonal.symm (hd : IsDiagonal i j) : IsDiagonal j i :=
  ⟨hd.1.symm, hd.2.2, hd.2.1⟩

theorem isDiagonal_iff (i j : Fin (n + 1)) :
    IsDiagonal i j ↔ (i.val + 1 < j.val ∧ j.val < i.val + n) ∨
      (j.val + 1 < i.val ∧ i.val < j.val + n) := by
  simp only [IsDiagonal, ne_eq, Fin.ext_iff, Fin.val_add_one, Fin.val_last]
  split_ifs <;> omega

private theorem ne_cyclic_succ (hn : 2 ≤ n + 1) (i : Fin (n + 1)) : i ≠ i + 1 := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_add_one, Fin.val_last]
  split <;> omega

theorem isDiagonal_neighbors (hn : 4 ≤ n + 1) (i : Fin (n + 1)) :
    IsDiagonal (i - 1) (i + 1) := by
  simp only [isDiagonal_iff, Fin.coe_sub_one, Fin.val_add_one, Fin.ext_iff,
    Fin.val_last, Fin.val_zero]
  split_ifs <;> omega

theorem IsDiagonal.disjoint_incident (hd : IsDiagonal i j) :
    Disjoint ({i - 1, i} : Finset _) {j - 1, j} := by
  have h₁ : i - 1 ≠ j := fun e => hd.2.2 (sub_eq_iff_eq_add.mp e).symm
  have h₂ : i ≠ j - 1 := fun e => hd.2.1 (eq_sub_iff_add_eq.mp e)
  simp [h₁.symm, h₂.symm, hd.1.symm]

private theorem exists_outside_four (hn : 5 ≤ n + 1) (a b c d : Fin (n + 1)) :
    ∃ k, k ∉ ({a, b, c, d} : Finset _) := by
  have hlt : ({a, b, c, d} : Finset _).card < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_le_four.trans_lt hn
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨k, hk⟩

theorem exists_common_nonneighbor (hn : 5 ≤ n + 1) (i : Fin (n + 1)) :
    ∃ j, IsDiagonal i j ∧ IsDiagonal (i + 1) j := by
  obtain ⟨j, hj⟩ := exists_outside_four hn (i - 1) i (i + 1) (i + 1 + 1)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hj
  exact ⟨j, ⟨Ne.symm h₁, Ne.symm h₂, fun e => h₀ (eq_sub_iff_add_eq.mpr e)⟩,
    ⟨Ne.symm h₂, Ne.symm h₃, fun e => h₁ (add_right_cancel e)⟩⟩

namespace Ordered

variable {θ h : Fin (n + 1) → ℝ} {ρ : ℝ} (hθ : Ordered θ)
include hθ

theorem incident_gaps_lt (hn : 5 ≤ n + 1) (hd : IsDiagonal i j) :
    gap θ (i - 1) + gap θ i + (gap θ (j - 1) + gap θ j) < 2 * π := by
  have : NeZero n := ⟨by omega⟩
  have hne (k : Fin (n + 1)) : k - 1 ≠ k :=
    fun e => ne_cyclic_succ (by omega) k (sub_eq_iff_eq_add.mp e)
  obtain ⟨k, hk⟩ := exists_outside_four hn (i - 1) i (j - 1) j
  have hout : k ∉ ({i - 1, i} ∪ {j - 1, j} : Finset _) := by
    simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] using hk
  rw [← Finset.sum_pair (f := gap θ) (hne i), ← Finset.sum_pair (f := gap θ) (hne j),
    ← Finset.sum_union hd.disjoint_incident, ← sum_gap θ]
  exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ k) hout
    (hθ.gap_mem k).1 (fun l _ _ => (hθ.gap_mem l).1.le)

variable (c : ℂ) (hρ : 0 < ρ)
include hρ

theorem angle_at_vertex (hn : 4 ≤ n + 1) (i : Fin (n + 1)) :
    let v t := circleMap c ρ (θ t)
    ∠ (v (i - 1)) (v i) (v (i + 1)) = π - (gap θ (i - 1) + gap θ i) / 2 := by
  have hne : i - 1 ≠ i - 1 + 1 + 1 := by
    rw [sub_add_cancel]
    exact (isDiagonal_neighbors hn i).1
  simpa only [sub_add_cancel] using hθ.angle_at_succ c hρ hne

theorem obtuse_of_diagonal (hn : 5 ≤ n + 1) (hd : IsDiagonal i j) :
    let v t := circleMap c ρ (θ t)
    π / 2 < ∠ (v (i - 1)) (v i) (v (i + 1)) ∨
      π / 2 < ∠ (v (j - 1)) (v j) (v (j + 1)) := by
  apply lt_or_lt_of_add_lt_add
  rw [hθ.angle_at_vertex c hρ (by omega) i, hθ.angle_at_vertex c hρ (by omega) j]
  linarith only [hθ.incident_gaps_lt hn hd]

variable (hh : SideBounds ρ θ h)
include hh

theorem strict_chord_of_extremum (hn : 4 ≤ n + 1) (he : IsExtrOn h univ i)
    (ha : π / 2 ≤ ∠ (circleMap c ρ (θ (i - 1))) (circleMap c ρ (θ i))
      (circleMap c ρ (θ (i + 1)))) :
    |h (i + 1) - h (i - 1)| <
      dist (circleMap c ρ (θ (i - 1))) (circleMap c ρ (θ (i + 1))) := by
  have : NeZero n := ⟨by omega⟩
  have hs := (hθ.sideBounds_iff c hρ h).mp hh
  have hp := hs (i - 1)
  rw [sub_add_cancel] at hp
  have hv := hθ.vertices_injective c hρ
  have hi := ne_cyclic_succ (by omega) i
  have hi' : i - 1 ≠ i := fun e => hi (sub_eq_iff_eq_add.mp e)
  refine lt_of_le_of_lt (label_bound_of_extremum (b := h i) ?_)
    ((max_le_max hp (hs i)).trans_lt (max_dist_lt_of_nonacute (hv.ne hi') (hv.ne hi) ha))
  exact he.elim (fun hm => Or.inl ⟨hm (mem_univ _), hm (mem_univ _)⟩)
    (fun hm => Or.inr ⟨hm (mem_univ _), hm (mem_univ _)⟩)

theorem exists_strict_diagonal_of_extremal_side (hn : 5 ≤ n + 1)
    (hw : ∀ j, Wbtw ℝ (h i) (h j) (h (i + 1))) :
    let v t := circleMap c ρ (θ t)
    ∃ a b, IsDiagonal a b ∧ |h b - h a| < dist (v a) (v b) := by
  have : NeZero n := ⟨by omega⟩
  let v t := circleMap c ρ (θ t)
  obtain ⟨j, hd, hd'⟩ := exists_common_nonneighbor hn i
  have hnc := hθ.not_collinear c hρ hd.1 (ne_cyclic_succ (by omega) i) hd'.1.symm
  have hlt : |h j - h i| + |h (i + 1) - h j| < dist (v i) (v j) + dist (v j) (v (i + 1)) := by
    rw [abs_sub_comm (h j), abs_sub_comm (h (i + 1)), ← Real.dist_eq, ← Real.dist_eq,
      (hw j).dist_add_dist, Real.dist_eq, abs_sub_comm]
    exact ((hθ.sideBounds_iff c hρ h).mp hh i).trans_lt
      (dist_lt_dist_add_dist_iff.mpr fun hb => hnc hb.collinear)
  rcases lt_or_lt_of_add_lt_add hlt with h₁ | h₂
  · exact ⟨i, j, hd, h₁⟩
  · exact ⟨j, i + 1, hd'.symm, h₂⟩

theorem exists_strict_polygon_diagonal (hn : 4 ≤ n + 1) :
    let v t := circleMap c ρ (θ t)
    ∃ i j, IsDiagonal i j ∧ |h j - h i| < dist (v i) (v j) := by
  obtain rfl | hn' : n = 3 ∨ 5 ≤ n + 1 := by omega
  · have hs := (hθ.sideBounds_iff c hρ h).mp hh
    have ho : OppositeArcs (0 : Fin 4) 2 1 3 := by decide
    rcases hθ.strict_diagonal_of_oppositeArcs c hρ ho (hs 0) (hs 1) (hs 2) (hs 3) with h₁ | h₂
    · exact ⟨0, 2, by decide, h₁⟩
    · exact ⟨1, 3, by decide, h₂⟩
  obtain ⟨u, hu⟩ := Finite.exists_min h
  obtain ⟨v, hv⟩ := Finite.exists_max h
  by_cases huv : u = v
  · subst v
    have he (k) := (hv k).antisymm (hu k)
    have hd := isDiagonal_neighbors hn u
    refine ⟨u - 1, u + 1, hd, ?_⟩
    rw [he (u + 1), he (u - 1), sub_self, abs_zero]
    exact dist_pos.mpr ((hθ.vertices_injective c hρ).ne hd.1)
  by_cases h₁ : u + 1 = v
  · subst v
    exact hθ.exists_strict_diagonal_of_extremal_side c hρ hh hn' (i := u)
      (fun j => .of_le_of_le (hu j) (hv j))
  by_cases h₂ : v + 1 = u
  · subst u
    exact hθ.exists_strict_diagonal_of_extremal_side c hρ hh hn' (i := v)
      (fun j => (Wbtw.of_le_of_le (hu j) (hv j)).symm)
  rcases hθ.obtuse_of_diagonal c hρ hn' (i := u) (j := v) ⟨huv, h₁, h₂⟩ with ha | ha
  · exact ⟨u - 1, u + 1, isDiagonal_neighbors hn u,
      hθ.strict_chord_of_extremum c hρ hh hn (isMinOn_univ_iff.mpr hu).isExtrOn ha.le⟩
  · exact ⟨v - 1, v + 1, isDiagonal_neighbors hn v,
      hθ.strict_chord_of_extremum c hρ hh hn (isMaxOn_univ_iff.mpr hv).isExtrOn ha.le⟩

theorem exists_strict_polygon_diagonal_lt (hn : 4 ≤ n + 1) :
    let v t := circleMap c ρ (θ t)
    ∃ i j : Fin (n + 1), i.val + 1 < j.val ∧ j.val < i.val + n ∧
      |h j - h i| < dist (v i) (v j) := by
  obtain ⟨i, j, hd, hlt⟩ := hθ.exists_strict_polygon_diagonal c hρ hh hn
  rcases (isDiagonal_iff i j).mp hd with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact ⟨i, j, hl, hr, hlt⟩
  · refine ⟨j, i, hl, hr, ?_⟩
    rwa [abs_sub_comm, dist_comm]

end Ordered

end DelaunayDirect.TerminalRefinement
