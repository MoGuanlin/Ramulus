module

public import DelaunayChains.MaximalChain.RadialConvexity

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n k : ℕ}

namespace AdjacentWedges

variable {C D : DiskChain (n + 2)} {j : Fin n}

theorem RadialCompetitor.sum_lower_sub {h : AdjacentWedges C j} {t : ℝ}
    (hd : h.RadialCompetitor t D) :
    (∑ i, D.rail i lower) - (∑ i, C.rail i lower) = lowerSum D j - lowerSum C j := by
  let S : Finset (Fin (n + 3)) := {j.castSucc.succ.castSucc, j.castSucc.succ.succ}
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ S)]
  · unfold S
    rw [Finset.sum_pair j.castSucc.succ.castSucc_lt_succ.ne, sub_add_sub_comm]
    rfl
  · intro i _ hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact sub_eq_zero.mpr (hd.weight_eq (e := .rail i lower) (by simp)
      (fun he => hi.1 (Edge.rail.inj he).1) (fun he => hi.2 (Edge.rail.inj he).1))

theorem not_maximizer (h : AdjacentWedges C j) (hk : n + 3 ≤ k) : C.P ≠ R_n k * C.L := by
  intro hmax
  obtain ⟨t, D, hd, hl, hp⟩ := h.exists_larger_lowerSum
  have hc := railHalfDiff_mem_of_maximizer hk hmax
  have he : D.P = C.P := by
    refine le_antisymm ?_ hp
    have hu := P_le_railSum D.weight D.weight_nonneg upper
    rw [railSum_last] at hu
    rw [P_eq_sum_rail hc upper]
    simpa only [DiskChain.P, DiskChain.weight, hd.upper_eq] using hu
  have hm : D.P = R_n k * D.L := by rw [hd.L_eq, he, hmax]
  have hincr := sub_pos.mpr hl
  rw [← hd.sum_lower_sub, ← P_eq_sum_rail (railHalfDiff_mem_of_maximizer hk hm) lower,
    ← P_eq_sum_rail hc lower, he, sub_self] at hincr
  exact lt_irrefl _ hincr

end AdjacentWedges

variable {C : DiskChain n} (hk : n + 1 ≤ k) (hmax : C.P = R_n k * C.L)
include hk hmax

theorem adjacent_upper_pos (i : Fin n) : 0 < C.rail i.castSucc upper + C.rail i.succ upper := by
  have hl : 0 ≤ C.rail i.castSucc upper := C.weight_nonneg (.rail _ upper)
  have hr : 0 ≤ C.rail i.succ upper := C.weight_nonneg (.rail _ upper)
  refine (add_nonneg hl hr).lt_of_ne fun he => ?_
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg hl hr).mp he.symm
  obtain ⟨m, e, j, _, h⟩ := adjacentWedges_of_zeros C i ha hb
  subst n
  exact h.not_maximizer hk hmax

theorem adjacent_rails_pos_of_maximizer (i : Fin n) :
    0 < C.rail i.castSucc upper + C.rail i.succ upper ∧
    0 < C.rail i.castSucc lower + C.rail i.succ lower := by
  have hm : (reflectedChain C).P = R_n k * (reflectedChain C).L := by
    rw [reflectedChain_P, hmax]
    exact congrArg (R_n k * ·) (axisReflection.dist_map (C.pos .source) (C.pos .sink)).symm
  refine ⟨adjacent_upper_pos hk hmax i, ?_⟩
  simpa only [reflectedChain_rail, oppositeSide] using adjacent_upper_pos hk hm i

end DelaunayChains.MaximalChain
