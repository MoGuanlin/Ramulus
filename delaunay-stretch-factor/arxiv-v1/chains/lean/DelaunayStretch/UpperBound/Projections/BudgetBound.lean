module

public import DelaunayStretch.UpperBound.Projections.AxialOrder
public import DelaunayStretch.Transfer.OneDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.UpperClosure
open Ladder MarkReduction Real Side SignedCircleCosts

variable {n : ℕ} (A : DiskChain n)

namespace ShortArc

def side (O : Disk) : Side := if y O.center ≤ 0 then upper else lower

theorem center_nonpos (O : Disk) : (side O).height O.center ≤ 0 := by
  unfold side
  split
  · exact ‹y O.center ≤ 0›
  · exact neg_nonpos.mpr (le_of_not_ge ‹¬ y O.center ≤ 0›)

theorem gate_nonneg (j : Fin n) (s : Side) : 0 ≤ s.height (A.pos (.gate j s)) := by
  cases s
  · exact (A.straddle j).1.le
  · exact neg_nonneg.mpr (A.straddle j).2.le

theorem tag_nonneg (k : Fin (n + 2)) (s : Side) : 0 ≤ s.height (A.pos (tag k s)) := by
  cases k using Fin.cases with
  | zero => exact ((s.height_eq_zero_iff _).mpr A.source_axis).ge
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last]
      exact ((s.height_eq_zero_iff _).mpr A.sink_axis).ge
    | cast j => rw [tag_gate]; exact gate_nonneg A j s

theorem half_span (i : Fin (n + 1)) :
    let O := A.disk i
    0 < O.radius * cos (centerAngle O) ∧
      y O.center ^ 2 + (O.radius * cos (centerAngle O)) ^ 2 = O.radius ^ 2 := by
  obtain ⟨ha, hy⟩ := centerAngle_spec A i
  refine ⟨mul_pos (A.disk i).radius_pos (cos_pos_of_mem_Ioo (abs_lt.mp ha)), ?_⟩
  rw [hy, mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]

theorem sin_half (O : Disk) (s : Side) : sin (O.arcHalfAngle s) = cos (centerAngle O) := by
  cases s <;> simp only [Disk.arcHalfAngle, height, centerAngle, neg_neg,
    arccos_eq_pi_div_two_sub_arcsin, sin_pi_div_two_sub, neg_div, arcsin_neg, cos_neg]

theorem rail_le (i : Fin (n + 1)) : A.rail i (side (A.disk i)) ≤ π / 2 * A.L := by
  let O := A.disk i
  let s := side O
  obtain ⟨hw, he⟩ := half_span A i
  have hy : |y O.center| < O.radius := abs_lt_of_sq_lt_sq
    ((lt_add_of_pos_right _ (sq_pos_of_pos hw)).trans_eq he) O.radius_pos.le
  have hl := ((O.arcPos_mem_iff s hy (A.entrance_on i s)).mpr (tag_nonneg A _ s)).1
  have hr := ((O.arcPos_mem_iff s hy (A.exit_on i s)).mpr (tag_nonneg A _ s)).2
  have ha : O.arcHalfAngle s ≤ π / 2 :=
    arccos_le_pi_div_two.mpr (div_nonneg (neg_nonneg.mpr (center_nonpos O)) O.radius_pos.le)
  have hj := mul_le_sin (O.arcHalfAngle_spec s hy).1.1.le ha
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos, sin_half] at hj
  calc
    A.rail i s ≤ O.radius * (O.arcHalfAngle s - -O.arcHalfAngle s) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hr hl) O.radius_pos.le
    _ ≤ π / 2 * (axialRight O - axialLeft O) := by
      unfold axialRight axialLeft
      linarith only [mul_le_mul_of_nonneg_left hj O.radius_pos.le]
    _ ≤ π / 2 * A.L := by
      rw [A.L_eq]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub (axial_bounds A i).2 (axial_bounds A i).1) pi_div_two_pos.le

def foot (O : Disk) : Pt := !₂[x O.center, 0]

theorem dist_foot_le (i : Fin (n + 1)) {p : Pt} (hp : p ∈ (A.disk i).circle)
    (hs : 0 ≤ (side (A.disk i)).height p) :
    dist p (foot (A.disk i)) ≤ (A.disk i).radius * cos (centerAngle (A.disk i)) := by
  have hsign : y p * y (A.disk i).center ≤ 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos hs (center_nonpos (A.disk i))
    generalize side (A.disk i) = s at h
    cases s <;> simpa [height] using h
  obtain ⟨hw, he⟩ := half_span A i
  have hc := congrArg (· ^ 2) (((A.disk i).mem_circle p).mp hp)
  rw [dist_sq_coordinates, ← he] at hc
  apply (sq_le_sq₀ dist_nonneg hw.le).mp
  rw [dist_sq_coordinates]
  change (x p - x (A.disk i).center) ^ 2 + (y p - 0) ^ 2 ≤ _
  linarith only [hsign, hc]

theorem switch_le (j : Fin n) :
    dist (A.pos (.gate j (side (A.disk j.castSucc))))
      (A.pos (.gate j (side (A.disk j.succ)))) ≤ A.L := by
  have hl := dist_foot_le A j.castSucc (A.gate_on j _).1 (gate_nonneg A j _)
  have hr := dist_foot_le A j.succ (A.gate_on j _).2 (gate_nonneg A j _)
  have hd : dist (foot (A.disk j.castSucc)) (foot (A.disk j.succ)) =
      x (A.disk j.succ).center - x (A.disk j.castSucc).center := by
    apply (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr (A.centers j.castSucc_lt_succ).le)).mp
    rw [dist_comm, dist_sq_coordinates]
    simp [foot, x, y]
  refine (dist_triangle4_right _ _ (foot (A.disk j.castSucc)) (foot (A.disk j.succ))).trans ?_
  rw [hd, A.L_eq]
  have h₁ := (axial_bounds A j.castSucc).1
  have h₂ := (axial_bounds A j.succ).2
  unfold axialLeft at h₁
  unfold axialRight at h₂
  linarith only [hl, hr, h₁, h₂]

end ShortArc

private theorem gate_walk (j : Fin n) (s t : Side) :
    ∃ p : (graph n).Walk (.inl (tag j.castSucc.succ s)) (.inl (tag j.succ.castSucc t)),
      walkCost (cost A.weight) p = dist (A.pos (.gate j s)) (A.pos (.gate j t)) := by
  rw [Fin.castSucc_succ, tag_gate, tag_gate]
  have hg : A.weight (.rung j) = dist (A.pos (.gate j upper)) (A.pos (.gate j lower)) := by
    rw [DiskChain.weight, DiskChain.g, tag_gate, tag_gate]
  cases s <;> cases t
  · exact ⟨.nil, by simp⟩
  · exact ⟨step (.rung j), (walkCost_step _ _).trans hg⟩
  · have hc (a b : Node n) : cost A.weight a b = cost A.weight b a := by
      cases a <;> cases b <;> rfl
    exact ⟨(step (.rung j)).reverse, (walkCost_reverse _ hc _).trans
      ((walkCost_step _ _).trans (hg.trans (dist_comm _ _)))⟩
  · exact ⟨.nil, by simp⟩

theorem P_le_of_rail_choices (s : Fin (n + 1) → Side) {r g : ℝ}
    (hr : ∀ i, A.rail i (s i) ≤ r)
    (hg : ∀ j : Fin n,
      dist (A.pos (.gate j (s j.castSucc))) (A.pos (.gate j (s j.succ))) ≤ g) :
    A.P ≤ ((n : ℝ) + 1) * r + n * g := by
  have to_exit (i : Fin (n + 1)) :
      ∃ p : (graph n).Walk (.inl .source) (.inl (tag i.succ (s i))),
        walkCost (cost A.weight) p ≤ ((i.val : ℝ) + 1) * r + i.val * g := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨step (.rail 0 (s 0)), ?_⟩
      erw [walkCost_step, DiskChain.weight]
      simpa using hr 0
    | succ j ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨q, hq⟩ := gate_walk A j (s j.castSucc) (s j.succ)
      refine ⟨(p.append q).append (step (.rail j.succ (s j.succ))), ?_⟩
      erw [walkCost_append, walkCost_append, hq, walkCost_step]
      refine (add_le_add (add_le_add hp (hg j)) (hr j.succ)).trans_eq ?_
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
  have h := to_exit (Fin.last n)
  rw [Fin.succ_last, tag_last, Fin.val_last] at h
  obtain ⟨p, hp⟩ := h
  exact (pathDist_le_walkCost _ (cost_nonneg A.weight A.weight_nonneg) p).trans hp

theorem ratio_le_of_count_le {k : ℕ} (hk : n + 1 ≤ k) :
    A.P / A.L ≤ (k : ℝ) * (π / 2 + 1) - 1 := by
  have hc : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
  apply (div_le_iff₀ A.L_pos).mpr
  calc
    A.P ≤ ((n : ℝ) + 1) * (π / 2 * A.L) + n * A.L :=
      P_le_of_rail_choices A (fun i => ShortArc.side (A.disk i))
        (ShortArc.rail_le A) (ShortArc.switch_le A)
    _ = (((n : ℝ) + 1) * (π / 2 + 1) - 1) * A.L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_right hc (add_pos pi_div_two_pos one_pos).le) le_rfl)
      A.L_pos.le

theorem bddAbove_chainRatios (k : ℕ) : BddAbove (chainRatios k) := by
  refine ⟨(k : ℝ) * (π / 2 + 1) - 1, ?_⟩
  rintro _ ⟨_, B, hk, rfl⟩
  exact ratio_le_of_count_le B hk

theorem chainRatios_subset_budgetRatios (m : ℕ) : chainRatios m ⊆ budgetRatios m := by
  rintro _ ⟨k, B, hk, he⟩
  have ha := B.admissible_empty
  exact ⟨k, B, ∅, ⟨ha.eligible, ha.ordinary.trans hk, ha.marked⟩, he⟩

theorem budgetRatios_subset_chainRatios (m : ℕ) : budgetRatios m ⊆ chainRatios (m + 2) := by
  rintro _ ⟨k, B, _, ha, he⟩
  exact ⟨k, B, ha.count_le, he⟩

theorem bddAbove_budgetRatios (m : ℕ) : BddAbove (budgetRatios m) :=
  (bddAbove_chainRatios (m + 2)).mono (budgetRatios_subset_chainRatios m)

end DelaunayStretch.UpperClosure
