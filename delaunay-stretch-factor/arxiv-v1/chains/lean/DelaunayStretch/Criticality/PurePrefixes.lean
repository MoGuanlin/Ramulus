module

public import DelaunayStretch.Criticality.RailCriticality
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Real Set Side

variable {n : ℕ}

namespace Ladder

def purePrefix (s : Side) : (l : Fin (n + 2)) →
    (graph n).Walk (.inl .source) (.inl (tag l s)) :=
  Fin.induction .nil fun i p => p.append (step (.rail i s))

@[simp] theorem purePrefix_zero (s : Side) : purePrefix (n := n) s 0 = .nil := rfl

theorem purePrefix_succ (s : Side) (i : Fin (n + 1)) :
    purePrefix s i.succ = (purePrefix s i.castSucc).append (step (.rail i s)) := rfl

theorem support_purePrefix_succ (s : Side) (i : Fin (n + 1)) :
    (purePrefix s i.succ).support = (purePrefix s i.castSucc).support ++
      [.inr (.rail i s), .inl (tag i.succ s)] := by
  erw [purePrefix_succ, SimpleGraph.Walk.support_append]
  rfl

theorem level_le_of_mem_purePrefix {s : Side} {l : Fin (n + 2)} {a : Tag n}
    (ha : Sum.inl a ∈ (purePrefix s l).support) : a.level ≤ l := by
  induction l using Fin.induction with
  | zero =>
    simp at ha
    subst a
    exact le_rfl
  | succ i ih =>
    simp [support_purePrefix_succ] at ha
    rcases ha with ha | rfl
    · exact (ih ha).trans i.castSucc_le_succ
    · exact (level_tag _ _).le

theorem rail_mem_purePrefix_iff (s t : Side) (l : Fin (n + 2)) (i : Fin (n + 1)) :
    Sum.inr (Edge.rail i t) ∈ (purePrefix s l).support ↔ i.castSucc < l ∧ t = s := by
  induction l using Fin.induction with
  | zero => simp
  | succ j ih => simp [support_purePrefix_succ, ih, le_iff_lt_or_eq, or_and_right]

theorem rung_notMem_purePrefix (s : Side) (l : Fin (n + 2)) (j : Fin n) :
    Sum.inr (Edge.rung j) ∉ (purePrefix s l).support := by
  induction l using Fin.induction with
  | zero => simp
  | succ i ih => simp [support_purePrefix_succ, ih]

theorem isPath_purePrefix (s : Side) (l : Fin (n + 2)) : (purePrefix s l).IsPath := by
  induction l using Fin.induction with
  | zero => exact .nil
  | succ i ih =>
    rw [SimpleGraph.Walk.isPath_def, support_purePrefix_succ]
    refine ih.support_nodup.append (by simp) ?_
    intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact (lt_irrefl _) ((rail_mem_purePrefix_iff _ _ _ _).mp hx).1
    · have h := level_le_of_mem_purePrefix hx
      rw [level_tag] at h
      exact i.castSucc_lt_succ.not_ge h

theorem walkCost_purePrefix (w : Edge n → ℝ) (s : Side) (l : Fin (n + 2)) :
    walkCost (cost w) (purePrefix s l) = railSum w s l := by
  induction l using Fin.induction with
  | zero => simp [railSum]
  | succ i ih =>
    erw [purePrefix_succ, walkCost_append, ih, walkCost_step]
    exact (Fin.partialSum_succ _ i).symm

def purePath (s : Side) : TerminalPath n :=
  ⟨(purePrefix s (Fin.last (n + 1))).copy rfl (congrArg Sum.inl (tag_last s)),
    (SimpleGraph.Walk.isPath_copy _ _ _).mpr (isPath_purePrefix _ _)⟩

theorem walkCost_purePath (w : Edge n → ℝ) (s : Side) :
    walkCost (cost w) (purePath s).val = railSum w s (Fin.last (n + 1)) := by
  rw [purePath, walkCost_copy, walkCost_purePrefix]

@[simp] theorem rail_mem_purePath_iff (s t : Side) (i : Fin (n + 1)) :
    Sum.inr (Edge.rail i t) ∈ (purePath s).val.support ↔ t = s := by
  simp only [purePath, SimpleGraph.Walk.support_copy, rail_mem_purePrefix_iff,
    Fin.castSucc_lt_last, true_and]

@[simp] theorem rung_notMem_purePath (s : Side) (j : Fin n) :
    Sum.inr (Edge.rung j) ∉ (purePath s).val.support := by
  simp [purePath, rung_notMem_purePrefix]

theorem active_purePath_iff {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (s : Side) :
    Active w (purePath s) ↔ ∀ i, Critical w (.rail i s) := by
  refine ⟨fun h i => h.critical (by simp), fun h => ?_⟩
  rw [Active, walkCost_purePath, P_eq_railSum_of_critical hw s h]

end Ladder

namespace DiskChain

variable (C : DiskChain n)

theorem sourceDist_le_add_gate (l : Fin (n + 2)) (s t : Side) :
    sourceDist C.weight (tag l t) ≤ sourceDist C.weight (tag l s) + C.g l := by
  have hw := cost_nonneg C.weight C.weight_nonneg
  obtain ⟨p, hp⟩ := exists_shortest_path _ hw ⟨purePrefix s l⟩
  have h := pathDist_le_walkCost _ hw (p.val.append (gateWalk l s t))
  rw [walkCost_append, hp, C.walkCost_gateWalk] at h
  refine h.trans (add_le_add le_rfl ?_)
  split
  · exact dist_nonneg
  · exact le_rfl

theorem abs_sourceDist_sub_le_g (l : Fin (n + 2)) :
    |sourceDist C.weight (tag l upper) - sourceDist C.weight (tag l lower)| ≤ C.g l := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨C.sourceDist_le_add_gate l lower upper, C.sourceDist_le_add_gate l upper lower⟩

theorem d_eq_sourceDist_sub (hc : ∀ i s, Critical C.weight (.rail i s)) (l : Fin (n + 2)) :
    C.d l = sourceDist C.weight (tag l upper) - sourceDist C.weight (tag l lower) := by
  have h (s : Side) := sourceDist_eq_railSum C.weight_nonneg s l (fun i _ => hc i s)
  rw [d, h, h]

theorem pure_labels_of_critical_rails (hc : ∀ i s, Critical C.weight (.rail i s)) :
    C.d (Fin.last (n + 1)) = 0 ∧ ∀ l, |C.d l| ≤ C.g l := by
  constructor
  · rw [C.d_eq_sourceDist_sub hc, tag_last, tag_last, sub_self]
  · intro l
    rw [C.d_eq_sourceDist_sub hc]
    exact C.abs_sourceDist_sub_le_g l

theorem abs_rail_sub_le_add (i : Fin (n + 1))
    (hin : |C.d i.castSucc| ≤ C.g i.castSucc) (hout : |C.d i.succ| ≤ C.g i.succ) :
    |C.rail i upper - C.rail i lower| ≤ C.g i.castSucc + C.g i.succ := by
  have h : C.rail i upper - C.rail i lower = C.d i.succ - C.d i.castSucc := by
    rw [C.d_succ, add_sub_cancel_left]
  rw [h, abs_sub_comm]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero, zero_sub, abs_neg]
  exact add_le_add hin hout

end DiskChain

namespace Wedge

variable {w : ℝ}

theorem sin_sub_add_sin_le (hw : w ∈ Ioo 0 π) (β : ℝ) :
    sin (β - w) + sin β ≤ 2 * cos (w / 2) := by
  rw [add_comm, sin_add_sin, sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two (sin_le_one _))
    (cos_half_pos hw).le

theorem acute_of_le_two_mul_cos (hw : w ∈ Ioo 0 π) (h : w ≤ 2 * cos (w / 2)) :
    w ∈ Ioo 0 (π / 2) := by
  refine ⟨hw.1, lt_of_not_ge fun hπ => ?_⟩
  have hc : cos (w / 2) ≤ cos (π / 4) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) ((half_lt_self hw.1).trans hw.2).le
      (by linarith only [hπ])
  apply sqrt_two_lt_pi_div_two.not_ge
  calc
    π / 2 ≤ w := hπ
    _ ≤ 2 * cos (w / 2) := h
    _ ≤ 2 * cos (π / 4) := mul_le_mul_of_nonneg_left hc zero_le_two
    _ = √2 := by rw [cos_pi_div_four, two_mul, add_halves]

end Wedge

namespace DiskChain.IsWedge

variable {C : DiskChain n} {i : Fin (n + 1)} (hw : C.IsWedge i)
include hw

theorem abs_rail_sub_eq_f :
    |C.rail i upper - C.rail i lower| =
      Wedge.f (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) := by
  obtain ⟨s, hz⟩ := hw
  rw [← C.rail_opposite_eq_f i hz]
  cases s with
  | upper => rw [hz, zero_sub, abs_neg, opposite_upper, abs_of_nonneg (C.rail_nonneg i lower)]
  | lower => rw [hz, sub_zero, opposite_lower, abs_of_nonneg (C.rail_nonneg i upper)]

theorem f_le_add_of_gate_bounds (hin : |C.d i.castSucc| ≤ C.g i.castSucc)
    (hout : |C.d i.succ| ≤ C.g i.succ) :
    Wedge.f (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) ≤ C.g i.castSucc + C.g i.succ :=
  hw.abs_rail_sub_eq_f.symm.trans_le (C.abs_rail_sub_le_add i hin hout)

theorem angle_le_sin_add_sin
    (hf : Wedge.f (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i) ≤
      C.g i.castSucc + C.g i.succ) :
    C.meanRailAngle i ≤ sin (C.thetaOut i - C.meanRailAngle i) + sin (C.thetaOut i) := by
  rw [Wedge.f_eq_two_mul_radius, hw.radius_eq, C.g_entrance_eq_sin_sub, C.g_exit_eq,
    ← mul_add] at hf
  exact (mul_le_mul_iff_right₀ (mul_pos zero_lt_two (C.disk i).radius_pos)).mp hf

end DiskChain.IsWedge

end DelaunayStretch
