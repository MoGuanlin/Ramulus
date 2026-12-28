module

public import DelaunayStretch.Criticality.Attainment
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder
open scoped Topology

variable {n : ℕ}

namespace Ladder

def usedEdges {a b : Tag n} (p : (graph n).Walk (.inl a) (.inl b)) : Finset (Edge n) :=
  Finset.univ.filter fun e => Sum.inr e ∈ p.support

@[simp] theorem mem_usedEdges {a b : Tag n} {p : (graph n).Walk (.inl a) (.inl b)}
    {e : Edge n} : e ∈ usedEdges p ↔ Sum.inr e ∈ p.support := by
  simp [usedEdges]

theorem walkCost_eq_sum_usedEdges (w : Edge n → ℝ) {a b : Tag n}
    (p : (graph n).Walk (.inl a) (.inl b)) (hp : p.IsPath) :
    walkCost (cost w) p = ∑ e ∈ usedEdges p, w e := by
  induction p using walk_induction with
  | nil => simp [usedEdges]
  | cons a e c ha hc p ih =>
    obtain ⟨hp', he⟩ := (SimpleGraph.Walk.cons_isPath_iff hc p).mp hp.of_cons
    have hs : usedEdges (.cons ha (.cons hc p)) = insert e (usedEdges p) := by
      ext f
      simp
    rw [hs, Finset.sum_insert (mt mem_usedEdges.mp he), walkCost_cons, walkCost_cons,
      ← add_assoc, cost, cost, add_halves, ih hp']

def pathIncrement (w v : Edge n → ℝ) (q : TerminalPath n) : ℝ :=
  walkCost (cost v) q.val - walkCost (cost w) q.val

variable {w v : Edge n → ℝ} {q : TerminalPath n} {e : Edge n}

theorem pathIncrement_eq_sum (w v : Edge n → ℝ) (q : TerminalPath n) :
    pathIncrement w v q = ∑ e ∈ usedEdges q.val, (v e - w e) := by
  rw [pathIncrement, walkCost_eq_sum_usedEdges v _ q.property,
    walkCost_eq_sum_usedEdges w _ q.property, Finset.sum_sub_distrib]

theorem pathIncrement_eq_zero (h : ∀ e ∈ usedEdges q.val, v e = w e) :
    pathIncrement w v q = 0 := by
  rw [pathIncrement_eq_sum]
  exact Finset.sum_eq_zero fun e he => sub_eq_zero.mpr (h e he)

theorem pathIncrement_eq_single (he : e ∈ usedEdges q.val)
    (h : ∀ f ∈ usedEdges q.val, f ≠ e → v f = w f) :
    pathIncrement w v q = v e - w e := by
  rw [pathIncrement_eq_sum]
  exact Finset.sum_eq_single_of_mem e he fun f hf hne => sub_eq_zero.mpr (h f hf hne)

def Active (w : Edge n → ℝ) (q : TerminalPath n) : Prop :=
  walkCost (cost w) q.val = P w

theorem exists_active (hw : ∀ e, 0 ≤ w e) : ∃ q, Active w q :=
  exists_shortest w hw

theorem critical_iff_exists_active : Critical w e ↔ ∃ q, Active w q ∧ e ∈ usedEdges q.val := by
  simp only [Critical, Active, mem_usedEdges]

theorem Active.critical (hq : Active w q) (he : e ∈ usedEdges q.val) : Critical w e :=
  critical_iff_exists_active.mpr ⟨q, hq, he⟩

theorem not_critical_iff : ¬ Critical w e ↔ ∀ q, Active w q → e ∉ usedEdges q.val := by
  simp only [critical_iff_exists_active, not_exists, not_and]

theorem not_active_iff (hw : ∀ e, 0 ≤ w e) (q : TerminalPath n) :
    ¬ Active w q ↔ P w < walkCost (cost w) q.val := by
  have h : P w ≤ walkCost (cost w) q.val := pathDist_le_walkCost _ (cost_nonneg w hw) q.val
  exact ⟨fun hn => h.lt_of_ne (Ne.symm hn), fun hl => hl.ne'⟩

theorem Active.active_iff (hq : Active w q) (v : Edge n → ℝ) :
    Active v q ↔ pathIncrement w v q = P v - P w := by
  unfold Active at *
  rw [pathIncrement, hq, sub_left_inj]

theorem Active.P_sub_le (hq : Active w q) (hv : ∀ e, 0 ≤ v e) :
    P v - P w ≤ pathIncrement w v q := by
  unfold Active at hq
  rw [pathIncrement, hq]
  exact sub_le_sub_right (pathDist_le_walkCost _ (cost_nonneg v hv) q.val) _

variable {ι : Type*} {l : Filter ι} {W : ι → Edge n → ℝ}
  (ht : Tendsto W l (𝓝 w)) (hw : ∀ e, 0 ≤ w e) (hW : ∀ᶠ t in l, ∀ e, 0 ≤ W t e)
include ht hw hW

theorem eventually_lt_inactive :
    ∀ᶠ t in l, ∀ q, ¬ Active w q → P (W t) < walkCost (cost (W t)) q.val := by
  classical
  have hP := tendsto_P ht hw hW
  simp only [eventually_all]
  intro q hq
  exact hP.eventually_lt ((continuous_walkCost q.val).continuousAt.tendsto.comp ht)
    ((not_active_iff hw q).mp hq)

theorem eventually_active :
    ∀ᶠ t in l, ∀ q, Active (W t) q → Active w q := by
  filter_upwards [eventually_lt_inactive ht hw hW] with t h q hq
  exact by_contra fun hn => (h q hn).ne' hq

theorem eventually_isLeast_pathIncrement :
    ∀ᶠ t in l, IsLeast (pathIncrement w (W t) '' {q | Active w q}) (P (W t) - P w) := by
  filter_upwards [eventually_active ht hw hW, hW] with t h hv
  obtain ⟨q, hq⟩ := exists_active hv
  refine ⟨⟨q, h q hq, ((h q hq).active_iff _).mp hq⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact Active.P_sub_le hp hv

theorem eventuallyEq_P_sub {Δ : ι → ℝ}
    (hΔ : ∀ᶠ t in l, ∀ q, Active w q → pathIncrement w (W t) q = Δ t) :
    (fun t => P (W t) - P w) =ᶠ[l] Δ := by
  filter_upwards [eventually_isLeast_pathIncrement ht hw hW, hΔ] with t h hd
  obtain ⟨q, hq, he⟩ := h.1
  exact he.symm.trans (hd q hq)

end Ladder

namespace DiskChain.Motion

variable {T : Type*} [TopologicalSpace T] [Zero T] {C : DiskChain n}
  (M : C.Motion T) {t : T} {l : Filter T}

def P (t : T) : ℝ := Ladder.P (M.weight t)

@[simp] theorem P_zero : M.P 0 = C.P := by
  rw [P, M.weight_zero, DiskChain.P]

@[simp] theorem chain_P (ha : M.Admissible t) : (M.chain ha).P = M.P t := by
  rw [DiskChain.P, M.chain_weight, P]

theorem weight_nonneg (ha : M.Admissible t) (e : Edge n) : 0 ≤ M.weight t e := by
  rw [← M.chain_weight ha]
  exact (M.chain ha).weight_nonneg e

theorem eventually_weight_nonneg (ha : ∀ᶠ t in l, M.Admissible t) :
    ∀ᶠ t in l, ∀ e, 0 ≤ M.weight t e :=
  ha.mono fun _ h => M.weight_nonneg h

variable (hl : l ≤ 𝓝 0) (ha : ∀ᶠ t in l, M.Admissible t)
include hl ha

theorem tendsto_weight_of_admissible : Tendsto M.weight l (𝓝 C.weight) :=
  M.tendsto_weight hl (ha.mono fun _ h => h.incident)

variable {Δ : T → ℝ}
  (hΔ : ∀ᶠ t in l, ∀ q, Active C.weight q → pathIncrement C.weight (M.weight t) q = Δ t)
include hΔ

theorem eventuallyEq_P_sub : (fun t => M.P t - C.P) =ᶠ[l] Δ :=
  Ladder.eventuallyEq_P_sub (M.tendsto_weight_of_admissible hl ha) C.weight_nonneg
    (M.eventually_weight_nonneg ha) hΔ

end DiskChain.Motion

end DelaunayStretch
