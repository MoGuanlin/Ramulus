module

public import DelaunayChains.Basic
public import DelaunayChains.DiskChain.Ladder
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains
open Ladder Side

namespace Disk

def radial (O : Disk) (s : Side) (p : Pt) : ℂ :=
  ⟨match s with
   | upper => y p - y O.center
   | lower => y O.center - y p, x p - x O.center⟩

def arcPos (O : Disk) (s : Side) (p : Pt) : ℝ := (O.radial s p).arg

variable (O : Disk) (s : Side) (p q : Pt)

theorem norm_radial_sub : ‖O.radial s p - O.radial s q‖ = dist p q := by
  apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
  rw [Complex.sq_norm, Complex.normSq_apply, dist_sq_coordinates]
  cases s <;> simp only [radial, Complex.sub_re, Complex.sub_im] <;> ring

theorem norm_radial (hp : p ∈ O.circle) : ‖O.radial s p‖ = O.radius := by
  have hz : O.radial s O.center = 0 := by
    cases s <;> apply Complex.ext <;> simp [radial]
  simpa only [hz, sub_zero, (O.mem_circle p).mp hp] using O.norm_radial_sub s p O.center

theorem chord_le_arc (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (h : O.arcPos s p ≤ O.arcPos s q) :
    dist p q ≤ O.radius * (O.arcPos s q - O.arcPos s p) := by
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg O.radius_pos.le (sub_nonneg.mpr h))).mp
  rw [dist_comm, ← O.norm_radial_sub s q p, Complex.norm_sub_sq_eq_norm_sub_norm_sq_add,
    O.norm_radial s p hp, O.norm_radial s q hq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  refine (mul_le_mul_of_nonneg_left Real.sin_sq_le_sq
    (mul_nonneg (mul_nonneg (by norm_num) O.radius_pos.le) O.radius_pos.le)).trans_eq ?_
  unfold arcPos
  ring

end Disk

structure DiskChain (n : ℕ) where
  disk : Fin (n + 1) → Disk
  pos : Tag n → Pt
  contact : Fin (n + 2) → Pt
  start : contact 0 = pos .source
  finish : contact (Fin.last (n + 1)) = pos .sink
  axis : ∀ i, y (contact i) = 0
  source_on : pos .source ∈ (disk 0).circle
  sink_on : pos .sink ∈ (disk (Fin.last n)).circle
  crossing : ∀ j : Fin n, (disk j.castSucc).circle ∩ (disk j.succ).circle =
    {pos (.gate j upper), pos (.gate j lower)}
  straddle : ∀ j, 0 < y (pos (.gate j upper)) ∧ y (pos (.gate j lower)) < 0
  contact_mem : ∀ j : Fin n, contact j.castSucc.succ ∈
    openSegment ℝ (pos (.gate j upper)) (pos (.gate j lower))
  centers : StrictMono fun i => x (disk i).center
  contacts : StrictMono fun i => x (contact i)
  ordered : ∀ i s, (disk i).arcPos s (pos (tag i.castSucc s)) ≤
    (disk i).arcPos s (pos (tag i.succ s))

namespace DiskChain

variable {n : ℕ} (C : DiskChain n)

def L : ℝ := dist (C.pos .source) (C.pos .sink)

theorem x_lt : x (C.pos .source) < x (C.pos .sink) := by
  simpa only [C.start, C.finish] using C.contacts Fin.last_pos

theorem L_pos : 0 < C.L := dist_pos.mpr fun h => C.x_lt.ne (congrArg x h)

theorem L_eq : C.L = x (C.pos .sink) - x (C.pos .source) := by
  apply (sq_eq_sq₀ C.L_pos.le (sub_nonneg.mpr C.x_lt.le)).mp
  rw [L, dist_sq_coordinates, ← C.start, ← C.finish, C.axis, C.axis]
  ring

def G (i : Fin (n + 2)) : Set Pt := segment ℝ (C.pos (tag i upper)) (C.pos (tag i lower))
def g (i : Fin (n + 2)) : ℝ := dist (C.pos (tag i upper)) (C.pos (tag i lower))
def h (i : Fin (n + 2)) : ℝ := C.g i / 2

theorem contact_mem_G (i : Fin (n + 2)) : C.contact i ∈ C.G i := by
  cases i using Fin.cases with
  | zero => simp [G, C.start]
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [G, C.finish]
    | cast j =>
      rw [G, tag_gate, tag_gate]
      exact openSegment_subset_segment ℝ _ _ (C.contact_mem j)

@[simp] theorem g_zero : C.g 0 = 0 := by simp [g]
@[simp] theorem g_last : C.g (Fin.last (n + 1)) = 0 := by simp [g]

theorem g_pos (j : Fin n) : 0 < C.g j.castSucc.succ := by
  rw [g, tag_gate, tag_gate]
  exact dist_pos.mpr fun he => ((C.straddle j).2.trans (C.straddle j).1).ne (congrArg y he.symm)

theorem gate_on (j : Fin n) (s : Side) :
    C.pos (.gate j s) ∈ (C.disk j.castSucc).circle ∩ (C.disk j.succ).circle := by
  rw [C.crossing]
  cases s <;> simp

theorem entrance_on (i : Fin (n + 1)) (s : Side) :
    C.pos (tag i.castSucc s) ∈ (C.disk i).circle := by
  cases i using Fin.cases with
  | zero => exact C.source_on
  | succ j => rw [Fin.castSucc_succ, tag_gate]; exact (C.gate_on j s).2

theorem exit_on (i : Fin (n + 1)) (s : Side) :
    C.pos (tag i.succ s) ∈ (C.disk i).circle := by
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, tag_last]; exact C.sink_on
  | cast j => rw [tag_gate]; exact (C.gate_on j s).1

def rail (i : Fin (n + 1)) (s : Side) : ℝ :=
  (C.disk i).radius * ((C.disk i).arcPos s (C.pos (tag i.succ s)) -
    (C.disk i).arcPos s (C.pos (tag i.castSucc s)))

theorem rail_lt_turn (i : Fin (n + 1)) (s : Side) :
    C.rail i s < (C.disk i).radius * (2 * Real.pi) :=
  mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt (Complex.abs_arg_sub_arg_lt _ _))
    (C.disk i).radius_pos

def weight : Edge n → ℝ
  | .rail i s => C.rail i s
  | .rung j => C.g j.castSucc.succ

theorem dist_le_weight (e : Edge n) : dist (C.pos e.left) (C.pos e.right) ≤ C.weight e := by
  cases e with
  | rail i s =>
    exact (C.disk i).chord_le_arc s _ _ (C.entrance_on i s) (C.exit_on i s) (C.ordered i s)
  | rung j => simp [Edge.left, Edge.right, weight, g]

theorem weight_nonneg (e : Edge n) : 0 ≤ C.weight e := dist_nonneg.trans (C.dist_le_weight e)

def P : ℝ := Ladder.P C.weight

theorem L_le_P : C.L ≤ C.P := by
  have h := label_le_P C.weight C.weight_nonneg (fun v => dist (C.pos v) (C.pos .source))
    (fun e => (abs_dist_sub_le _ _ _).trans (C.dist_le_weight e))
  simpa only [L, P, dist_self, sub_zero, dist_comm (C.pos .sink)] using h

def d (i : Fin (n + 2)) : ℝ := railSum C.weight upper i - railSum C.weight lower i

@[simp] theorem d_zero : C.d 0 = 0 := by simp [d, railSum]

theorem d_succ (i : Fin (n + 1)) :
    C.d i.succ = C.d i.castSucc + (C.rail i upper - C.rail i lower) := by
  simp only [d, railSum, Fin.partialSum_succ, weight]
  ring

def IsSigned : Prop :=
  C.d (Fin.last (n + 1)) = 0 ∧ ∀ j : Fin n, |C.d j.castSucc.succ| = C.g j.castSucc.succ

theorem P_eq_mean (hend : C.d (Fin.last (n + 1)) = 0)
    (hg : ∀ j : Fin n, |C.d j.castSucc.succ| ≤ C.g j.castSucc.succ) :
    C.P = ∑ i, (C.rail i upper + C.rail i lower) / 2 := by
  have he := sub_eq_zero.mp hend
  have hp := P_eq_railSum C.weight C.weight_nonneg he hg
  rw [railSum_last] at hp
  rw [railSum_last, railSum_last] at he
  change (∑ i, C.rail i upper) = ∑ i, C.rail i lower at he
  change C.P = ∑ i, C.rail i upper at hp
  rw [hp, ← Finset.sum_div, Finset.sum_add_distrib, ← he, add_self_div_two]

theorem IsSigned.P_eq_mean {C : DiskChain n} (hs : C.IsSigned) :
    C.P = ∑ i, (C.rail i upper + C.rail i lower) / 2 :=
  C.P_eq_mean hs.1 fun j => (hs.2 j).le

theorem P_one (A : DiskChain 0) : A.P = min (A.rail 0 upper) (A.rail 0 lower) := by
  have le (s : Side) : A.P ≤ A.rail 0 s := by
    have h := P_le_railSum A.weight A.weight_nonneg s
    rw [railSum_last, Fin.sum_univ_one] at h
    exact h
  refine le_antisymm (le_min (le upper) (le lower)) ?_
  let m := min (A.rail 0 upper) (A.rail 0 lower)
  have hm : 0 ≤ m := le_min (A.weight_nonneg (.rail 0 upper)) (A.weight_nonneg (.rail 0 lower))
  let f : Tag 0 → ℝ := fun v => if v = .source then 0 else m
  have hf (e : Edge 0) : |f e.left - f e.right| ≤ A.weight e := by
    cases e with
    | rung j => exact Fin.elim0 j
    | rail i s =>
      have hi : i = 0 := by omega
      subst i
      change |(0 : ℝ) - m| ≤ A.rail 0 s
      rw [zero_sub, abs_neg, abs_of_nonneg hm]
      cases s
      · exact min_le_left _ _
      · exact min_le_right _ _
  simpa [P, f, m] using label_le_P A.weight A.weight_nonneg f hf

def normal (i : Fin (n + 2)) : Pt :=
  let a := C.pos (tag i upper)
  let b := C.pos (tag i lower)
  (C.g i)⁻¹ • !₂[y a - y b, x b - x a]

theorem normal_x_pos (j : Fin n) : 0 < x (C.normal j.castSucc.succ) := by
  simp only [normal, tag_gate]
  exact mul_pos (inv_pos.mpr (C.g_pos j)) (sub_pos.mpr ((C.straddle j).2.trans (C.straddle j).1))

theorem norm_normal (j : Fin n) : ‖C.normal j.castSucc.succ‖ = 1 := by
  have len (a b : Pt) : ‖(!₂[y a - y b, x b - x a] : Pt)‖ = dist a b := by
    apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
    rw [← dist_zero_right, dist_sq_coordinates, dist_sq_coordinates]
    simp [x, y]
    ring
  simp only [normal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (C.g_pos j), len]
  exact inv_mul_cancel₀ (C.g_pos j).ne'

def Eligible (i : Fin (n + 1)) : Prop :=
  i ≠ 0 ∧ i ≠ Fin.last n ∧ C.h i.castSucc = C.h i.succ ∧ C.normal i.castSucc = C.normal i.succ

structure Admissible (m : ℕ) (marks : Finset (Fin (n + 1))) : Prop where
  eligible : ∀ i ∈ marks, C.Eligible i
  ordinary : marksᶜ.card ≤ m
  marked : marks.card ≤ 2

theorem admissible_empty : C.Admissible (n + 1) ∅ := by
  constructor <;> simp

theorem Admissible.count_le {C : DiskChain n} {m : ℕ} {marks : Finset (Fin (n + 1))}
    (h : C.Admissible m marks) : n + 1 ≤ m + 2 := by
  simpa only [Finset.card_compl_add_card, Fintype.card_fin] using Nat.add_le_add h.ordinary h.marked

end DiskChain

def ChainInequality (U : ℝ) : Prop := ∀ (n : ℕ) (C : DiskChain n), C.P ≤ U * C.L

def chainRatios (k : ℕ) : Set ℝ :=
  {r | ∃ (n : ℕ) (C : DiskChain n), n + 1 ≤ k ∧ C.P / C.L = r}

def R_n (k : ℕ) : ℝ := sSup (chainRatios k)

def budgetRatios (m : ℕ) : Set ℝ :=
  {r | ∃ (n : ℕ) (C : DiskChain n) (marks : Finset (Fin (n + 1))),
    C.Admissible m marks ∧ C.P / C.L = r}

def B_m (m : ℕ) : ℝ := sSup (budgetRatios m)

theorem strict_chain_of_budgets {U : ℝ}
    (hb : ∀ m, 1 ≤ m → BddAbove (budgetRatios m)) (hu : ∀ m, 1 ≤ m → B_m m < U)
    {n : ℕ} (C : DiskChain n) : C.P < U * C.L := by
  have hmem : C.P / C.L ∈ budgetRatios (n + 1) := ⟨n, C, ∅, C.admissible_empty, rfl⟩
  exact (div_lt_iff₀ C.L_pos).mp
    ((le_csSup (hb _ (Nat.succ_pos n)) hmem).trans_lt (hu _ (Nat.succ_pos n)))

end DelaunayChains
