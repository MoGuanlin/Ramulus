module

public import DelaunayDirect.WeakPrice.IntegratedErrors.Definitions
import Mathlib.Order.Fin.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set MeasureTheory

namespace Grid

variable {n : ℕ}

abbrev Node (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Fin (n + 1)
abbrev Cell (n : ℕ) := Fin n × Fin n × Fin n

def unitNode (i : Fin (n + 1)) : ℝ := (i.val : ℝ) / n

def labelNode (j : Fin (n + 1)) : ℝ := 2 * unitNode j - 1

@[simp] theorem unitNode_zero : unitNode (0 : Fin (n + 1)) = 0 := by simp [unitNode]

theorem unitNode_last (hn : 0 < n) : unitNode (Fin.last n) = 1 := by
  simp [unitNode, hn.ne']

@[simp] theorem labelNode_zero : labelNode (0 : Fin (n + 1)) = -1 := by simp [labelNode]

theorem labelNode_last (hn : 0 < n) : labelNode (Fin.last n) = 1 := by
  norm_num [labelNode, unitNode_last hn]

theorem unitNode_mem (hn : 0 < n) (i : Fin (n + 1)) : unitNode i ∈ Icc 0 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  exact ⟨div_nonneg (by positivity) hn'.le,
    (div_le_one hn').mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))⟩

theorem labelNode_mem (hn : 0 < n) (j : Fin (n + 1)) : labelNode j ∈ Icc (-1) 1 := by
  obtain ⟨hl, hu⟩ := unitNode_mem hn j
  unfold labelNode
  constructor <;> linarith

theorem unitNode_step (i : Fin n) : unitNode i.succ - unitNode i.castSucc = 1 / (n : ℝ) := by
  simp only [unitNode, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

theorem labelNode_step (i : Fin n) : labelNode i.succ - labelNode i.castSucc = 2 / (n : ℝ) := by
  rw [labelNode, labelNode, sub_sub_sub_cancel_right, ← mul_sub, unitNode_step, mul_one_div]

theorem strictMono_unitNode (n : ℕ) : StrictMono (unitNode (n := n)) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => sub_pos.mp ?_
  rw [unitNode_step]
  exact one_div_pos.mpr (Nat.cast_pos.mpr i.pos)

theorem strictMono_labelNode (n : ℕ) : StrictMono (labelNode (n := n)) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => sub_pos.mp ?_
  rw [labelNode_step]
  exact div_pos zero_lt_two (Nat.cast_pos.mpr i.pos)

theorem unitNode_rev (hn : 0 < n) (i : Fin (n + 1)) : unitNode i.rev = 1 - unitNode i := by
  simp only [unitNode, Fin.val_rev, Nat.cast_sub i.isLt, Nat.cast_succ]
  field_simp
  ring

theorem labelNode_rev (hn : 0 < n) (j : Fin (n + 1)) : labelNode j.rev = -labelNode j := by
  rw [labelNode, labelNode, unitNode_rev hn]
  ring

def cellBox (C : Cell n) : Set Params :=
  Icc (unitNode C.1.castSucc) (unitNode C.1.succ) ×ˢ
    Icc (labelNode C.2.1.castSucc) (labelNode C.2.1.succ) ×ˢ
    Icc (unitNode C.2.2.castSucc) (unitNode C.2.2.succ)

theorem measurableSet_cellBox (C : Cell n) : MeasurableSet (cellBox C) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

def unitCenter (i : Fin n) : ℝ := (i.val + 1 / 2 : ℝ) / n

def cellCenter (C : Cell n) : Params :=
  (unitCenter C.1, 2 * unitCenter C.2.1 - 1, unitCenter C.2.2)

theorem cellBox_subset_Q (C : Cell n) : cellBox C ⊆ Q := by
  have hu := unitNode_mem C.1.pos
  have hk := labelNode_mem C.1.pos
  exact prod_mono (Icc_subset_Icc (hu _).1 (hu _).2)
    (prod_mono (Icc_subset_Icc (hk _).1 (hk _).2) (Icc_subset_Icc (hu _).1 (hu _).2))

theorem exists_interval (hn : 0 < n) {x : Fin (n + 1) → ℝ} (hx : Monotone x)
    (y : ℝ) (hy : y ∈ Icc (x 0) (x (Fin.last n))) :
    ∃ i : Fin n, y ∈ Icc (x i.castSucc) (x i.succ) := by
  rcases hy.1.eq_or_lt with he | hl
  · let i : Fin n := ⟨0, hn⟩
    exact ⟨i, he.le, he.ge.trans (hx i.castSucc_le_succ)⟩
  by_contra h
  have hlt : ∀ j, x j < y := by
    intro j
    induction j using Fin.induction with
    | zero => exact hl
    | succ i ih => exact lt_of_not_ge fun hu => h ⟨i, ih.le, hu⟩
  exact (hlt _).not_ge hy.2

theorem exists_cellBox (hn : 0 < n) {P : Params} (hP : P ∈ Q) : ∃ C : Cell n, P ∈ cellBox C := by
  have hu := exists_interval hn (strictMono_unitNode n).monotone
  have hk := exists_interval hn (strictMono_labelNode n).monotone
  simp only [unitNode_zero, unitNode_last hn] at hu
  simp only [labelNode_zero, labelNode_last hn] at hk
  obtain ⟨i, hi⟩ := hu _ hP.1
  obtain ⟨j, hj⟩ := hk _ hP.2.1
  obtain ⟨h, hh⟩ := hu _ hP.2.2
  exact ⟨(i, j, h), hi, hj, hh⟩

theorem unitCenter_mem (i : Fin n) :
    unitCenter i ∈ Icc (unitNode i.castSucc) (unitNode i.succ) := by
  simp only [unitCenter, unitNode, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  constructor <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n) <;> linarith

theorem cellCenter_mem_cellBox (C : Cell n) : cellCenter C ∈ cellBox C := by
  refine ⟨unitCenter_mem _, ?_, unitCenter_mem _⟩
  obtain ⟨hl, hu⟩ := unitCenter_mem C.2.1
  simp only [cellCenter, labelNode, mem_Icc]
  constructor <;> linarith

theorem cellCenter_mem_Q (C : Cell n) : cellCenter C ∈ Q :=
  cellBox_subset_Q C (cellCenter_mem_cellBox C)

def cellVolume (n : ℕ) : ℝ := 2 / (n : ℝ) ^ 3

theorem cellVolume_pos (hn : 0 < n) : 0 < cellVolume n := by
  unfold cellVolume
  positivity

theorem volume_real_cellBox (C : Cell n) : volume.real (cellBox C) = cellVolume n := by
  have h₁ : 0 ≤ 1 / (n : ℝ) := by positivity
  have h₂ : 0 ≤ 2 / (n : ℝ) := by positivity
  simp only [cellBox, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc,
    unitNode_step, labelNode_step, max_eq_left h₁, max_eq_left h₂, cellVolume]
  ring

theorem sum_cellVolume (hn : 0 < n) : ∑ _C : Cell n, cellVolume n = 2 := by
  simp only [Finset.sum_const, Finset.card_univ, Cell, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, cellVolume]
  field_simp

def forwardSlope (x g : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  (g i.succ - g i.castSucc) / (x i.succ - x i.castSucc)

theorem secants_of_forwardSlope {x g : Fin (n + 1) → ℝ} (hx : StrictMono x) {lo hi : ℝ}
    (hs : ∀ i, forwardSlope x g i ∈ Icc lo hi) {a b : Fin (n + 1)} (hab : a ≤ b) :
    g b - g a ∈ Icc (lo * (x b - x a)) (hi * (x b - x a)) := by
  have hpos (i : Fin n) := sub_pos.mpr (hx i.castSucc_lt_succ)
  have hl : Monotone (fun i => g i - lo * x i) := by
    refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    linarith only [(le_div_iff₀ (hpos i)).mp (hs i).1]
  have hu : Monotone (fun i => hi * x i - g i) := by
    refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    linarith only [(div_le_iff₀ (hpos i)).mp (hs i).2]
  constructor <;> linarith only [hl hab, hu hab]

variable (F : Node n → ℝ)

def tSlope (i : Fin n) (j h : Fin (n + 1)) : ℝ :=
  forwardSlope unitNode (fun a => F (a, j, h)) i

def kSlope (i : Fin (n + 1)) (j : Fin n) (h : Fin (n + 1)) : ℝ :=
  forwardSlope labelNode (fun b => F (i, b, h)) j

def zSlope (i j : Fin (n + 1)) (h : Fin n) : ℝ :=
  forwardSlope unitNode (fun d => F (i, j, d)) h

abbrev Corner := Bool × Bool × Bool
abbrev EdgeChoice := Bool × Bool

def endpoint (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ

def corner (C : Cell n) (a : Corner) : Node n :=
  (endpoint C.1 a.1, endpoint C.2.1 a.2.1, endpoint C.2.2 a.2.2)

def cellT (C : Cell n) (b : EdgeChoice) : ℝ :=
  tSlope F C.1 (endpoint C.2.1 b.1) (endpoint C.2.2 b.2)

def cellK (C : Cell n) (b : EdgeChoice) : ℝ :=
  kSlope F (endpoint C.1 b.1) C.2.1 (endpoint C.2.2 b.2)

def cellZ (C : Cell n) (b : EdgeChoice) : ℝ :=
  zSlope F (endpoint C.1 b.1) (endpoint C.2.1 b.2) C.2.2

def direction (u : ℝ) : ℝ × ℝ := (2 * u / (1 + u ^ 2), (1 - u ^ 2) / (1 + u ^ 2))

def sampleParam (r : Fin (2 * n + 1)) : ℝ := (r.val - (n : ℝ)) / n

def sampleDirection (r : Fin (2 * n + 1)) : ℝ × ℝ := direction (sampleParam r)

theorem direction_mem {u : ℝ} (hu : u ∈ Icc (-1) 1) : direction u ∈ upperSemicircle := by
  have hd : 0 < 1 + u ^ 2 := by positivity
  refine ⟨?_, div_nonneg (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one u).mpr (abs_le.mpr hu))) hd.le⟩
  dsimp only [direction]
  field_simp
  ring

theorem sampleParam_mem (hn : 0 < n) (r : Fin (2 * n + 1)) : sampleParam r ∈ Icc (-1) 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : (r.val : ℝ) ≤ 2 * n := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  rw [sampleParam, mem_Icc, le_div_iff₀ hn', div_le_iff₀ hn']
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r.val]

theorem sampleDirection_mem (hn : 0 < n) (r : Fin (2 * n + 1)) :
    sampleDirection r ∈ upperSemicircle :=
  direction_mem (sampleParam_mem hn r)

end Grid

open Grid

structure NodalLaws {n : ℕ} (F : Node n → ℝ) (V : ℝ) : Prop where
  price : V ∈ Icc 1 2
  left : ∀ i j, F (i, j, 0) = 0
  right : ∀ i j, F (i, j, Fin.last n) = labelNode j
  reverse : ∀ i j h, F (i, j, h) = labelNode j + F (i, j.rev, h.rev)
  k_slope : ∀ i j h, kSlope F i j h ∈ Icc 0 1
  z_slope : ∀ i j h, zSlope F i j h ∈ Icc (-V) V

namespace NodalLaws

variable {n : ℕ} {F : Node n → ℝ} {V : ℝ}

theorem z_secants (hf : NodalLaws F V) (i j : Fin (n + 1)) {a b : Fin (n + 1)} (hab : a ≤ b) :
    |F (i, j, b) - F (i, j, a)| ≤ V * (unitNode b - unitNode a) := by
  rw [abs_le, ← neg_mul]
  exact secants_of_forwardSlope (g := fun h => F (i, j, h)) (strictMono_unitNode n)
    (hf.z_slope i j) hab

theorem abs_le_two (hf : NodalLaws F V) (hn : 0 < n) (a : Node n) : |F a| ≤ 2 := by
  have hz := hf.z_secants a.1 a.2.1 (Fin.zero_le a.2.2)
  rw [hf.left, unitNode_zero, sub_zero, sub_zero] at hz
  have hv : 0 ≤ V := zero_le_one.trans hf.price.1
  exact hz.trans ((mul_le_of_le_one_right hv (unitNode_mem hn _).2).trans hf.price.2)

end NodalLaws

structure Trial (m : ℕ) where
  V : ℝ
  values : Node (m ^ 2) → ℝ
  s : Cell (m ^ 2) → ℝ
  monoSlack : Cell (m ^ 2) → ℝ

variable {m : ℕ}

namespace Trial

def J (p : Trial m) : ℝ := ∑ C, cellVolume (m ^ 2) * (p.s C + p.monoSlack C)

structure Feasible (p : Trial m) : Prop extends NodalLaws p.values p.V where
  level : 2 ≤ m
  s_nonneg : ∀ C, 0 ≤ p.s C
  monoSlack_nonneg : ∀ C, 0 ≤ p.monoSlack C
  neg_t_le : ∀ C b, -cellT p.values C b ≤ p.monoSlack C
  test : ∀ (C : Cell (m ^ 2)) (a : Corner) (b d e : EdgeChoice) (r : Fin (2 * m ^ 2 + 1)),
    H (sampleDirection r) (cellCenter C) (p.values (corner C a))
      (cellT p.values C b) (cellK p.values C d) (cellZ p.values C e) p.V ≤ p.s C

structure Capped (p : Trial m) : Prop extends Feasible p where
  cap : p.J ≤ 10 ^ 4 / (m : ℝ)

variable {p : Trial m}

theorem Feasible.grid_pos (hp : p.Feasible) : 0 < m ^ 2 :=
  pow_pos (lt_of_lt_of_le (by decide : 0 < 2) hp.level) _

theorem Feasible.term_nonneg (hp : p.Feasible) (C : Cell (m ^ 2)) :
    0 ≤ cellVolume (m ^ 2) * (p.s C + p.monoSlack C) :=
  mul_nonneg (cellVolume_pos hp.grid_pos).le (add_nonneg (hp.s_nonneg C) (hp.monoSlack_nonneg C))

theorem Feasible.J_nonneg (hp : p.Feasible) : 0 ≤ p.J :=
  Finset.sum_nonneg fun C _ => hp.term_nonneg C

theorem Feasible.term_le_J (hp : p.Feasible) (C : Cell (m ^ 2)) :
    cellVolume (m ^ 2) * (p.s C + p.monoSlack C) ≤ p.J :=
  Finset.single_le_sum (fun D _ => hp.term_nonneg D) (Finset.mem_univ C)

theorem Capped.slack_sum_le (hp : p.Capped) (C : Cell (m ^ 2)) :
    p.s C + p.monoSlack C ≤ (10 ^ 4 / (m : ℝ)) / cellVolume (m ^ 2) := by
  rw [le_div_iff₀ (cellVolume_pos hp.toFeasible.grid_pos), mul_comm]
  exact (hp.toFeasible.term_le_J C).trans hp.cap

end Trial

def cappedPrices (m : ℕ) : Set ℝ := {V | ∃ p : Trial m, p.Capped ∧ p.V = V}

def ν (m : ℕ) : ℝ := sInf (cappedPrices m)

theorem one_mem_lowerBounds_cappedPrices (m : ℕ) : 1 ∈ lowerBounds (cappedPrices m) := by
  rintro _ ⟨p, hp, rfl⟩
  exact hp.price.1

end DelaunayDirect.WeakPrice.IntegratedErrors
