module

public import DelaunayStretch.LowerBound.FrozenTransport
public import DelaunayStretch.NumericInterface.RailResidual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Calibration

variable (R : ODERootData) {n : ℕ}

def prefixMesh (n : ℕ) : FrozenMesh R n where
  a := -R.D
  b := R.q
  u := R.D
  left := le_rfl
  right := R.q_mem.2
  ordered := R.phase_order.1
  input := Ioo_subset_Ioc_self R.D_mem
  output := (R.strictAnti_cycleWidth.antitone (Nat.zero_le n)).trans_eq R.cycleWidth_zero

def switchRadius (j : ℕ) : ℝ := (railFlow R.sigma R.q (R.cycleWidth j) R.p).switchRadius R.s

theorem switch_output (j : ℕ) :
    (railFlow R.sigma R.q (R.cycleWidth j) R.p).nextWidth R.s R.t = R.cycleWidth (j + 1) := by
  rw [railFlow_eq_scale, RailState.nextWidth_scale, R.cycleWidth_succ]
  rfl

theorem switch_output_eq (j : ℕ) : R.cycleWidth (j + 1) = switchRadius R j * R.t := by
  rw [← switch_output, switchRadius, RailState.nextWidth, RailState.switchRadius, div_mul_eq_mul_div]

theorem switch_width_lt (j : ℕ) :
    R.cycleWidth (j + 1) < railWidth R.sigma R.q (R.cycleWidth j) R.p := by
  rw [← switch_output, RailState.nextWidth, mul_div_assoc]
  exact mul_lt_of_lt_one_right (railWidth_pos _ _ _ (R.cycleWidth_pos j))
    (R.ratio_mem.2.trans (by norm_num))

def cycleMesh (j : Fin n) : FrozenMesh R n where
  a := R.q
  b := R.p
  u := R.cycleWidth j
  left := R.q_mem.1
  right := le_rfl
  ordered := R.phase_order.2.1
  input := Ioo_subset_Ioc_self (R.cycleWidth_mem j)
  output := (R.strictAnti_cycleWidth.antitone (Nat.succ_le_of_lt j.isLt)).trans
    (switch_width_lt R j).le

def meshes (n : ℕ) : Fin (n + 1) → FrozenMesh R n :=
  Fin.cases (prefixMesh R n) (cycleMesh R)

def cellCount (n : ℕ) : ℕ := ∑ j, (meshes R n j).count

theorem total_phase_le (n : ℕ) :
    (∑ j, ∑ i ∈ Finset.range (meshes R n j).count,
      ((meshes R n j).node (i + 1) - (meshes R n j).node i)) ≤ (n : ℝ) + 1 := by
  simp only [FrozenMesh.sum_steps]
  exact (Finset.sum_le_sum fun j _ => (meshes R n j).span_lt_one.le).trans_eq (by simp)

def rightRoot : RailState := ⟨R.D, R.D, 0, 0, -(sin R.D) ^ 2⟩

def advance (j : ℕ) (u v : RailState) : RailState :=
  ⟨v.z, v.h, u.H + v.H, u.X + v.X, u.Y + (-1) ^ j * v.Y⟩

def switchFlow (j : ℕ) : RailState :=
  let r := switchRadius R j
  ⟨R.t, R.cycleWidth (j + 1), r * (arcsin R.s - arcsin R.t),
    r * (d R.t * cos (-R.q) - d R.s * cos R.p),
    r * (d R.t * sin (-R.q) - d R.s * sin R.p)⟩

structure TransportError (f r : RailState) (E : ℝ) : Prop where
  mean : |f.H - r.H| ≤ E
  x : |f.X - r.X| ≤ E
  y : |f.Y - r.Y| ≤ E

namespace TransportError

variable {f r g s : RailState} {E F : ℝ}

theorem refl (v : RailState) : TransportError v v 0 := by
  constructor <;> simp

theorem mono (h : TransportError f r E) (hEF : E ≤ F) : TransportError f r F :=
  ⟨h.mean.trans hEF, h.x.trans hEF, h.y.trans hEF⟩

theorem append (h : TransportError f r E) (j : ℕ) (k : TransportError g s F) :
    TransportError (advance j f g) (advance j r s) (E + F) := by
  constructor <;> simp only [advance, add_sub_add_comm] <;>
    refine (abs_add_le _ _).trans ?_
  · exact add_le_add h.mean k.mean
  · exact add_le_add h.x k.x
  · rw [← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
    exact add_le_add h.y k.y

end TransportError

def errorRate (n : ℕ) : ℝ := 2400 * freezeDelta n (R.cycleWidth n)

theorem errorRate_pos (n : ℕ) : 0 < errorRate R n :=
  mul_pos (by norm_num) (freezeDelta_pos n (R.cycleWidth_pos n))

namespace FrozenMesh

variable {R} (M : FrozenMesh R n) {i : ℕ} {θ : ℝ}

def frozenEnd : RailState := M.nodeFlow M.count
def refEnd : RailState := M.refFlow M.b

theorem end_width : M.frozenEnd.h = M.refEnd.h := by
  change M.width (M.node M.count) = M.width M.b
  rw [M.node_count]

def partialFlow (i : ℕ) (θ : ℝ) : RailState :=
  advance 0 (M.nodeFlow i) (M.cellFlow i θ)

@[simp] theorem partialFlow_left (i : ℕ) :
    M.partialFlow i (M.node i) = { M.nodeFlow i with z := M.control i (M.node i) } := by
  simp [partialFlow, advance, nodeFlow]

@[simp] theorem partialFlow_right (i : ℕ) :
    M.partialFlow i (M.node (i + 1)) = M.nodeFlow (i + 1) := by
  rw [partialFlow, ← M.railCell_nodeFlow]
  simp [advance, railCell, RailState.increment]

private theorem abs_node_sub_le (a b : ℕ → ℝ) (h₀ : a 0 = b 0) (m : ℕ) :
    |a m - b m| ≤ ∑ k ∈ Finset.range m, |(a (k + 1) - a k) - (b (k + 1) - b k)| := by
  refine le_trans ?_ (Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_range_sub,
    h₀, sub_sub_sub_cancel_right]

variable (C : LowerNumericCertificate R)
include C

theorem node_error (hi : i ≤ M.count) :
    TransportError (M.nodeFlow i) (M.refNode i) (errorRate R n * (M.node i - M.a)) := by
  obtain ⟨hH, hX, hY⟩ := M.sum_cell_errors C hi
  refine ⟨(abs_node_sub_le (fun k => (M.nodeFlow k).H) (fun k => (M.refNode k).H) ?_ i).trans hH,
    (abs_node_sub_le (fun k => (M.nodeFlow k).X) (fun k => (M.refNode k).X) ?_ i).trans hX,
    (abs_node_sub_le (fun k => (M.nodeFlow k).Y) (fun k => (M.refNode k).Y) ?_ i).trans hY⟩ <;>
    simp [nodeFlow, refNode, refFlow]

theorem end_error :
    TransportError M.frozenEnd M.refEnd (errorRate R n * (M.b - M.a)) := by
  simpa only [frozenEnd, refEnd, refNode, node_count] using M.node_error C le_rfl

theorem partial_error (hi : i < M.count) (hθ : θ ∈ Icc (M.node i) (M.node (i + 1))) :
    TransportError (M.partialFlow i θ) (M.refFlow θ) (errorRate R n * (θ - M.a)) := by
  obtain ⟨hH, hX, hY⟩ := M.cell_error C hi hθ
  have hc : TransportError (M.cellFlow i θ) ((M.refNode i).increment (M.refFlow θ))
      (errorRate R n * (θ - M.node i)) := ⟨hH, hX, hY⟩
  have h := (M.node_error C hi.le).append 0 hc
  rw [← mul_add, sub_add_sub_cancel', show advance 0 (M.refNode i)
      ((M.refNode i).increment (M.refFlow θ)) = M.refFlow θ by
        simp [advance, RailState.increment]] at h
  exact h

end FrozenMesh

theorem switch_widths (j : Fin n) :
    (cycleMesh R j).frozenEnd.h = switchRadius R j * R.s ∧
    (cycleMesh R j).refEnd.h = switchRadius R j * R.s ∧
    (switchFlow R j).h = switchRadius R j * R.t := by
  rw [FrozenMesh.end_width, switchRadius, RailState.switchRadius,
    div_mul_cancel₀ _ R.s_mem.1.ne']
  exact ⟨rfl, rfl, switch_output_eq R j⟩

def restart (flow : FrozenMesh R n → RailState) : Fin (n + 1) → RailState :=
  Fin.induction (motive := fun _ => RailState)
    (advance 0 (rightRoot R) (flow (prefixMesh R n)))
    (fun j u => advance j (advance j u (flow (cycleMesh R j))) (switchFlow R j))

@[simp] theorem restart_zero (flow : FrozenMesh R n → RailState) :
    restart R flow 0 = advance 0 (rightRoot R) (flow (prefixMesh R n)) := by
  simp [restart]

theorem restart_succ (flow : FrozenMesh R n → RailState) (j : Fin n) :
    restart R flow j.succ = advance j
      (advance j (restart R flow j.castSucc) (flow (cycleMesh R j))) (switchFlow R j) := by
  rw [restart, Fin.induction_succ]

theorem restart_widths (k : Fin (n + 1)) :
    (restart R FrozenMesh.frozenEnd k).h = R.cycleWidth k ∧
    (restart R FrozenMesh.refEnd k).h = R.cycleWidth k := by
  cases k using Fin.cases with
  | zero =>
    rw [restart_zero, restart_zero, Fin.val_zero, R.cycleWidth_zero]
    exact ⟨(prefixMesh R n).end_width, rfl⟩
  | succ j =>
    rw [restart_succ, restart_succ]
    exact ⟨rfl, rfl⟩

def onMesh (flow : FrozenMesh R n → RailState) (k : Fin (n + 1)) (v : RailState) : RailState :=
  Fin.cases (advance 0 (rightRoot R) v)
    (fun j => advance j (restart R flow j.castSucc) v) k

@[simp] theorem onMesh_zero (flow : FrozenMesh R n → RailState) (v : RailState) :
    onMesh R flow 0 v = advance 0 (rightRoot R) v := rfl

@[simp] theorem onMesh_succ (flow : FrozenMesh R n → RailState) (j : Fin n) (v : RailState) :
    onMesh R flow j.succ v = advance j (restart R flow j.castSucc) v := rfl

def phaseThrough (j : ℕ) : ℝ := R.q - -R.D + j * (R.p - R.q)

theorem phaseThrough_succ (j : ℕ) :
    phaseThrough R (j + 1) = phaseThrough R j + (R.p - R.q) := by
  simp only [phaseThrough, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

theorem phaseThrough_budget (k : Fin (n + 1)) :
    errorRate R n * phaseThrough R k ≤ freezeBudget n (R.cycleWidth n) := by
  have h := total_phase_le R n
  simp only [FrozenMesh.sum_steps, Fin.sum_univ_succ, meshes, Fin.cases_zero, Fin.cases_succ,
    prefixMesh, cycleMesh, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have hk : (k : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
  have hp : phaseThrough R k ≤ (n : ℝ) + 1 :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr R.q_mem.2)) _).trans h
  exact (mul_le_mul_of_nonneg_left hp (errorRate_pos R n).le).trans_eq (mul_right_comm _ _ _)

def referenceWing (n : ℕ) : RailState := restart R FrozenMesh.refEnd (Fin.last n)

def frozenWing (n : ℕ) : RailState := restart R FrozenMesh.frozenEnd (Fin.last n)

def frozenInitialBlock (hn : 0 < n) : RailState :=
  advance 0 (prefixMesh R n).frozenEnd (cycleMesh R ⟨0, hn⟩).frozenEnd

theorem initial_ref_eq (hn : 0 < n) :
    advance 0 (prefixMesh R n).refEnd (cycleMesh R ⟨0, hn⟩).refEnd =
      railFlow R.sigma (-R.D) R.D R.p := by
  change advance 0 (railFlow R.sigma (-R.D) R.D R.q)
    (railFlow R.sigma R.q (R.cycleWidth 0) R.p) = _
  rw [railFlow_split R.ode (left_mem_Icc.mpr R.neg_D_le_p) R.q_mem
    (right_mem_Icc.mpr R.neg_D_le_p) R.D, R.cycleWidth_zero, railFlow_eq_scale R.sigma R.q]
  simp [advance, RailState.followedBy, RailState.scale]

variable {R} (C : LowerNumericCertificate R)
include C

theorem initial_block_error (hn : 0 < n) :
    BlockError (frozenInitialBlock R hn) (railFlow R.sigma (-R.D) R.D R.p)
      n (R.cycleWidth n) := by
  let j : Fin n := ⟨0, hn⟩
  have h := ((prefixMesh R n).end_error C).append 0 ((cycleMesh R j).end_error C)
  rw [← mul_add] at h
  have hb := phaseThrough_budget R j.succ
  change errorRate R n * phaseThrough R 1 ≤ _ at hb
  rw [phaseThrough, Nat.cast_one, one_mul] at hb
  have he := h.mono hb
  rw [← initial_ref_eq R hn]
  exact ⟨(cycleMesh R j).end_width, he.mean, he.x, he.y⟩

theorem restart_error (k : Fin (n + 1)) :
    TransportError (restart R FrozenMesh.frozenEnd k) (restart R FrozenMesh.refEnd k)
      (errorRate R n * phaseThrough R k) := by
  induction k using Fin.induction with
  | zero =>
    have h := (TransportError.refl (rightRoot R)).append 0 ((prefixMesh R n).end_error C)
    rw [zero_add] at h
    rw [restart_zero, restart_zero, Fin.val_zero, phaseThrough, Nat.cast_zero, zero_mul, add_zero]
    exact h
  | succ j ih =>
    have h := (ih.append j ((cycleMesh R j).end_error C)).append j
      (TransportError.refl (switchFlow R j))
    rw [add_zero, ← mul_add, Fin.val_castSucc] at h
    rw [restart_succ, restart_succ, Fin.val_succ, phaseThrough_succ]
    exact h

theorem onMesh_error (k : Fin (n + 1)) {f r : RailState}
    (h : TransportError f r (errorRate R n * ((meshes R n k).b - (meshes R n k).a))) :
    TransportError (onMesh R FrozenMesh.frozenEnd k f) (onMesh R FrozenMesh.refEnd k r)
      (freezeBudget n (R.cycleWidth n)) := by
  refine TransportError.mono ?_ (phaseThrough_budget R k)
  cases k using Fin.cases with
  | zero =>
    have he := (TransportError.refl (rightRoot R)).append 0 h
    rw [zero_add] at he
    rw [Fin.val_zero, phaseThrough, Nat.cast_zero, zero_mul, add_zero]
    exact he
  | succ j =>
    have he := (restart_error C j.castSucc).append j h
    rw [← mul_add, Fin.val_castSucc] at he
    rw [Fin.val_succ, phaseThrough_succ]
    exact he

theorem gate_error (k : Fin (n + 1)) {i : ℕ} {θ : ℝ}
    (hi : i < (meshes R n k).count)
    (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1))) :
    let M := meshes R n k
    TransportError (onMesh R FrozenMesh.frozenEnd k (M.partialFlow i θ))
      (onMesh R FrozenMesh.refEnd k (M.refFlow θ)) (freezeBudget n (R.cycleWidth n)) := by
  intro M
  exact onMesh_error C k ((M.partial_error C hi hθ).mono (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (M.cell_subset hi hθ).2 _) (errorRate_pos R n).le))

theorem restart_block_error (k : Fin (n + 1)) :
    BlockError (restart R FrozenMesh.frozenEnd k) (restart R FrozenMesh.refEnd k)
      n (R.cycleWidth n) := by
  obtain ⟨hf, hr⟩ := restart_widths R k
  have h := (restart_error C k).mono (phaseThrough_budget R k)
  exact ⟨hf.trans hr.symm, h.mean, h.x, h.y⟩

theorem wing_block_error (n : ℕ) :
    BlockError (frozenWing R n) (referenceWing R n) n (R.cycleWidth n) :=
  restart_block_error C (Fin.last n)

end DelaunayStretch.LowerBound
