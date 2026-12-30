module

public import DelaunayStretch.LowerBound.FrozenWing
public import DelaunayStretch.NumericInterface.RailEnclosures
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Calibration

variable (R : ODERootData) {n i : ℕ} {θ : ℝ}

theorem hasDerivAt_queryHeight (hθ : θ ∈ Icc (-R.D) R.p) :
    HasDerivAt R.queryHeight
      ((R.queryHeight θ - d (R.sigma θ) * cos θ) / R.sigma θ - sin θ / d (R.sigma θ)) θ := by
  have h := R.ode θ hθ
  have hFx := hasDerivAt_Fx_comp R.U_star (hasDerivAt_id' θ) h.2.2 h.1
  have hz : HasDerivAt (fun t => -Fx R.U_star t (R.sigma t))
      ((-Fx R.U_star θ (R.sigma θ) - Fθ R.U_star θ (R.sigma θ)) / R.sigma θ) θ := by
    refine hFx.neg.congr_deriv ?_
    rw [eq_div_iff h.1.1.ne']
    linear_combination characteristic_identity R.U_star θ h.1 h.2.1.ne
  refine (hz.div_const R.U_star).congr_deriv ?_
  rw [ODERootData.queryHeight, ODERootData.queryHeightAt, Fθ]
  field_simp [R.U_star_pos.ne', h.1.1.ne', (d_pos h.1).ne']
  ring

namespace FrozenMesh

variable {R} (M : FrozenMesh R n)

theorem ref_query (hθ : θ ∈ Icc M.a M.b) :
    (M.refFlow θ).Y + (M.refFlow θ).h * R.queryHeight θ = M.u * R.queryHeight M.a := by
  have hd (t : ℝ) (ht : t ∈ Icc (-R.D) R.p) :
      HasDerivWithinAt (fun x => (M.refFlow x).Y + (M.refFlow x).h * R.queryHeight x)
        0 (Icc (-R.D) R.p) t := by
    obtain ⟨_, hh, _, _, hY⟩ := railFlow_equations R.ode M.start_mem M.u ht
    have hz := (hasDerivAt_queryHeight R ht).hasDerivWithinAt (s := Icc (-R.D) R.p)
    refine (hY.fun_add (hh.fun_mul hz)).congr_deriv ?_
    simp only [railFlow, div_eq_mul_inv]
    ring
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun _ _ => (norm_zero (E := ℝ)).le) M.start_mem (M.domain hθ)
  simpa only [refFlow, railFlow_start, zero_add, zero_mul, norm_le_zero_iff, sub_eq_zero] using he

theorem advance_ref_query (j : ℕ) (v : RailState)
    (hv : R.y₀ - v.Y = (-1) ^ j * M.u * R.queryHeight M.a) (hθ : θ ∈ Icc M.a M.b) :
    R.y₀ - (advance j v (M.refFlow θ)).Y =
      (-1) ^ j * (M.refFlow θ).h * R.queryHeight θ := by
  simp only [advance, ← sub_sub, hv, mul_assoc, ← mul_sub]
  rw [← M.ref_query hθ, add_sub_cancel_left]

end FrozenMesh

theorem rightRoot_query :
    R.y₀ - (rightRoot R).Y = (-1 : ℝ) ^ 0 * R.D * R.queryHeight (-R.D) := by
  simp [rightRoot, ODERootData.y₀]

theorem switchFlow_query (j : Fin n) :
    (switchFlow R j).Y = (cycleMesh R j).refEnd.h * R.queryHeight R.p +
      R.cycleWidth (j + 1) * R.queryHeight R.q := by
  rw [(switch_widths R j).2.1, switch_output_eq]
  simp only [switchFlow, R.switch_query_balance, mul_add, mul_assoc]

theorem restart_query (k : Fin (n + 1)) :
    R.y₀ - (restart R FrozenMesh.refEnd k).Y =
      (-1) ^ k.val * R.cycleWidth k * R.queryHeight R.q := by
  induction k using Fin.induction with
  | zero =>
    rw [restart_zero, Fin.val_zero, R.cycleWidth_zero]
    exact (prefixMesh R n).advance_ref_query 0 (rightRoot R) (rightRoot_query R)
      (right_mem_Icc.mpr R.phase_order.1.le)
  | succ j ih =>
    let v := restart R FrozenMesh.refEnd j.castSucc
    have hp : R.y₀ - (advance j v (cycleMesh R j).refEnd).Y =
        (-1) ^ j.val * (cycleMesh R j).refEnd.h * R.queryHeight R.p :=
      (cycleMesh R j).advance_ref_query j v ih (right_mem_Icc.mpr R.q_mem.2)
    rw [restart_succ, Fin.val_succ, pow_succ]
    change R.y₀ - ((advance j v (cycleMesh R j).refEnd).Y + (-1) ^ j.val * (switchFlow R j).Y) = _
    rw [← sub_sub, hp, switchFlow_query]
    ring

theorem referenceWing_query (n : ℕ) :
    R.y₀ - (referenceWing R n).Y = (-1) ^ n * R.cycleWidth n * R.queryHeight R.q :=
  restart_query R (Fin.last n)

def meshSign (k : Fin (n + 1)) : ℝ := (-1) ^ (k.val - 1)

@[simp] theorem abs_meshSign (k : Fin (n + 1)) : |meshSign k| = 1 :=
  abs_neg_one_pow _

@[simp] theorem onMesh_width (flow : FrozenMesh R n → RailState) (k : Fin (n + 1))
    (v : RailState) : (onMesh R flow k v).h = v.h := by
  cases k using Fin.cases <;> rfl

theorem reference_gate_query (k : Fin (n + 1))
    (hθ : θ ∈ Icc (meshes R n k).a (meshes R n k).b) :
    let M := meshes R n k
    R.y₀ - (onMesh R FrozenMesh.refEnd k (M.refFlow θ)).Y =
      meshSign k * M.width θ * R.queryHeight θ := by
  cases k using Fin.cases with
  | zero => exact (prefixMesh R n).advance_ref_query 0 (rightRoot R) (rightRoot_query R) hθ
  | succ j =>
    exact (cycleMesh R j).advance_ref_query j (restart R FrozenMesh.refEnd j.castSucc)
      (restart_query R j.castSucc) hθ

def normalizedHeight (e : ℝ) (v : RailState) : ℝ := (R.y₀ - v.Y) / (e * v.h)

def CrossesQuery (v : RailState) (θ : ℝ) : Prop :=
  R.y₀ ∈ Ioo (v.Y - v.h * cos θ) (v.Y + v.h * cos θ)

theorem crossesQuery_iff {v : RailState} {e : ℝ} (he : |e| = 1) (hv : 0 < v.h) :
    CrossesQuery R v θ ↔ |normalizedHeight R e v| < cos θ := by
  rw [CrossesQuery, normalizedHeight, mem_Ioo, abs_div, abs_mul, he, one_mul, abs_of_pos hv,
    div_lt_iff₀ hv, abs_lt]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]

theorem normalizedHeight_error {v : RailState} {e z Y h w : ℝ}
    (he : |e| = 1) (hw : w ∈ Ioo (0 : ℝ) 1) (hmin : w ≤ v.h) (hz : |z| ≤ 1)
    (href : R.y₀ - Y = e * h * z) (hY : |v.Y - Y| ≤ freezeBudget n w)
    (hh : |v.h - h| ≤ 12 * freezeDelta n w ^ 2) :
    |normalizedHeight R e v - z| < 0.00002 := by
  have hv := hw.1.trans_le hmin
  have hp : |e * v.h| = v.h := by rw [abs_mul, he, one_mul, abs_of_pos hv]
  have hn := abs_pos.mp (hv.trans_eq hp.symm)
  have hd : R.y₀ - v.Y - e * v.h * z = -(v.Y - Y) - e * (v.h - h) * z := by
    linear_combination href
  rw [normalizedHeight, div_sub' hn, hd, abs_div, hp, div_lt_iff₀ hv]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_neg, abs_mul, abs_mul, he, one_mul]
  refine (add_le_add hY ((mul_le_of_le_one_right (abs_nonneg _) hz).trans hh)).trans_lt ?_
  rw [freezeBudget_eq_fraction]
  linarith only [freezeDelta_sq_le n (Ioo_subset_Icc_self hw), hw.1, hmin]

def frozenGate (k : Fin (n + 1)) (i : ℕ) (θ : ℝ) : RailState :=
  onMesh R FrozenMesh.frozenEnd k ((meshes R n k).partialFlow i θ)

theorem frozenGate_width (k : Fin (n + 1)) (i : ℕ) (θ : ℝ) :
    (frozenGate R k i θ).h = (meshes R n k).interpolant i θ := by
  rw [frozenGate, onMesh_width]
  rfl

variable {R} (C : LowerNumericCertificate R)
include C

theorem gate_height_error (k : Fin (n + 1)) (hi : i < (meshes R n k).count)
    (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1))) :
    |normalizedHeight R (meshSign k) (frozenGate R k i θ) - R.queryHeight θ| < 0.00002 := by
  let M := meshes R n k
  have ht := M.cell_subset hi hθ
  have hz := C.query_crossing_of_error (M.domain ht) (z := R.queryHeight θ) (by norm_num)
  refine normalizedHeight_error R (abs_meshSign k) (R.cycleWidth_mem n) ?_
    (hz.le.trans (cos_le_one θ)) (reference_gate_query R k ht) (gate_error C k hi hθ).y ?_
  · rw [frozenGate_width]
    exact M.interpolant_ge C hi hθ
  · rw [frozenGate_width]
    exact M.width_error C hi hθ

theorem gate_height_lt_cos (k : Fin (n + 1)) (hi : i < (meshes R n k).count)
    (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1))) :
    |normalizedHeight R (meshSign k) (frozenGate R k i θ)| < cos θ :=
  C.query_crossing_of_error ((meshes R n k).domain ((meshes R n k).cell_subset hi hθ))
    ((gate_height_error C k hi hθ).le.trans (by norm_num))

theorem gate_query_crossing (k : Fin (n + 1)) (hi : i < (meshes R n k).count)
    (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1))) :
    CrossesQuery R (frozenGate R k i θ) θ := by
  refine (crossesQuery_iff R (abs_meshSign k) ?_).mpr (gate_height_lt_cos C k hi hθ)
  rw [frozenGate_width]
  exact (R.cycleWidth_pos n).trans_le ((meshes R n k).interpolant_ge C hi hθ)

theorem mesh_end_query_crossing (k : Fin (n + 1)) :
    let M := meshes R n k
    CrossesQuery R (onMesh R FrozenMesh.frozenEnd k M.frozenEnd) M.b := by
  intro M
  obtain ⟨i, hi⟩ : ∃ i, M.count = i + 1 := Nat.exists_eq_succ_of_ne_zero M.count_pos.ne'
  have hi' : i < M.count := hi.symm.le
  have h := gate_query_crossing C k hi'
    (right_mem_Icc.mpr (M.node_strictMono (Nat.lt_succ_self i)).le)
  change CrossesQuery R (onMesh R FrozenMesh.frozenEnd k (M.partialFlow i (M.node (i + 1))))
    (M.node (i + 1)) at h
  rw [M.partialFlow_right, ← hi, M.node_count] at h
  exact h

theorem restart_height_error (k : Fin (n + 1)) :
    |normalizedHeight R ((-1) ^ k.val) (restart R FrozenMesh.frozenEnd k) -
      R.queryHeight R.q| ≤ 3 / 1250000000 := by
  have hb : freezeBudget n (R.cycleWidth n) ≤ freezeBudget n (R.cycleWidth k) := by
    rw [freezeBudget_eq_fraction, freezeBudget_eq_fraction]
    exact mul_le_mul_of_nonneg_left
      (R.strictAnti_cycleWidth.antitone (Nat.le_of_lt_succ k.isLt)) (by norm_num)
  rw [normalizedHeight, (restart_widths R k).1]
  exact (terminal_height_error (abs_neg_one_pow k.val) (R.cycleWidth_pos k)
    (restart_query R k) ((restart_block_error C k).y.trans hb)).2

theorem restart_query_crossing (k : Fin (n + 1)) :
    CrossesQuery R (restart R FrozenMesh.frozenEnd k) R.q := by
  have hp := (R.cycleWidth_pos k).trans_eq (restart_widths R k).1.symm
  exact (crossesQuery_iff R (abs_neg_one_pow k.val) hp).mpr
    (C.query_crossing_of_error R.q_mem ((restart_height_error C k).trans (by norm_num)))

theorem wing_height_error (n : ℕ) :
    let z := R.frozenTerminalHeight n (frozenWing R n).Y
    z - R.queryHeight R.q = -((frozenWing R n).Y - (referenceWing R n).Y) /
      ((-1) ^ n * R.cycleWidth n) ∧ |z - R.queryHeight R.q| ≤ 3 / 1250000000 :=
  R.frozenTerminalHeight_error (referenceWing_query R n) (wing_block_error C n).y

theorem wing_terminal_box (n : ℕ) :
    R.q ∈ Ioo (-2 / 5 : ℝ) (-199 / 500) ∧
      R.frozenTerminalHeight n (frozenWing R n).Y ∈ Ioo (407 / 500 : ℝ) (817 / 1000) :=
  C.restart_box ((wing_height_error C n).2.trans (by norm_num))

theorem wing_terminal_control (n : ℕ) :
    let a := R.frozenTerminalControl n (frozenWing R n).Y
    a ∈ Ioo (0.712665 : ℝ) 0.712667 ∧
      terminalT R.q a = R.frozenTerminalHeight n (frozenWing R n).Y ∧
      |a - R.referenceTerminalControl| ≤ 3 / 237500000 :=
  ⟨C.restart_terminal_control_mem (wing_height_error C n).2,
    (C.frozen_terminal (referenceWing_query R n) (wing_block_error C n).y).2⟩

theorem wing_terminal_query_iff (n : ℕ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    R.frozenTerminalControl n (frozenWing R n).Y = a ↔
      (frozenWing R n).Y + (-1) ^ n * (R.cycleWidth n / a) *
        (sin (R.q + a) - d a * sin R.q) = R.y₀ := by
  obtain ⟨hq, hz⟩ := wing_terminal_box C n
  have he : (-1 : ℝ) ^ n * R.cycleWidth n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (R.cycleWidth_pos n).ne'
  rw [ODERootData.frozenTerminalControl,
    terminalControl_eq_iff (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self hz) ha,
    ODERootData.frozenTerminalHeight, eq_div_iff he, terminalT, eq_sub_iff_add_eq]
  ring_nf

theorem wing_terminal_query (n : ℕ) :
    let a := R.frozenTerminalControl n (frozenWing R n).Y
    (frozenWing R n).Y + (-1) ^ n * (R.cycleWidth n / a) *
      (sin (R.q + a) - d a * sin R.q) = R.y₀ := by
  have ha := terminalControls_subset_coarse (Ioo_subset_Icc_self (wing_terminal_control C n).1)
  exact (wing_terminal_query_iff C n
    (coarseTerminalControls_subset (Ioo_subset_Icc_self ha))).mp rfl

end DelaunayStretch.LowerBound
