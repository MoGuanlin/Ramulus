module

public import DelaunayStretch.LowerBound.FrozenQuery
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Calibration

variable (R : ODERootData) {n i : ℕ} {θ : ℝ}

def contactX (e : ℝ) (v : RailState) (θ : ℝ) : ℝ :=
  R.D * sin R.D + v.X - (R.y₀ - v.Y) * tan (e * θ)

def frozenContact (k : Fin (n + 1)) (i : ℕ) (θ : ℝ) : ℝ :=
  contactX R (meshSign k) (frozenGate R k i θ) θ

def nodeContact (k : Fin (n + 1)) (i : ℕ) : ℝ :=
  let M := meshes R n k
  contactX R (meshSign k) (onMesh R FrozenMesh.frozenEnd k (M.nodeFlow i)) (M.node i)

theorem contactX_eq_div {e : ℝ} (he : |e| = 1) (v : RailState) (θ : ℝ) :
    contactX R e v θ = R.D * sin R.D + v.X - (R.y₀ - v.Y) / e * tan θ := by
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl <;>
    simp only [contactX, one_mul, neg_mul, tan_neg, div_neg, div_one, mul_neg]

def contactRate (θ h r z : ℝ) : ℝ :=
  h * (cos θ - d (h / r) * z) / (d (h / r) * cos θ ^ 2)

theorem contactRate_pos {h r z : ℝ} (hh : 0 < h) (hd : 0 < d (h / r)) (hz : |z| < cos θ) :
    0 < contactRate θ h r z := by
  have hc := (abs_nonneg _).trans_lt hz
  have hu : d (h / r) ≤ 1 := by rw [d, ← cos_arcsin]; exact cos_le_one _
  have hdz := (mul_le_mul_of_nonneg_left (le_abs_self z) hd.le).trans
    (mul_le_of_le_one_left (abs_nonneg _) hu)
  exact div_pos (mul_pos hh (sub_pos.mpr (hdz.trans_lt hz))) (mul_pos hd (pow_pos hc _))

theorem hasDerivAt_contactX {v : ℝ → RailState} {e r : ℝ} (he : |e| = 1)
    (hh : 0 < (v θ).h) (hd : 0 < d ((v θ).h / r)) (hc : 0 < cos θ)
    (hX : HasDerivAt (fun t => (v t).X) (xRate θ (v θ).h r) θ)
    (hY : HasDerivAt (fun t => (v t).Y) (e * yRate θ (v θ).h r) θ) :
    HasDerivAt (fun t => contactX R e (v t) t)
      (contactRate θ (v θ).h r (normalizedHeight R e (v θ))) θ := by
  have he' : e ≠ 0 := abs_pos.mp (he.symm ▸ zero_lt_one)
  have hg : HasDerivAt (fun t => (R.y₀ - (v t).Y) / e) (-yRate θ (v θ).h r) θ :=
    ((hY.const_sub R.y₀).div_const e).congr_deriv (by rw [neg_div, mul_div_cancel_left₀ _ he'])
  have hz : (R.y₀ - (v θ).Y) / e = (v θ).h * normalizedHeight R e (v θ) := by
    rw [normalizedHeight, div_mul_eq_div_div, mul_div_cancel₀ _ hh.ne']
  simp_rw [contactX_eq_div R he]
  refine ((hX.const_add _).fun_sub (hg.fun_mul (hasDerivAt_tan hc.ne'))).congr_deriv ?_
  rw [hz, xRate, yRate, tan_eq_sin_div_cos, contactRate]
  field_simp
  linear_combination (v θ).h * cos θ * sin_sq_add_cos_sq θ

def meshStart (k : Fin (n + 1)) : RailState :=
  Fin.cases (rightRoot R) (fun j => restart R FrozenMesh.frozenEnd j.castSucc) k

theorem onMesh_frozen_eq (k : Fin (n + 1)) (v : RailState) :
    onMesh R FrozenMesh.frozenEnd k v = advance (k.val - 1) (meshStart R k) v := by
  cases k using Fin.cases <;> rfl

section Cell

variable {R} (C : LowerNumericCertificate R)
include C

theorem frozenContact_deriv (k : Fin (n + 1)) (hi : i < (meshes R n k).count)
    (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1))) :
    let M := meshes R n k
    let z := normalizedHeight R (meshSign k) (frozenGate R k i θ)
    let c' := contactRate θ (M.interpolant i θ) (M.radius i) z
    HasDerivAt (frozenContact R k i) c' θ ∧ 0 < c' := by
  intro M z c'
  have hh := (R.cycleWidth_pos n).trans_le (M.interpolant_ge C hi hθ)
  have hz := gate_height_lt_cos C k hi hθ
  obtain ⟨hl, hu⟩ := M.control_mem C hi hθ
  have hd : 0 < d (M.interpolant i θ / M.radius i) := d_pos ⟨hl, hu.trans (by norm_num)⟩
  obtain ⟨_, hX, hY⟩ := M.cellFlow_transport C hi hθ
  refine ⟨?_, contactRate_pos hh hd hz⟩
  dsimp only [c', M]
  rw [← frozenGate_width R k i θ]
  refine hasDerivAt_contactX R (v := frozenGate R k i) (abs_meshSign k) ?_ ?_
    ((abs_nonneg _).trans_lt hz) ?_ ?_
  · rwa [frozenGate_width]
  · rwa [frozenGate_width]
  · simp only [frozenGate, onMesh_frozen_eq, FrozenMesh.partialFlow, advance]
    exact (hX.const_add _).const_add _
  · simp only [frozenGate, onMesh_frozen_eq, FrozenMesh.partialFlow, advance, pow_zero, one_mul]
    exact ((hY.const_add _).const_mul (meshSign k)).const_add _

theorem strictMonoOn_frozenContact (k : Fin (n + 1)) (hi : i < (meshes R n k).count) :
    StrictMonoOn (frozenContact R k i)
      (Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1))) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun _ ht => (frozenContact_deriv C k hi ht).1.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨hd, hp⟩ := frozenContact_deriv C k hi (interior_subset ht)
    exact hp.trans_eq hd.deriv.symm

end Cell

theorem frozenContact_left (k : Fin (n + 1)) (i : ℕ) :
    frozenContact R k i ((meshes R n k).node i) = nodeContact R k i := by
  simp only [frozenContact, frozenGate, FrozenMesh.partialFlow_left, nodeContact,
    onMesh_frozen_eq, contactX, advance]

theorem frozenContact_right (k : Fin (n + 1)) (i : ℕ) :
    frozenContact R k i ((meshes R n k).node (i + 1)) = nodeContact R k (i + 1) := by
  simp only [frozenContact, frozenGate, FrozenMesh.partialFlow_right, nodeContact]

namespace FrozenMesh

variable {R} (M : FrozenMesh R n)

def cellIndex (θ : ℝ) : ℕ :=
  Nat.findGreatest (fun i => M.node i ≤ θ) (M.count - 1)

theorem cellIndex_spec (hθ : θ ∈ Icc M.a M.b) :
    M.cellIndex θ < M.count ∧ θ ∈ Icc (M.node (M.cellIndex θ)) (M.node (M.cellIndex θ + 1)) := by
  have hi : M.cellIndex θ < M.count :=
    (Nat.findGreatest_le _).trans_lt (Nat.sub_one_lt M.count_pos.ne')
  refine ⟨hi, Nat.findGreatest_spec (P := fun i => M.node i ≤ θ) (Nat.zero_le _)
    (M.node_zero.trans_le hθ.1), ?_⟩
  rcases (Nat.succ_le_of_lt hi).lt_or_eq with h | h
  · exact le_of_not_ge (Nat.findGreatest_is_greatest (P := fun i => M.node i ≤ θ)
      (Nat.lt_succ_self (M.cellIndex θ)) (Nat.le_sub_one_of_lt h))
  · rw [← Nat.succ_eq_add_one, h, M.node_count]
    exact hθ.2

end FrozenMesh

def meshContact (k : Fin (n + 1)) (θ : ℝ) : ℝ :=
  frozenContact R k ((meshes R n k).cellIndex θ) θ

theorem meshContact_eq (k : Fin (n + 1)) (hi : i < (meshes R n k).count)
    (hθ : θ ∈ Icc ((meshes R n k).node i) ((meshes R n k).node (i + 1))) :
    meshContact R k θ = frozenContact R k i θ := by
  let M := meshes R n k
  have h : i ≤ M.cellIndex θ :=
    Nat.le_findGreatest (P := fun j => M.node j ≤ θ) (Nat.le_sub_one_of_lt hi) hθ.1
  unfold meshContact
  rcases h.eq_or_lt with h | h
  · rw [← h]
  have hl := (M.cellIndex_spec (M.cell_subset hi hθ)).2.1
  have hu := M.node_strictMono.monotone (show i + 1 ≤ M.cellIndex θ from h)
  have he := M.node_strictMono.injective (hu.antisymm (hl.trans hθ.2))
  rw [← he, hθ.2.antisymm (hu.trans hl), frozenContact_left, frozenContact_right]

theorem meshContact_node (k : Fin (n + 1)) (hi : i ≤ (meshes R n k).count) :
    meshContact R k ((meshes R n k).node i) = nodeContact R k i := by
  let M := meshes R n k
  cases i with
  | zero =>
    exact (meshContact_eq R k M.count_pos (left_mem_Icc.mpr
      (M.node_strictMono (Nat.lt_succ_self 0)).le)).trans (frozenContact_left R k 0)
  | succ j =>
    exact (meshContact_eq R k hi (right_mem_Icc.mpr
      (M.node_strictMono (Nat.lt_succ_self j)).le)).trans (frozenContact_right R k j)

section Mesh

variable {R} (C : LowerNumericCertificate R)
include C

theorem strictMonoOn_meshContact (k : Fin (n + 1)) :
    StrictMonoOn (meshContact R k) (Icc (meshes R n k).a (meshes R n k).b) := by
  let M := meshes R n k
  have h (j : ℕ) (hj : j ≤ M.count) :
      StrictMonoOn (meshContact R k) (Icc M.a (M.node j)) := by
    induction j with
    | zero =>
      rw [M.node_zero, Icc_self]
      exact strictMonoOn_singleton _
    | succ i ih =>
      have hi : i < M.count := hj
      have hc := (strictMonoOn_frozenContact C k hi).congr
        (show EqOn _ (meshContact R k) _ from fun _ ht => (meshContact_eq R k hi ht).symm)
      exact ((ih hi.le).union hc (isGreatest_Icc (M.node_mem hi.le).1)
        (isLeast_Icc (M.node_strictMono (Nat.lt_succ_self i)).le)).mono Icc_subset_Icc_union_Icc
  simpa only [M.node_count] using h M.count le_rfl

theorem strictMonoOn_nodeContact (k : Fin (n + 1)) :
    StrictMonoOn (nodeContact R k) (Iic (meshes R n k).count) := by
  intro i hi j hj hij
  let M := meshes R n k
  rw [← meshContact_node R k hi, ← meshContact_node R k hj]
  exact strictMonoOn_meshContact C k (M.node_mem hi) (M.node_mem hj) (M.node_strictMono hij)

end Mesh

theorem meshContact_start (k : Fin (n + 1)) :
    meshContact R k (meshes R n k).a =
      contactX R (meshSign k) (meshStart R k) (meshes R n k).a := by
  simpa [nodeContact, onMesh_frozen_eq, FrozenMesh.nodeFlow, advance, contactX] using
    meshContact_node R k (Nat.zero_le _)

theorem meshContact_end (k : Fin (n + 1)) :
    let M := meshes R n k
    meshContact R k M.b =
      contactX R (meshSign k) (onMesh R FrozenMesh.frozenEnd k M.frozenEnd) M.b := by
  simpa only [nodeContact, FrozenMesh.frozenEnd, FrozenMesh.node_count] using
    meshContact_node R k le_rfl

def restartContact (k : Fin (n + 1)) : ℝ :=
  contactX R ((-1) ^ k.val) (restart R FrozenMesh.frozenEnd k) R.q

def switchInput (j : Fin n) : RailState :=
  advance j (restart R FrozenMesh.frozenEnd j.castSucc) (cycleMesh R j).frozenEnd

theorem prefix_contact_start (n : ℕ) :
    meshContact R (n := n) 0 (-R.D) = R.rootRightContact := by
  refine (meshContact_start R (n := n) 0).trans ?_
  change contactX R ((-1 : ℝ) ^ 0) (rightRoot R) (-R.D) = _
  simp only [contactX, rightRoot, pow_zero, one_mul, add_zero, ODERootData.rootRightContact]

theorem prefix_contact_end (n : ℕ) :
    meshContact R (n := n) 0 R.q = restartContact R (n := n) 0 := by
  rw [restartContact, restart_zero]
  exact meshContact_end R (n := n) 0

theorem cycle_contact_start (j : Fin n) :
    meshContact R j.succ R.q = restartContact R j.castSucc :=
  meshContact_start R j.succ

theorem cycle_contact_end (j : Fin n) :
    meshContact R j.succ R.p = contactX R ((-1) ^ j.val) (switchInput R j) R.p :=
  meshContact_end R j.succ

variable {R} (C : LowerNumericCertificate R)
include C

theorem root_lt_restart_zero (n : ℕ) :
    R.rootRightContact < restartContact R (n := n) 0 := by
  rw [← prefix_contact_start R n, ← prefix_contact_end R n]
  have h := R.phase_order.1
  exact strictMonoOn_meshContact C (n := n) 0
    (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

theorem restart_lt_switch_input (j : Fin n) :
    restartContact R j.castSucc < contactX R ((-1) ^ j.val) (switchInput R j) R.p := by
  rw [← cycle_contact_start, ← cycle_contact_end]
  have h := R.phase_order.2.1
  exact strictMonoOn_meshContact C j.succ (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

end DelaunayStretch.LowerBound
