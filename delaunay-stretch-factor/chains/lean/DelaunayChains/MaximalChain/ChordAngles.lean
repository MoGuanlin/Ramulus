module

public import DelaunayChains.MaximalChain.AxisIntervals
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set
open scoped InnerProductSpace Real

structure IsChord (O : Disk) (a b : Pt) : Prop where
  upper_on : a ∈ O.circle
  lower_on : b ∈ O.circle
  straddle : 0 < y a ∧ y b < 0

def chordNormal (a b : Pt) : Pt :=
  (dist a b)⁻¹ • !₂[y a - y b, x b - x a]

def chordOffset (O : Disk) (a b : Pt) : ℝ :=
  ⟪O.center - midpoint ℝ a b, chordNormal a b⟫_ℝ

def diskGamma (O : Disk) : ℝ := Real.arcsin (y O.center / O.radius)

def chordPhi (a b : Pt) : ℝ :=
  (⟨x (chordNormal a b), y (chordNormal a b)⟩ : ℂ).arg

def chordTheta (O : Disk) (a b : Pt) : ℝ := Real.arccos (chordOffset O a b / O.radius)

def unitDir (t : ℝ) : Pt := !₂[Real.cos t, Real.sin t]

theorem chordNormal_gate {n : ℕ} (C : DiskChain n) (j : Fin n) :
    chordNormal (C.pos (.gate j upper)) (C.pos (.gate j lower)) = C.normal j.castSucc.succ := by
  simp only [DiskChain.normal, DiskChain.g, tag_gate, chordNormal]

theorem isChord_of_incident {n : ℕ} (C : DiskChain n) (i : Fin (n + 1)) (j : Fin n)
    (hi : i = j.castSucc ∨ i = j.succ) :
    IsChord (C.disk i) (C.pos (.gate j upper)) (C.pos (.gate j lower)) :=
  ⟨gate_on_incident C i j hi upper, gate_on_incident C i j hi lower, C.straddle j⟩

theorem diskGamma_spec (O : Disk) (hw : |y O.center| < O.radius) :
    diskGamma O ∈ Ioo (-(π / 2)) (π / 2) ∧ O.radius * Real.sin (diskGamma O) = y O.center := by
  have hd : |y O.center / O.radius| < 1 := by
    rwa [abs_div, abs_of_pos O.radius_pos, div_lt_one O.radius_pos]
  obtain ⟨hl, hr⟩ := abs_lt.mp hd
  refine ⟨⟨Real.neg_pi_div_two_lt_arcsin.mpr hl, Real.arcsin_lt_pi_div_two.mpr hr⟩, ?_⟩
  rw [diskGamma, Real.sin_arcsin hl.le hr.le, mul_div_cancel₀ _ O.radius_pos.ne']

namespace IsChord

variable {O : Disk} {a b : Pt} (h : IsChord O a b)
include h

theorem ne : a ≠ b :=
  fun he => (h.straddle.2.trans h.straddle.1).ne' (congrArg y he)

theorem axis_width : |y O.center| < O.radius := by
  have bound {p : Pt} (hp : p ∈ O.circle) : |y p - y O.center| ≤ O.radius := by
    apply abs_le_of_sq_le_sq _ O.radius_pos.le
    rw [← (O.mem_circle p).mp hp, dist_sq_coordinates]
    exact le_add_of_nonneg_left (sq_nonneg _)
  apply abs_lt.mpr
  constructor
  · linarith only [h.straddle.1, (abs_le.mp (bound h.upper_on)).2]
  · linarith only [h.straddle.2, (abs_le.mp (bound h.lower_on)).1]

theorem normal_x_pos : 0 < x (chordNormal a b) :=
  mul_pos (inv_pos.mpr (dist_pos.mpr h.ne)) (sub_pos.mpr (h.straddle.2.trans h.straddle.1))

theorem norm_normal : ‖chordNormal a b‖ = 1 := by
  have len : ‖(!₂[y a - y b, x b - x a] : Pt)‖ = dist a b := by
    apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dist_sq_coordinates]
    change (y a - y b) ^ 2 + (x b - x a) ^ 2 = _
    ring
  have hd := dist_pos.mpr h.ne
  rw [chordNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, len, inv_mul_cancel₀ hd.ne']

theorem phi_mem : chordPhi a b ∈ Ioo (-(π / 2)) (π / 2) :=
  abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h.normal_x_pos))

theorem normal_eq : chordNormal a b = unitDir (chordPhi a b) := by
  let z : ℂ := ⟨x (chordNormal a b), y (chordNormal a b)⟩
  have hz : ‖z‖ = 1 := by
    rw [← h.norm_normal]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_mk, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      sq, sq]
    rfl
  have hx := Complex.norm_mul_cos_arg z
  have hy := Complex.norm_mul_sin_arg z
  rw [hz, one_mul] at hx hy
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨hx.symm, hy.symm⟩)

theorem sub_eq : a - b = dist a b • quarterTurn (chordNormal a b) := by
  have hd := (dist_pos.mpr h.ne).ne'
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change x a - x b = dist a b * -((dist a b)⁻¹ * (x b - x a))
    rw [mul_neg, mul_inv_cancel_left₀ hd, neg_sub]
  · exact (mul_inv_cancel_left₀ hd (y a - y b)).symm

theorem normal_orthogonal : ⟪a - b, chordNormal a b⟫_ℝ = 0 := by
  rw [h.sub_eq, real_inner_smul_left]
  simp [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn, x, y, mul_comm]

theorem normal_unique {v : Pt} (hv : ‖v‖ = 1) (hx : 0 < x v)
    (ho : ⟪a - b, v⟫_ℝ = 0) : v = chordNormal a b := by
  let : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hn : chordNormal a b ≠ 0 := fun hz => h.normal_x_pos.ne' (congrArg x hz)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
      (sub_ne_zero.mpr h.ne) hn ho h.normal_orthogonal)
  have hc : 0 < c := pos_of_mul_pos_left hx h.normal_x_pos.le
  rw [norm_smul, h.norm_normal, mul_one, Real.norm_eq_abs, abs_of_pos hc] at hv
  rw [hv, one_smul]

theorem center_sub_midpoint :
    O.center - midpoint ℝ a b = chordOffset O a b • chordNormal a b := by
  have ho : ⟪O.center - midpoint ℝ a b, b - a⟫_ℝ = 0 :=
    EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq
      (dist_left_midpoint_eq_dist_right_midpoint (𝕜 := ℝ) a b)
      (((O.mem_circle a).mp h.upper_on).trans ((O.mem_circle b).mp h.lower_on).symm)
  rw [← neg_sub a b, inner_neg_right, neg_eq_zero, h.sub_eq, real_inner_smul_right] at ho
  have hz := (mul_eq_zero.mp ho).resolve_left (dist_pos.mpr h.ne).ne'
  apply (rotateToAxis h.norm_normal).injective
  rw [map_smul, rotateToAxis_dir]
  exact PiLp.ext (Fin.forall_fin_two.mpr
    ⟨(mul_one (chordOffset O a b)).symm, hz.trans (mul_zero _).symm⟩)

theorem offset_sq_add :
    chordOffset O a b ^ 2 + (dist a b / 2) ^ 2 = O.radius ^ 2 := by
  have he := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    O.center a b
  rw [dist_comm O.center a, dist_comm O.center b, (O.mem_circle a).mp h.upper_on,
    (O.mem_circle b).mp h.lower_on, dist_eq_norm O.center, h.center_sub_midpoint,
    norm_smul, h.norm_normal, mul_one, Real.norm_eq_abs, sq_abs] at he
  linarith only [he]

theorem theta_spec :
    chordTheta O a b ∈ Ioo 0 π ∧ O.radius * Real.cos (chordTheta O a b) = chordOffset O a b := by
  have hd : |chordOffset O a b / O.radius| < 1 := by
    rw [abs_div, abs_of_pos O.radius_pos, div_lt_one O.radius_pos]
    apply abs_lt_of_sq_lt_sq _ O.radius_pos.le
    rw [← h.offset_sq_add]
    exact lt_add_of_pos_right _ (sq_pos_of_pos (half_pos (dist_pos.mpr h.ne)))
  obtain ⟨hl, hr⟩ := abs_lt.mp hd
  refine ⟨⟨Real.arccos_pos.mpr hr, Real.arccos_lt_pi.mpr hl⟩, ?_⟩
  rw [chordTheta, Real.cos_arccos hl.le hr.le, mul_div_cancel₀ _ O.radius_pos.ne']

theorem mul_sin_theta : O.radius * Real.sin (chordTheta O a b) = dist a b / 2 := by
  have hs := Real.sin_pos_of_mem_Ioo h.theta_spec.1
  apply (sq_eq_sq₀ (mul_pos O.radius_pos hs).le (half_pos (dist_pos.mpr h.ne)).le).mp
  have hc := congrArg (· ^ 2) h.theta_spec.2
  rw [mul_pow] at hc ⊢
  linear_combination O.radius ^ 2 * Real.sin_sq_add_cos_sq (chordTheta O a b) - hc - h.offset_sq_add

theorem midpoint_eq :
    midpoint ℝ a b = O.center - (O.radius * Real.cos (chordTheta O a b)) • chordNormal a b := by
  rw [h.theta_spec.2, ← h.center_sub_midpoint, sub_sub_cancel]

end IsChord
end DelaunayChains.MaximalChain
