module

public import DelaunayChains.SaturatedGates.CenterLine
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side
open scoped Real

def unitDirection (φ : ℝ) : Pt := !₂[Real.cos φ, Real.sin φ]

theorem complexCoord_unitDirection (φ : ℝ) :
    complexCoord (unitDirection φ) = (Circle.exp φ : ℂ) := by
  apply Complex.ext <;> simp [unitDirection, x, y, Complex.exp_re, Complex.exp_im]

theorem norm_unitDirection (φ : ℝ) : ‖unitDirection φ‖ = 1 := by
  rw [← complexCoord.norm_map, complexCoord_unitDirection, Circle.norm_coe]

theorem complexCoord_frame (φ a b : ℝ) :
    complexCoord (a • unitDirection φ + b • unitDirection (φ + π / 2)) =
      (Circle.exp φ : ℂ) * complexCoord !₂[a, b] := by
  have hz : complexCoord !₂[a, b] = (a : ℂ) + b * Complex.I := by
    apply Complex.ext <;> simp [x, y]
  have hi : (Circle.exp (π / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  rw [map_add, map_smul, map_smul, complexCoord_unitDirection, complexCoord_unitDirection,
    Circle.exp_add, Circle.coe_mul, hi, hz, Complex.real_smul, Complex.real_smul]
  ring

theorem realign_symm_coordinates (u v : Pt) (a b : ℝ) :
    (realign 0 u v).symm !₂[a, b] =
      u + a • unitDirection (centerAngle u v) + b • unitDirection (centerAngle u v + π / 2) := by
  apply (realign 0 u v).injective
  rw [AffineIsometryEquiv.apply_symm_apply, realign_apply, add_zero, add_assoc,
    add_sub_cancel_left, complexCoord_frame, exp_centerAngle, ← mul_assoc, ← Circle.coe_mul,
    mul_inv_cancel, Circle.coe_one, one_mul, complexCoord.symm_apply_apply]

theorem center_step (u v : Pt) :
    v = u + dist u v • unitDirection (centerAngle u v) := by
  have h := realign_symm_coordinates u v (dist u v) 0
  rw [← zero_add (!₂[dist u v, 0] : Pt), ← realign_right, AffineIsometryEquiv.symm_apply_apply,
    zero_smul, add_zero] at h
  exact h

theorem dist_sq_frame (M : Pt) (φ X Y : ℝ) :
    dist (M + Y • unitDirection (φ + π / 2)) (M + X • unitDirection φ) ^ 2 = X ^ 2 + Y ^ 2 := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, sub_eq_neg_add, ← neg_smul, ← complexCoord.norm_map,
    complexCoord_frame, norm_mul, Circle.norm_coe, one_mul, complexCoord.norm_map,
    ← dist_zero_right, dist_sq_coordinates]
  simp [x, y]

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def normalAngle : ℝ := centerAngle (C.disk j.castSucc).center (C.disk j.succ).center

theorem normalAngle_mem : normalAngle C j ∈ Set.Ioo (-(π / 2)) (π / 2) :=
  centerAngle_mem (C.centers j.castSucc_lt_succ)

def gateMidpoint : Pt := midpoint ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower))

private theorem gate_labels :
    let O := C.disk j.castSucc
    let Q := C.disk j.succ
    let M := O.center + chordOffset O Q • unitDirection (normalAngle C j)
    let v := halfChordLength O Q • unitDirection (normalAngle C j + π / 2)
    C.pos (.gate j upper) = M + v ∧ C.pos (.gate j lower) = M - v := by
  rw [← circlePoint_initial C j upper, ← circlePoint_initial C j lower]
  simp only [circlePoint, realign_symm_coordinates, normalAngle, neg_smul, sub_eq_add_neg, and_self]

theorem gateMidpoint_eq :
    let O := C.disk j.castSucc
    let Q := C.disk j.succ
    gateMidpoint C j = O.center + chordOffset O Q • unitDirection (normalAngle C j) := by
  obtain ⟨ha, hb⟩ := gate_labels C j
  rw [gateMidpoint, ha, hb, midpoint_add_sub]

theorem gate_h_eq :
    C.h j.castSucc.succ = halfChordLength (C.disk j.castSucc) (C.disk j.succ) := by
  obtain ⟨ha, hb⟩ := gate_labels C j
  have hp := (gate_transverse C j).halfChordLength_pos
  rw [DiskChain.h, DiskChain.g, tag_gate, tag_gate, ha, hb, dist_eq_norm,
    sub_eq_add_neg _ (_ • _), add_sub_add_left_eq_sub, sub_neg_eq_add, ← add_smul,
    norm_smul, norm_unitDirection, mul_one, Real.norm_of_nonneg (add_nonneg hp.le hp.le),
    add_self_div_two]

theorem gate_h_pos : 0 < C.h j.castSucc.succ :=
  (gate_h_eq C j).symm ▸ (gate_transverse C j).halfChordLength_pos

theorem gate_endpoints :
    let v := C.h j.castSucc.succ • unitDirection (normalAngle C j + π / 2)
    C.pos (.gate j upper) = gateMidpoint C j + v ∧
      C.pos (.gate j lower) = gateMidpoint C j - v := by
  rw [gateMidpoint_eq, gate_h_eq]
  exact gate_labels C j

theorem gate_normal : C.normal j.castSucc.succ = unitDirection (normalAngle C j) := by
  let a := C.pos (.gate j upper)
  let b := C.pos (.gate j lower)
  have he : (!₂[y a - y b, x b - x a] : Pt) =
      C.g j.castSucc.succ • unitDirection (normalAngle C j) := by
    obtain ⟨ha, hb⟩ := gate_endpoints C j
    unfold a b
    rw [ha, hb]
    apply PiLp.ext
    simp [Fin.forall_fin_two, unitDirection, DiskChain.h, x, y,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    constructor <;> ring
  simp only [DiskChain.normal, tag_gate]
  rw [he, inv_smul_smul₀ (C.g_pos j).ne']

theorem normalAngle_eq_iff {φ : ℝ} (hφ : φ ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    normalAngle C j = φ ↔ C.normal j.castSucc.succ = unitDirection φ := by
  rw [gate_normal]
  refine ⟨congrArg unitDirection, fun h => ?_⟩
  exact Real.strictMonoOn_sin.injOn (Set.Ioo_subset_Icc_self (normalAngle_mem C j))
    (Set.Ioo_subset_Icc_self hφ) (congrArg y h)

theorem dist_gate_center_sq (s : Side) (X : ℝ) :
    dist (C.pos (.gate j s)) (gateMidpoint C j + X • C.normal j.castSucc.succ) ^ 2 =
      X ^ 2 + C.h j.castSucc.succ ^ 2 := by
  obtain ⟨ha, hb⟩ := gate_endpoints C j
  rw [gate_normal]
  cases s
  · rw [ha, dist_sq_frame]
  · rw [hb, sub_eq_add_neg, ← neg_smul, dist_sq_frame, neg_sq]

structure GateCoordinates (O : Disk) (X : ℝ) : Prop where
  center : O.center = gateMidpoint C j + X • C.normal j.castSucc.succ
  radius_sq : X ^ 2 + C.h j.castSucc.succ ^ 2 = O.radius ^ 2

theorem gateCoordinates_of_center {O : Disk} {X : ℝ} (ha : C.pos (.gate j upper) ∈ O.circle)
    (hc : O.center = gateMidpoint C j + X • C.normal j.castSucc.succ) :
    GateCoordinates C j O X := by
  refine ⟨hc, ?_⟩
  rw [← dist_gate_center_sq C j upper, ← hc, (O.mem_circle _).mp ha]

theorem gateCoordinates_left :
    GateCoordinates C j (C.disk j.castSucc) (-chordOffset (C.disk j.castSucc) (C.disk j.succ)) := by
  apply gateCoordinates_of_center C j (C.gate_on j upper).1
  rw [gateMidpoint_eq, gate_normal, neg_smul, add_neg_cancel_right]

theorem gateCoordinates_right :
    let O := C.disk j.castSucc
    let Q := C.disk j.succ
    GateCoordinates C j Q (dist O.center Q.center - chordOffset O Q) := by
  apply gateCoordinates_of_center C j (C.gate_on j upper).2
  rw [gateMidpoint_eq, gate_normal, add_assoc, ← add_smul, add_comm (chordOffset _ _),
    sub_add_cancel]
  exact center_step _ _

def chordAngle (O : Disk) (X : ℝ) : ℝ := Real.arccos (X / O.radius)

theorem chordAngle_spec {O : Disk} {X h : ℝ} (hh : 0 < h) (hsq : X ^ 2 + h ^ 2 = O.radius ^ 2) :
    chordAngle O X ∈ Set.Ioo 0 π ∧ O.radius * Real.cos (chordAngle O X) = X ∧
      O.radius * Real.sin (chordAngle O X) = h := by
  have hx : |X / O.radius| < 1 := by
    rw [abs_div, abs_of_pos O.radius_pos, div_lt_one O.radius_pos]
    exact abs_lt_of_sq_lt_sq (by rw [← hsq]; exact lt_add_of_pos_right _ (sq_pos_of_pos hh))
      O.radius_pos.le
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  have ht : chordAngle O X ∈ Set.Ioo 0 π := ⟨Real.arccos_pos.mpr hr, Real.arccos_lt_pi.mpr hl⟩
  have hc : O.radius * Real.cos (chordAngle O X) = X := by
    rw [chordAngle, Real.cos_arccos hl.le hr.le, mul_div_cancel₀ _ O.radius_pos.ne']
  refine ⟨ht, hc, ?_⟩
  apply (sq_eq_sq₀ (mul_pos O.radius_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)).le hh.le).mp
  rw [mul_pow, Real.sin_sq, mul_sub, mul_one, ← mul_pow, hc, ← hsq, add_sub_cancel_left]

theorem chordAngle_eq_of_cos {O : Disk} {X θ : ℝ} (ht : θ ∈ Set.Ioo 0 π)
    (hc : O.radius * Real.cos θ = X) : chordAngle O X = θ := by
  rw [chordAngle, ← hc, mul_div_cancel_left₀ _ O.radius_pos.ne', Real.arccos_cos ht.1.le ht.2.le]

namespace GateCoordinates

variable {C j} {O Q : Disk} {X Y : ℝ}

theorem on_circle (h : GateCoordinates C j O X) (s : Side) : C.pos (.gate j s) ∈ O.circle := by
  rw [Disk.mem_circle, ← sq_eq_sq₀ dist_nonneg O.radius_pos.le, h.center,
    dist_gate_center_sq, h.radius_sq]

theorem offset_unique (h : GateCoordinates C j O X)
    (he : O.center = gateMidpoint C j + Y • C.normal j.castSucc.succ) : X = Y := by
  have hn : C.normal j.castSucc.succ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [C.norm_normal j]; exact one_ne_zero)
  exact (smul_left_inj hn).mp (add_left_cancel (h.center.symm.trans he))

theorem offset_lt_iff (h : GateCoordinates C j O X) (k : GateCoordinates C j Q Y) :
    X < Y ↔ x O.center < x Q.center := by
  rw [h.center, k.center]
  change _ ↔ x (gateMidpoint C j) + X * x (C.normal j.castSucc.succ) <
    x (gateMidpoint C j) + Y * x (C.normal j.castSucc.succ)
  rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_right (C.normal_x_pos j)]

theorem angle_mem (h : GateCoordinates C j O X) : chordAngle O X ∈ Set.Ioo 0 π :=
  (chordAngle_spec (gate_h_pos C j) h.radius_sq).1

theorem cos_eq (h : GateCoordinates C j O X) : O.radius * Real.cos (chordAngle O X) = X :=
  (chordAngle_spec (gate_h_pos C j) h.radius_sq).2.1

theorem sin_eq (h : GateCoordinates C j O X) :
    O.radius * Real.sin (chordAngle O X) = C.h j.castSucc.succ :=
  (chordAngle_spec (gate_h_pos C j) h.radius_sq).2.2

theorem center_angle (h : GateCoordinates C j O X) :
    O.center = gateMidpoint C j + (O.radius * Real.cos (chordAngle O X)) •
      unitDirection (normalAngle C j) := by
  rw [h.cos_eq, ← gate_normal, ← h.center]

theorem angle_unique (h : GateCoordinates C j O X) {θ : ℝ} (ht : θ ∈ Set.Ioo 0 π)
    (hc : O.center = gateMidpoint C j + (O.radius * Real.cos θ) • unitDirection (normalAngle C j)) :
    chordAngle O X = θ := by
  rw [← gate_normal] at hc
  exact chordAngle_eq_of_cos ht (h.offset_unique hc).symm

end GateCoordinates

end DelaunayChains.SaturatedGates
