import DelaunayChains.SaturatedGates.GateArcPositions
import DelaunayChains.SaturatedGates.OppositeCrossings
import DelaunayChains.SaturatedGates.PencilGeometry
import DelaunayChains.SaturatedGates.SignedPencil

noncomputable section
namespace DelaunayChains.SaturatedGates
open Interfaces Ladder ODEModel Side SignedState
open scoped Real

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def gateEta : ℝ := y (gateMidpoint C j) / C.h j.castSucc.succ

theorem mul_gateEta : C.h j.castSucc.succ * gateEta C j = y (gateMidpoint C j) :=
  mul_div_cancel₀ _ (gate_h_pos C j).ne'

theorem gateEta_lt : |gateEta C j| < Real.cos (normalAngle C j) := by
  apply (pencil_straddle_iff _ _ (gate_h_pos C j)).mp
  rw [← (gate_endpoints C j).1, ← (gate_endpoints C j).2]
  exact C.straddle j

theorem contact_x_pencil :
    x (C.contact j.castSucc.succ) = x (gateMidpoint C j) +
      C.h j.castSucc.succ * gateEta C j * Real.tan (normalAngle C j) := by
  have ha := contact_x_eq C j upper
  have hb := contact_x_eq C j lower
  rw [(gate_endpoints C j).1] at ha
  rw [(gate_endpoints C j).2] at hb
  rw [mul_gateEta]
  simp only [x, y, PiLp.add_apply, PiLp.sub_apply] at ha hb ⊢
  linarith only [ha, hb]

theorem pencilDisk_coordinates (X : ℝ) :
    GateCoordinates C j (pencilDisk (gateMidpoint C j) (normalAngle C j) (gate_h_pos C j) X) X := by
  refine ⟨by rw [gate_normal]; rfl, ?_⟩
  exact (Real.sq_sqrt (add_nonneg (sq_nonneg X) (sq_nonneg _))).symm

theorem gateCoordinates_iff (O : Disk) :
    (∃! X, GateCoordinates C j O X) ↔ ∀ s, C.pos (.gate j s) ∈ O.circle := by
  constructor
  · rintro ⟨X, h, _⟩
    exact h.on_circle
  · intro h
    obtain ⟨X, rfl, _⟩ := (mem_pencil_iff (gateMidpoint C j) (normalAngle_mem C j) O
      (gate_h_pos C j)).mp (by
        rw [← (gate_endpoints C j).1, ← (gate_endpoints C j).2]
        exact ⟨h upper, h lower⟩)
    exact ⟨X, pencilDisk_coordinates C j X, fun _ k =>
      k.offset_unique (pencilDisk_coordinates C j X).center⟩

def SignedState.diskW (s : SignedState) (H : Potential) (U : ℝ) (O : Disk) (c : Pt) : ℝ :=
  s.W H U (diskAngle O) O.radius (x O.center) (x c)

namespace GateCoordinates

variable {C j} {O Q : Disk} {X Y U : ℝ} (h : GateCoordinates C j O X)
include h

theorem radius_eq_div_sin :
    O.radius = C.h j.castSucc.succ / Real.sin (chordAngle O X) :=
  (eq_div_iff (Real.sin_pos_of_pos_of_lt_pi h.angle_mem.1 h.angle_mem.2).ne').mpr h.sin_eq

theorem pencilX_eq : pencilX (C.h j.castSucc.succ) (chordAngle O X) = X := by
  rw [pencilX, ← mul_div_assoc, ← h.sin_eq, mul_right_comm,
    mul_div_cancel_right₀ _ (Real.sin_pos_of_pos_of_lt_pi h.angle_mem.1 h.angle_mem.2).ne',
    h.cos_eq]

theorem center_x : x O.center = x (gateMidpoint C j) + X * Real.cos (normalAngle C j) := by
  rw [h.center, gate_normal]
  rfl

theorem height_ratio :
    y O.center / O.radius = gateEta C j * Real.sin (chordAngle O X) +
      Real.cos (chordAngle O X) * Real.sin (normalAngle C j) := by
  have hy : y O.center = y (gateMidpoint C j) +
      O.radius * Real.cos (chordAngle O X) * Real.sin (normalAngle C j) :=
    congrArg y h.center_angle
  rw [div_eq_iff O.radius_pos.ne', hy, ← mul_gateEta, ← h.sin_eq]
  ring

theorem diskAngle_eq_pencilGamma :
    diskAngle O = pencilGamma (normalAngle C j) (gateEta C j) (chordAngle O X) :=
  congrArg Real.arcsin h.height_ratio

theorem axis_width : |y O.center| < O.radius := by
  have hn : C.pos (.gate j upper) ≠ C.pos (.gate j lower) :=
    fun he => ((C.straddle j).2.trans (C.straddle j).1).ne' (congrArg y he)
  have hd := Metric.mem_ball.mp (openSegment_subset_ball_of_ne
    (Metric.sphere_subset_closedBall (h.on_circle upper))
    (Metric.sphere_subset_closedBall (h.on_circle lower)) hn (C.contact_mem j))
  rw [← sq_lt_sq₀ dist_nonneg O.radius_pos.le, dist_sq_coordinates, C.axis, zero_sub, neg_sq] at hd
  exact abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hd) O.radius_pos.le

theorem sin_diskAngle :
    Real.sin (diskAngle O) = gateEta C j * Real.sin (chordAngle O X) +
      Real.cos (chordAngle O X) * Real.sin (normalAngle C j) := by
  have hb : |y O.center / O.radius| < 1 := by
    rw [abs_div, abs_of_pos O.radius_pos, div_lt_one O.radius_pos]
    exact h.axis_width
  obtain ⟨hl, hr⟩ := abs_lt.mp hb
  rw [diskAngle, Real.sin_arcsin hl.le hr.le, h.height_ratio]

theorem contact_sub_center :
    x (C.contact j.castSucc.succ) - x O.center =
      C.h j.castSucc.succ * gateEta C j * Real.tan (normalAngle C j) -
        X * Real.cos (normalAngle C j) := by
  rw [contact_x_pencil, h.center_x, add_sub_add_left_eq_sub]

theorem contact_sub_center_angle :
    let φ := normalAngle C j
    x (C.contact j.castSucc.succ) - x O.center =
      O.radius * ((Real.sin (diskAngle O) * Real.sin φ - Real.cos (chordAngle O X)) /
        Real.cos φ) := by
  intro φ
  have hc : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo (normalAngle_mem C j)).ne'
  rw [h.contact_sub_center, h.sin_diskAngle, Real.tan_eq_sin_div_cos,
    ← mul_div_assoc, ← mul_div_assoc, eq_div_iff hc, sub_mul, div_mul_cancel₀ _ hc]
  linear_combination
    -(gateEta C j * Real.sin φ) * h.sin_eq + Real.cos φ ^ 2 * h.cos_eq -
    O.radius * Real.cos (chordAngle O X) * Real.sin_sq_add_cos_sq φ

theorem onPencil_valid (σ : Bool) :
    (onPencil σ (normalAngle C j) (chordAngle O X)).Valid (diskAngle O) := by
  rw [h.diskAngle_eq_pencilGamma]
  exact (pencil_valid σ (abs_lt.mpr (normalAngle_mem C j)) (gateEta_lt C j) h.angle_mem).1

theorem onPencil_δ (σ : Bool) :
    (onPencil σ (normalAngle C j) (chordAngle O X)).δ O.radius =
      (if σ then 1 else -1) * C.g j.castSucc.succ := by
  rw [h.radius_eq_div_sin, δ_onPencil h.angle_mem, DiskChain.h, mul_div_cancel₀ _ two_ne_zero]

theorem onPencil_ψ (σ : Bool) :
    (onPencil σ (normalAngle C j) (chordAngle O X)).ψ =
      normalAngle C j + (if σ then 1 else -1) * C.g j.castSucc.succ / (2 * O.radius) := by
  rw [← h.onPencil_δ σ, δ, φ_onPencil, mul_div_cancel_left₀ _ (mul_pos two_pos O.radius_pos).ne',
    add_sub_cancel]

theorem onPencil_positions (σ : Bool) :
    let s := onPencil σ (normalAngle C j) (chordAngle O X)
    arcFromLeft O upper (C.pos (.gate j upper)) = s.qPlus (diskAngle O) ∧
    arcFromLeft O lower (C.pos (.gate j lower)) = s.qMinus (diskAngle O) := by
  simp only [h.arcFromLeft_upper, h.arcFromLeft_lower, qPlus, qMinus, φ_onPencil]
  exact ⟨rfl, rfl⟩

theorem diskW_eq_pencilW (H : Potential) (U : ℝ) (σ : Bool) :
    (onPencil σ (normalAngle C j) (chordAngle O X)).diskW H U O (C.contact j.castSucc.succ) =
      pencilW H U σ (normalAngle C j) (gateEta C j) (C.h j.castSucc.succ)
        (x (gateMidpoint C j)) (chordAngle O X) := by
  rw [diskW, pencilW, h.pencilX_eq, h.center_x, contact_x_pencil,
    h.diskAngle_eq_pencilGamma, h.radius_eq_div_sin]

theorem diskW_div_h (H : Potential) (U : ℝ) (σ : Bool) :
    (onPencil σ (normalAngle C j) (chordAngle O X)).diskW H U O (C.contact j.castSucc.succ) /
        C.h j.castSucc.succ =
      pencilExpr H U σ (normalAngle C j) (gateEta C j) (chordAngle O X) := by
  rw [h.diskW_eq_pencilW, pencilW_eq, mul_div_cancel_left₀ _ (gate_h_pos C j).ne']

theorem angle_lt_iff (k : GateCoordinates C j Q Y) :
    chordAngle Q Y < chordAngle O X ↔ x O.center < x Q.center := by
  rw [← (pencilX_strictAntiOn (gate_h_pos C j)).lt_iff_gt h.angle_mem k.angle_mem,
    h.pencilX_eq, k.pencilX_eq, h.offset_lt_iff k]

theorem diskW_le (k : GateCoordinates C j Q Y) (K : SignedPotentialCriterion U) (σ : Bool)
    (ho : x O.center < x Q.center) :
    (onPencil σ (normalAngle C j) (chordAngle Q Y)).diskW K.H U Q (C.contact j.castSucc.succ) ≤
    (onPencil σ (normalAngle C j) (chordAngle O X)).diskW K.H U O (C.contact j.castSucc.succ) := by
  rw [h.diskW_eq_pencilW, k.diskW_eq_pencilW]
  apply pencil_le K σ _ (abs_lt.mpr (normalAngle_mem C j)) (gateEta_lt C j)
    (gate_h_pos C j) h.angle_mem k.angle_mem
  rwa [h.pencilX_eq, k.pencilX_eq, h.offset_lt_iff k]

end GateCoordinates

theorem pencilDisk_chordAngle {θ : ℝ} (ht : θ ∈ Set.Ioo 0 π) :
    let X := pencilX (C.h j.castSucc.succ) θ
    chordAngle (pencilDisk (gateMidpoint C j) (normalAngle C j) (gate_h_pos C j) X) X = θ := by
  intro X
  have h := pencilDisk_coordinates C j X
  exact (pencilX_strictAntiOn (gate_h_pos C j)).injOn h.angle_mem ht h.pencilX_eq

theorem gate_pencil_iff (H : Potential) (U : ℝ) (σ : Bool) :
    MonotoneOn (pencilExpr H U σ (normalAngle C j) (gateEta C j)) (Set.Ioo 0 π) ↔
    ∀ ⦃O Q : Disk⦄ ⦃X Y : ℝ⦄, GateCoordinates C j O X → GateCoordinates C j Q Y →
      x O.center < x Q.center →
      (onPencil σ (normalAngle C j) (chordAngle Q Y)).diskW H U Q (C.contact j.castSucc.succ) ≤
      (onPencil σ (normalAngle C j) (chordAngle O X)).diskW H U O (C.contact j.castSucc.succ) := by
  rw [pencil_iff H (x (gateMidpoint C j)) (gate_h_pos C j)]
  constructor
  · intro hm O Q X Y h k ho
    rw [h.diskW_eq_pencilW, k.diskW_eq_pencilW]
    apply hm h.angle_mem k.angle_mem
    rwa [h.pencilX_eq, k.pencilX_eq, h.offset_lt_iff k]
  · intro hw a b ha hb hx
    have h := pencilDisk_coordinates C j (pencilX (C.h j.castSucc.succ) a)
    have k := pencilDisk_coordinates C j (pencilX (C.h j.castSucc.succ) b)
    have he := hw h k ((h.offset_lt_iff k).mp hx)
    rwa [h.diskW_eq_pencilW, k.diskW_eq_pencilW, pencilDisk_chordAngle C j ha,
      pencilDisk_chordAngle C j hb] at he

end DelaunayChains.SaturatedGates
