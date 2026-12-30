module

public import DelaunayStretch.Criticality.RecordBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side Set
open scoped InnerProductSpace Real

namespace Disk

variable (O : Disk)

def centerAngle : ℝ := Real.arcsin (y O.center / O.radius)

theorem centerAngle_spec (h : |y O.center| < O.radius) :
    |O.centerAngle| < π / 2 ∧ Real.sin O.centerAngle = y O.center / O.radius := by
  have ht : |y O.center / O.radius| < 1 := by
    rwa [abs_div, abs_of_pos O.radius_pos, div_lt_one O.radius_pos]
  obtain ⟨hl, hr⟩ := abs_lt.mp ht
  exact ⟨abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr hl, Real.arcsin_lt_pi_div_two.mpr hr⟩,
    Real.sin_arcsin hl.le hr.le⟩

theorem arcHalfAngle_upper : O.arcHalfAngle upper = π / 2 + O.centerAngle := by
  rw [arcHalfAngle, height, neg_div, Real.arccos_eq_pi_div_two_sub_arcsin,
    Real.arcsin_neg, sub_neg_eq_add, centerAngle]

theorem arcHalfAngle_lower : O.arcHalfAngle lower = π / 2 - O.centerAngle := by
  rw [arcHalfAngle, height, neg_neg, Real.arccos_eq_pi_div_two_sub_arcsin, centerAngle]

theorem arcPos_mem_Ioo_iff (s : Side) (h : |y O.center| < O.radius)
    {p : Pt} (hp : p ∈ O.circle) :
    O.arcPos s p ∈ Ioo (-(O.arcHalfAngle s)) (O.arcHalfAngle s) ↔ 0 < s.height p := by
  obtain ⟨ha, hc⟩ := O.arcHalfAngle_spec s h
  have ht : |O.arcPos s p| ≤ π := Complex.abs_arg_le_pi _
  have he := O.height_arcPoint s (O.arcPos s p)
  rw [O.arcPoint_arcPos s hp] at he
  rw [he, ← neg_lt_iff_pos_add', ← hc, mul_lt_mul_iff_right₀ O.radius_pos,
    ← Real.cos_abs (O.arcPos s p), Real.strictAntiOn_cos.lt_iff_gt (Ioo_subset_Icc_self ha)
      ⟨abs_nonneg _, ht⟩, abs_lt, mem_Ioo]

end Disk

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def normalAngle : ℝ := directionAngle (C.normal j.castSucc.succ)

theorem normalAngle_spec :
    |C.normalAngle j| < π / 2 ∧
    Real.cos (C.normalAngle j) = x (C.normal j.castSucc.succ) ∧
    Real.sin (C.normalAngle j) = y (C.normal j.castSucc.succ) := by
  refine ⟨?_, directionAngle_spec (C.norm_normal j)⟩
  rw [normalAngle, directionAngle, Complex.abs_arg_lt_pi_div_two_iff]
  left
  simpa [x] using C.normal_x_pos j

theorem normal_eq_angle :
    C.normal j.castSucc.succ = !₂[Real.cos (C.normalAngle j), Real.sin (C.normalAngle j)] := by
  obtain ⟨_, hc, hs⟩ := C.normalAngle_spec j
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨hc.symm, hs.symm⟩)

def gateMidpoint : Pt := midpoint ℝ (C.pos (.gate j upper)) (C.pos (.gate j lower))

theorem gateMidpoint_mem : C.gateMidpoint j ∈ C.G j.castSucc.succ := by
  rw [G, tag_gate, tag_gate]
  exact midpoint_mem_segment _ _

theorem gate_endpoints :
    C.pos (.gate j upper) = C.gateMidpoint j +
      C.h j.castSucc.succ • quarterTurn (C.normal j.castSucc.succ) ∧
    C.pos (.gate j lower) = C.gateMidpoint j -
      C.h j.castSucc.succ • quarterTurn (C.normal j.castSucc.succ) := by
  have he : (⅟2 : ℝ) • (C.pos (.gate j upper) - C.pos (.gate j lower)) =
      C.h j.castSucc.succ • quarterTurn (C.normal j.castSucc.succ) := by
    rw [C.chord_eq_smul_quarterTurn_normal, smul_smul, invOf_eq_inv, h, div_eq_inv_mul]
  rw [gateMidpoint, ← he]
  constructor
  · rw [← sub_eq_iff_eq_add', left_sub_midpoint]
  · rw [← midpoint_sub_right, sub_sub_cancel]

def chordAngle (i : Fin (n + 1)) : ℝ :=
  Real.arccos (C.gateOffset j (C.disk i).center / (C.disk i).radius)

variable {i : Fin (n + 1)} (hi : i = j.castSucc ∨ i = j.succ)
include hi

theorem gate_on_incident (s : Side) : C.pos (.gate j s) ∈ (C.disk i).circle := by
  rcases hi with rfl | rfl
  · exact (C.gate_on j s).1
  · exact (C.gate_on j s).2

theorem inner_center_sub_gateMidpoint :
    ⟪(C.disk i).center - C.gateMidpoint j, C.pos (.gate j lower) - C.pos (.gate j upper)⟫_ℝ = 0 :=
  EuclideanGeometry.Sphere.inner_vsub_center_midpoint_vsub
    (s := ⟨(C.disk i).center, (C.disk i).radius⟩)
    (C.gate_on_incident j hi upper) (C.gate_on_incident j hi lower)

theorem center_sub_gateMidpoint :
    (C.disk i).center - C.gateMidpoint j =
      C.gateOffset j (C.disk i).center • C.normal j.castSucc.succ := by
  rw [C.eq_smul_normal_of_inner_chord_eq_zero j (C.inner_center_sub_gateMidpoint j hi),
    ← C.gateOffset_sub, C.gateOffset_eq_zero_of_mem_gate j (C.gateMidpoint_mem j), sub_zero]

theorem gateOffset_sq_add_h_sq :
    C.gateOffset j (C.disk i).center ^ 2 + C.h j.castSucc.succ ^ 2 = (C.disk i).radius ^ 2 := by
  have ho : ⟪(C.disk i).center - C.gateMidpoint j,
      C.pos (.gate j lower) - C.gateMidpoint j⟫_ℝ = 0 := by
    rw [gateMidpoint, right_sub_midpoint, real_inner_smul_right]
    exact mul_eq_zero_of_right _ (C.inner_center_sub_gateMidpoint j hi)
  have hd := ((C.disk i).mem_circle _).mp (C.gate_on_incident j hi lower)
  rw [← hd, dist_comm, dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (C.gateMidpoint j),
    norm_sub_sq_real, ho, mul_zero, sub_zero, C.center_sub_gateMidpoint j hi,
    norm_smul, C.norm_normal, mul_one, Real.norm_eq_abs, sq_abs,
    ← dist_eq_norm, gateMidpoint, dist_right_midpoint, Real.norm_two,
    h, g, tag_gate, tag_gate, div_eq_inv_mul]

theorem abs_gateOffset_center_lt_radius :
    |C.gateOffset j (C.disk i).center| < (C.disk i).radius := by
  have hh : 0 < C.h j.castSucc.succ := half_pos (C.g_pos j)
  rw [← abs_of_pos (C.disk i).radius_pos, ← sq_lt_sq, ← C.gateOffset_sq_add_h_sq j hi]
  exact lt_add_of_pos_right _ (sq_pos_of_pos hh)

theorem chordAngle_spec :
    C.chordAngle j i ∈ Ioo 0 π ∧
    (C.disk i).radius * Real.cos (C.chordAngle j i) = C.gateOffset j (C.disk i).center := by
  have hr := (C.disk i).radius_pos
  have ht : |C.gateOffset j (C.disk i).center / (C.disk i).radius| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    exact C.abs_gateOffset_center_lt_radius j hi
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  refine ⟨⟨Real.arccos_pos.mpr hu, Real.arccos_lt_pi.mpr hl⟩, ?_⟩
  rw [chordAngle, Real.cos_arccos hl.le hu.le, mul_div_cancel₀ _ hr.ne']

theorem radius_mul_sin_chordAngle :
    (C.disk i).radius * Real.sin (C.chordAngle j i) = C.h j.castSucc.succ := by
  obtain ⟨⟨hl, hu⟩, hc⟩ := C.chordAngle_spec j hi
  have hs := Real.sin_pos_of_pos_of_lt_pi hl hu
  have hh : 0 < C.h j.castSucc.succ := half_pos (C.g_pos j)
  apply (sq_eq_sq₀ (mul_pos (C.disk i).radius_pos hs).le hh.le).mp
  rw [mul_pow, Real.sin_sq, mul_sub, mul_one, ← mul_pow, hc,
    ← C.gateOffset_sq_add_h_sq j hi, add_sub_cancel_left]

theorem center_eq_gateMidpoint_add :
    (C.disk i).center = C.gateMidpoint j +
      ((C.disk i).radius * Real.cos (C.chordAngle j i)) •
        !₂[Real.cos (C.normalAngle j), Real.sin (C.normalAngle j)] := by
  rw [← C.normal_eq_angle j, (C.chordAngle_spec j hi).2, ← sub_eq_iff_eq_add',
    C.center_sub_gateMidpoint j hi]

theorem g_eq_two_mul_sin_chordAngle :
    C.g j.castSucc.succ = 2 * (C.disk i).radius * Real.sin (C.chordAngle j i) := by
  rw [mul_assoc, C.radius_mul_sin_chordAngle j hi, h, mul_div_cancel₀ _ two_ne_zero]

theorem gate_eq_arcPoint :
    C.pos (.gate j upper) =
      (C.disk i).arcPoint upper (C.chordAngle j i - C.normalAngle j - π / 2) ∧
    C.pos (.gate j lower) =
      (C.disk i).arcPoint lower (C.chordAngle j i + C.normalAngle j - π / 2) := by
  obtain ⟨hu, hl⟩ := C.gate_endpoints j
  rw [hu, hl, ← C.radius_mul_sin_chordAngle j hi, C.normal_eq_angle j]
  simp only [Disk.arcPoint, C.center_eq_gateMidpoint_add j hi, Real.sin_sub_pi_div_two,
    Real.cos_sub_pi_div_two]
  simp only [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
  constructor <;> refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [quarterTurn, x, y] <;> ring

theorem arcPos_gate :
    (C.disk i).arcPos upper (C.pos (.gate j upper)) =
      C.chordAngle j i - C.normalAngle j - π / 2 ∧
    (C.disk i).arcPos lower (C.pos (.gate j lower)) =
      C.chordAngle j i + C.normalAngle j - π / 2 := by
  obtain ⟨hu, hl⟩ := C.gate_eq_arcPoint j hi
  obtain ⟨hφl, hφr⟩ := abs_lt.mp (C.normalAngle_spec j).1
  obtain ⟨hθl, hθr⟩ := (C.chordAngle_spec j hi).1
  rw [hu, hl]
  constructor <;> apply Disk.arcPos_arcPoint <;> constructor <;>
    linarith only [hφl, hφr, hθl, hθr]

theorem chordAngle_bounds :
    |(C.disk i).centerAngle - C.normalAngle j| < C.chordAngle j i ∧
    C.chordAngle j i < π - |(C.disk i).centerAngle + C.normalAngle j| := by
  have h := C.abs_y_center_lt_radius i
  have hu := ((C.disk i).arcPos_mem_Ioo_iff upper h
    (C.gate_on_incident j hi upper)).mpr (C.straddle j).1
  have hl := ((C.disk i).arcPos_mem_Ioo_iff lower h
    (C.gate_on_incident j hi lower)).mpr (neg_pos.mpr (C.straddle j).2)
  obtain ⟨ha, hb⟩ := C.arcPos_gate j hi
  rw [ha, Disk.arcHalfAngle_upper] at hu
  rw [hb, Disk.arcHalfAngle_lower] at hl
  rw [lt_sub_comm, abs_lt, abs_lt]
  exact ⟨⟨by linarith only [hu.1], by linarith only [hl.1]⟩,
    ⟨by linarith only [hu.2], by linarith only [hl.2]⟩⟩

end DiskChain
end DelaunayStretch
