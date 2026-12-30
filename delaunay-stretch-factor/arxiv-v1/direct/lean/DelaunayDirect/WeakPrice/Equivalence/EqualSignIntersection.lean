module

public import DelaunayDirect.WeakPrice.Equivalence.ChordSeparation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.EqualSignSegment

open Real Set AffineMap
open scoped ContDiff

variable {e b a u : ℝ} (p : EqualSignSegment e b)

def v (a : ℝ) : ℝ := p.H a 0 / (p.H a 0 - p.H a 1)

theorem H_gap_pos (ha : a ∈ Icc e b) : 0 < p.H a 0 - p.H a 1 :=
  sub_pos.mpr (p.H_endpoints ha).2.2

theorem H_eq (a u : ℝ) : p.H a u = p.H a 0 - u * (p.H a 0 - p.H a 1) := by
  rw [p.H_affine a u]
  ring

theorem H_eq_zero_iff (ha : a ∈ Icc e b) : p.H a u = 0 ↔ u = p.v a := by
  rw [p.H_eq a u, sub_eq_zero, eq_comm, v, eq_div_iff (p.H_gap_pos ha).ne']

theorem H_v (ha : a ∈ Icc e b) : p.H a (p.v a) = 0 :=
  (p.H_eq_zero_iff ha).mpr rfl

theorem mapsTo_v : MapsTo p.v (Icc e b) (Icc 0 1) := by
  intro a ha
  obtain ⟨h₀, h₁, _⟩ := p.H_endpoints ha
  exact ⟨div_nonneg h₀ (p.H_gap_pos ha).le,
    (div_le_one (p.H_gap_pos ha)).mpr (le_sub_iff_add_le.mpr (add_le_of_nonpos_right h₁))⟩

@[simp] theorem v_start : p.v e = 0 :=
  ((p.H_eq_zero_iff (left_mem_Icc.mpr p.lt.le)).mp p.H_start).symm

@[simp] theorem v_end : p.v b = 1 :=
  ((p.H_eq_zero_iff (right_mem_Icc.mpr p.lt.le)).mp p.H_end).symm

def z (a : ℝ) : ℝ := (Complex.exp (↑(sin a - sin e) * Complex.I) * p.point (p.v a)).im

def position (a : ℝ) : ℝ := p.z a / sin a

include p in
theorem sin_pos (ha : a ∈ Icc e b) : 0 < sin a :=
  sin_pos_of_pos_of_lt_pi (p.pos.trans_le ha.1) (ha.2.trans_lt p.lt_pi)

theorem z_eq (ha : a ∈ Icc e b) : p.z a = sin a * p.position a :=
  (mul_div_cancel₀ _ (p.sin_pos ha).ne').symm

theorem mapsTo_position : MapsTo p.position (Icc e b) (Ioo (-1) 1) :=
  fun _ ha => chordPosition_mem (Icc_subset_Ioo p.pos p.lt_pi ha)
    (p.H_v ha) (p.norm_point_lt_one (p.mapsTo_v ha))

theorem rotatedMark_eq_point (ha : a ∈ Icc e b) :
    rotatedMark e a (p.z a) = p.point (p.v a) := by
  rw [p.z_eq ha, ← chordMark_eq_rotatedMark]
  exact chordMark_chordPosition (Icc_subset_Ioo p.pos p.lt_pi ha) (p.H_v ha)

@[simp] theorem z_start : p.z e = sin e * p.r := by
  simp [z]

@[simp] theorem z_end : p.z b = sin b * p.s := by
  rw [z, v_end, point_one, exp_mul_chordMark_self, Z_im]

@[simp] theorem position_start : p.position e = p.r := by
  rw [position, z_start, mul_div_cancel_left₀ _ (p.sin_pos (left_mem_Icc.mpr p.lt.le)).ne']

@[simp] theorem position_end : p.position b = p.s := by
  rw [position, z_end, mul_div_cancel_left₀ _ (p.sin_pos (right_mem_Icc.mpr p.lt.le)).ne']

private theorem contDiff_rotation (e : ℝ) :
    ContDiff ℝ ∞ (fun a => Complex.exp (↑(sin a - sin e) * Complex.I)) :=
  ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.sub contDiff_const)).mul
    contDiff_const).cexp

theorem contDiff_H (u : ℝ) : ContDiff ℝ ∞ (fun a => p.H a u) :=
  (Complex.reCLM.contDiff.comp ((contDiff_rotation e).mul contDiff_const)).sub Real.contDiff_cos

theorem contDiffAt_v (ha : a ∈ Icc e b) : ContDiffAt ℝ ∞ p.v a :=
  (p.contDiff_H 0).contDiffAt.div ((p.contDiff_H 0).sub (p.contDiff_H 1)).contDiffAt
    (p.H_gap_pos ha).ne'

theorem contDiffAt_z (ha : a ∈ Icc e b) : ContDiffAt ℝ ∞ p.z a := by
  have hY : ContDiff ℝ ∞ p.point := contDiff_lineMap _ _
  exact Complex.imCLM.contDiff.contDiffAt.comp a ((contDiff_rotation e).contDiffAt.mul
    (hY.contDiffAt.comp a (p.contDiffAt_v ha)))

theorem contDiffAt_position (ha : a ∈ Icc e b) : ContDiffAt ℝ ∞ p.position a :=
  (p.contDiffAt_z ha).div Real.contDiff_sin.contDiffAt (p.sin_pos ha).ne'

theorem hasDerivAt_H_angle (a u : ℝ) :
    HasDerivAt (fun t => p.H t u)
      (sin a - cos a * (Complex.exp (↑(sin a - sin e) * Complex.I) * p.point u).im) a := by
  have hφ := (((Real.hasDerivAt_sin a).sub_const (sin e)).ofReal_comp.mul_const
    Complex.I).cexp.mul_const (p.point u)
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hφ).fun_sub
    (Real.hasDerivAt_cos a)).congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem normalSpeed_eq (ha : a ∈ Icc e b) :
    normalSpeed a (p.position a) = sin a - cos a * p.z a := by
  rw [normalSpeed, mul_sub, mul_one, mul_left_comm, ← p.z_eq ha]

theorem H_angle_pos (ha : a ∈ Icc e b) : 0 < sin a - cos a * p.z a := by
  rw [← p.normalSpeed_eq ha]
  exact normalSpeed_pos (Icc_subset_Ioo p.pos p.lt_pi ha) (p.mapsTo_position ha)

theorem hasDerivAt_v (ha : a ∈ Icc e b) :
    HasDerivAt p.v ((sin a - cos a * p.z a) / (p.H a 0 - p.H a 1)) a := by
  have h₀ := ((p.contDiff_H 0).differentiable (by simp) a).hasDerivAt
  have hd := (((p.contDiff_H 0).sub (p.contDiff_H 1)).differentiable (by simp) a).hasDerivAt
  have h : HasDerivAt (fun t => p.H t (p.v a)) (sin a - cos a * p.z a) a :=
    p.hasDerivAt_H_angle a (p.v a)
  rw [funext (fun t => p.H_eq t (p.v a))] at h
  rw [h.unique (h₀.fun_sub (hd.const_mul (p.v a)))]
  have hn := (p.H_gap_pos ha).ne'
  refine (h₀.fun_div hd hn).congr_deriv ?_
  rw [v]
  field_simp

theorem deriv_v_pos (ha : a ∈ Icc e b) : 0 < deriv p.v a := by
  rw [(p.hasDerivAt_v ha).deriv]
  exact div_pos (p.H_angle_pos ha) (p.H_gap_pos ha)

theorem hasDerivAt_point (u : ℝ) : HasDerivAt p.point (p.point 1 - p.point 0) u := by
  simp only [point, lineMap_apply_zero, lineMap_apply_one]
  exact hasDerivAt_lineMap

theorem hasDerivAt_z (ha : a ∈ Icc e b) : HasDerivAt p.z (deriv p.z a) a :=
  ((p.contDiffAt_z ha).differentiableAt (by simp)).hasDerivAt

theorem markVelocity_eq (ha : a ∈ Icc e b) :
    markVelocity e a (p.position a) (deriv p.z a) =
      deriv p.v a • (p.point 1 - p.point 0) := by
  have hX := hasDerivAt_rotatedMark e (p.hasDerivAt_z ha) (p.z_eq ha)
  have hY := (p.hasDerivAt_point (p.v a)).scomp a (p.hasDerivAt_v ha).differentiableAt.hasDerivAt
  exact (uniqueDiffOn_Icc p.lt a ha).eq_deriv _ hX.hasDerivWithinAt
    (hY.hasDerivWithinAt.congr_of_mem (fun _ ht => p.rotatedMark_eq_point ht) ha)

theorem markSpeed_eq (ha : a ∈ Icc e b) :
    markSpeed a (p.position a) (deriv p.z a) =
      deriv p.v a * markDistance (Δ 1 1 e b) e b p.r p.s := by
  rw [← norm_markVelocity e, p.markVelocity_eq ha, norm_smul, Real.norm_eq_abs,
    abs_of_pos (p.deriv_v_pos ha), p.markDistance_eq, norm_sub_rev]

def graph : Set (ℝ × ℝ) := (fun a => (a, p.position a)) '' Icc e b

theorem mem_graph (ha : a ∈ Icc e b) : (a, p.position a) ∈ p.graph :=
  ⟨a, ha, rfl⟩

theorem isCompact_graph : IsCompact p.graph := by
  have hc : ContinuousOn p.position (Icc e b) :=
    fun _ ha => (p.contDiffAt_position ha).continuousAt.continuousWithinAt
  exact isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hc)

theorem graph_subset : p.graph ⊆ Ioo 0 π ×ˢ Ioo (-1 : ℝ) 1 := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨Icc_subset_Ioo p.pos p.lt_pi ha, p.mapsTo_position ha⟩

end DelaunayDirect.SaturatedPrice.EqualSignSegment
