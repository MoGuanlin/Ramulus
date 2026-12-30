module

public import DelaunayDirect.UpperDirect.TerminalUnitLabels
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap
open scoped ComplexConjugate

variable {α ψ φ x y b c γ t : ℝ}

def transitDet (X Y : ℂ) : ℝ := X.re * Y.im - X.im * Y.re

theorem transitDet_eq_im (X Y : ℂ) : transitDet X Y = (conj X * Y).im := by
  rw [transitDet, Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul, sub_eq_add_neg]

theorem transitDet_eq_sin (X Y : ℂ) :
    transitDet X Y = ‖X‖ * ‖Y‖ * sin (Y.arg - X.arg) := by
  rw [transitDet_eq_im]
  conv_lhs => rw [← circleMap_zero_norm_arg X, ← circleMap_zero_norm_arg Y]
  rw [conj_circleMap_zero, circleMap_zero_mul, circleMap_zero_im, add_comm (-X.arg), sub_eq_add_neg]

theorem transitDet_lineMap (X Y : ℂ) (s t : ℝ) :
    transitDet (lineMap X Y s) (lineMap X Y t) = (t - s) * transitDet X Y := by
  simp only [transitDet, lineMap_apply_module, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem arg_lt_of_transitDet_pos {X Y : ℂ} (hy : 0 ≤ Y.im) (hd : 0 < transitDet X Y) :
    X.arg < Y.arg := by
  by_contra! h
  have hπ : -π ≤ Y.arg - X.arg := by
    linarith only [Complex.arg_nonneg_iff.mpr hy, X.arg_le_pi]
  rw [transitDet_eq_sin] at hd
  exact hd.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr h) hπ))

theorem arg_smul_unitVertex (hφ : φ ∈ Ioo 0 π) (hx : 0 < x) :
    (x • unitVertex φ).arg = φ := by
  rw [Complex.real_smul, Complex.arg_ofReal_mul hx, unitVertex, circleMap_zero, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
    ⟨(neg_lt_zero.mpr pi_pos).trans hφ.1, hφ.2.le⟩

theorem mem_unitDisk_iff (Z : ℂ) :
    Z ∈ Metric.ball (Complex.I / 2) (1 / 2) ↔ ‖Z‖ ^ 2 < Z.im := by
  rw [Metric.mem_ball, ← sq_lt_sq₀ dist_nonneg (half_pos zero_lt_one).le, dist_eq_norm]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im]
  constructor <;> intro h <;> linarith only [h]

theorem smul_unitVertex_mem_ball (hφ : φ ∈ Ioo 0 π) (hx : x ∈ Ioo 0 1) :
    x • unitVertex φ ∈ Metric.ball (Complex.I / 2) (1 / 2) := by
  have hs := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  rw [mem_unitDisk_iff, ← Complex.norm_mul_sin_arg, arg_smul_unitVertex hφ hx.1,
    norm_smul_unitVertex (Ioo_subset_Icc_self hφ) hx.1.le, sq]
  exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hs hx.2) (mul_pos hx.1 hs)

theorem lipschitzOnWith_readingParam :
    LipschitzOnWith (Real.toNNReal (1 / 2)) readingParam (Icc 0 π) := by
  refine LipschitzOnWith.of_le_add_mul' _ fun u hu v hv => ?_
  rcases le_total u v with h | h
  · exact (strictMonoOn_readingParam.monotoneOn hu hv h).trans
      (le_add_of_nonneg_right (mul_nonneg (half_pos zero_lt_one).le dist_nonneg))
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [(readingParam_sub_mem hv hu h).2]

structure UnitTransit (α ψ : ℝ) where
  x : ℝ
  y : ℝ
  pos : 0 < α
  lt : α < ψ
  lt_pi : ψ < π
  left : x ∈ Ioo 0 1
  right : y ∈ Ioo 0 1

def UnitLabelBounds.transit (hl : UnitLabelBounds α ψ b c) (hx : x ∈ Ioo 0 1)
    (hy : y ∈ Ioo 0 1) : UnitTransit α ψ :=
  ⟨x, y, hl.pos, hl.lt, hl.lt_pi, hx, hy⟩

namespace UnitTransit

variable (p : UnitTransit α ψ)

def X : ℂ := p.x • unitVertex α
def Y : ℂ := p.y • unitVertex ψ
def point (t : ℝ) : ℂ := lineMap p.X p.Y t
def angle (t : ℝ) : ℝ := (p.point t).arg
def radius (t : ℝ) : ℝ := ‖p.point t‖
def fraction (t : ℝ) : ℝ := p.radius t / sin (p.angle t)

@[simp] theorem point_zero : p.point 0 = p.X := lineMap_apply_zero _ _
@[simp] theorem point_one : p.point 1 = p.Y := lineMap_apply_one _ _

@[simp] theorem angle_zero : p.angle 0 = α := by
  rw [angle, point_zero]
  exact arg_smul_unitVertex ⟨p.pos, p.lt.trans p.lt_pi⟩ p.left.1

@[simp] theorem angle_one : p.angle 1 = ψ := by
  rw [angle, point_one]
  exact arg_smul_unitVertex ⟨p.pos.trans p.lt, p.lt_pi⟩ p.right.1

theorem point_mem_ball (ht : t ∈ Icc 0 1) :
    p.point t ∈ Metric.ball (Complex.I / 2) (1 / 2) :=
  (convex_ball _ _).lineMap_mem
    (smul_unitVertex_mem_ball ⟨p.pos, p.lt.trans p.lt_pi⟩ p.left)
    (smul_unitVertex_mem_ball ⟨p.pos.trans p.lt, p.lt_pi⟩ p.right) ht

theorem norm_sq_lt_im (ht : t ∈ Icc 0 1) : ‖p.point t‖ ^ 2 < (p.point t).im :=
  (mem_unitDisk_iff _).mp (p.point_mem_ball ht)

theorem im_pos (ht : t ∈ Icc 0 1) : 0 < (p.point t).im :=
  (sq_nonneg _).trans_lt (p.norm_sq_lt_im ht)

theorem radius_pos (ht : t ∈ Icc 0 1) : 0 < p.radius t :=
  (p.im_pos ht).trans_le (Complex.im_le_norm _)

theorem det_pos : 0 < transitDet p.X p.Y := by
  rw [← p.point_zero, ← p.point_one, transitDet_eq_sin]
  change 0 < p.radius 0 * p.radius 1 * sin (p.angle 1 - p.angle 0)
  rw [angle_one, angle_zero]
  exact mul_pos (mul_pos (p.radius_pos (left_mem_Icc.mpr zero_le_one))
    (p.radius_pos (right_mem_Icc.mpr zero_le_one)))
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr p.lt) ((sub_lt_self _ p.pos).trans p.lt_pi))

theorem dist_pos : 0 < dist p.Y p.X := by
  refine _root_.dist_pos.mpr fun h => p.det_pos.ne' ?_
  rw [h, transitDet, mul_comm, sub_self]

theorem strictMonoOn_angle : StrictMonoOn p.angle (Icc 0 1) := by
  intro s _ t ht h
  apply arg_lt_of_transitDet_pos (p.im_pos ht).le
  rw [point, point, transitDet_lineMap]
  exact mul_pos (sub_pos.mpr h) p.det_pos

theorem continuous_point : Continuous p.point := lineMap_continuous

theorem continuousOn_angle : ContinuousOn p.angle (Icc 0 1) :=
  Complex.continuousOn_arg.comp p.continuous_point.continuousOn
    (fun _ ht => Or.inr (p.im_pos ht).ne')

theorem angle_image : p.angle '' Icc 0 1 = Icc α ψ := by
  rw [p.continuousOn_angle.image_Icc_of_monotoneOn zero_le_one p.strictMonoOn_angle.monotoneOn,
    angle_zero, angle_one]

theorem mapsTo_angle : MapsTo p.angle (Icc 0 1) (Icc α ψ) :=
  mapsTo_iff_image_subset.mpr p.angle_image.le

theorem angle_mem (ht : t ∈ Icc 0 1) : p.angle t ∈ Ioo 0 π :=
  Icc_subset_Ioo p.pos p.lt_pi (p.mapsTo_angle ht)

theorem sin_angle_pos (ht : t ∈ Icc 0 1) : 0 < sin (p.angle t) :=
  sin_pos_of_pos_of_lt_pi (p.angle_mem ht).1 (p.angle_mem ht).2

theorem radius_lt_sin (ht : t ∈ Icc 0 1) : p.radius t < sin (p.angle t) := by
  have h := p.norm_sq_lt_im ht
  rw [sq, ← Complex.norm_mul_sin_arg] at h
  exact lt_of_mul_lt_mul_left h (norm_nonneg _)

theorem mapsTo_fraction : MapsTo p.fraction (Icc 0 1) (Ioo 0 1) :=
  fun _ ht => ⟨div_pos (p.radius_pos ht) (p.sin_angle_pos ht),
    (div_lt_one (p.sin_angle_pos ht)).mpr (p.radius_lt_sin ht)⟩

theorem continuous_radius : Continuous p.radius := p.continuous_point.norm

theorem continuousOn_fraction : ContinuousOn p.fraction (Icc 0 1) :=
  p.continuous_radius.continuousOn.div (continuous_sin.comp_continuousOn p.continuousOn_angle)
    (fun _ ht => (p.sin_angle_pos ht).ne')

theorem exists_pos_le_radius : ∃ m > 0, ∀ t ∈ Icc 0 1, m ≤ p.radius t :=
  isCompact_Icc.exists_forall_le' p.continuous_radius.continuousOn (fun _ ht => p.radius_pos ht)

def arguments (b c γ t : ℝ) : ℝ × ℝ × ℝ :=
  (readingParam (p.angle t), unitSlope (unitLabel α ψ b c) γ (p.angle t), p.fraction t)

theorem continuousOn_arguments (hl : UnitLabelBounds α ψ b c) (hγ : 0 ≤ γ) :
    ContinuousOn (p.arguments b c γ) (Icc 0 1) :=
  (lipschitzOnWith_readingParam.continuousOn.comp p.continuousOn_angle
    (fun _ ht => Ioo_subset_Icc_self (p.angle_mem ht))).prodMk
    (((hl.lipschitzOnWith_unitSlope hγ).continuousOn.comp
      p.continuousOn_angle p.mapsTo_angle).prodMk p.continuousOn_fraction)

theorem compact_arguments (hl : UnitLabelBounds α ψ b c) (hγ : γ ∈ Ioo 0 1) :
    IsCompact (p.arguments b c γ '' Icc 0 1) ∧
      p.arguments b c γ '' Icc 0 1 ⊆ Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1 := by
  refine ⟨isCompact_Icc.image_of_continuousOn (p.continuousOn_arguments hl hγ.1.le),
    mapsTo_iff_image_subset.mp ?_⟩
  exact fun _ ht => ⟨mapsTo_readingParam (p.angle_mem ht),
    hl.mapsTo_unitSlope hγ (p.mapsTo_angle ht), p.mapsTo_fraction ht⟩

end UnitTransit

end DelaunayDirect.TerminalRefinement
