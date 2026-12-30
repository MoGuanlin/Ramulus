module

public import DelaunayDirect.EdgeReading.Boundary
public import DelaunayDirect.EdgeReading.Hinge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section

namespace DelaunayDirect.EdgeReading

open Real Set
open scoped EuclideanSpace RealInnerProductSpace

theorem planeArea_eq_det (P Q : Point) :
    planeOrientation.areaForm P Q = P 0 * Q 1 - P 1 * Q 0 := by
  rw [Orientation.areaForm_to_volumeForm,
    planeOrientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply, Matrix.det_fin_two, mul_comm (P 1)]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem planeArea_polar (p α q γ : ℝ) :
    planeOrientation.areaForm (polar p α) (polar q γ) = p * q * sin (γ - α) := by
  rw [planeArea_eq_det, sin_sub]
  change p * cos α * (q * sin γ) - p * sin α * (q * cos γ) = _
  ring

def upperAngle (P : Point) : ℝ := π / 2 - arctan (P 0 / P 1)

theorem upperAngle_polar {p α : ℝ} (hp : 0 < p) (hα : α ∈ Ioo 0 π) :
    upperAngle (polar p α) = α := by
  have ht : tan (π / 2 - α) = cos α / sin α := by
    rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
  change π / 2 - arctan (p * cos α / (p * sin α)) = α
  rw [mul_div_mul_left _ _ hp.ne', ← ht, arctan_tan (by linarith only [hα.2])
    (sub_lt_self _ hα.1), sub_sub_cancel]

theorem polar_norm_upperAngle {P : Point} (hy : 0 < P 1) :
    polar ‖P‖ (upperAngle P) = P := by
  let a := arctan (P 0 / P 1)
  have hc : 0 < cos a := cos_arctan_pos _
  have he : polar (P 1 / cos a) (π / 2 - a) = P := by
    ext i
    fin_cases i
    · change P 1 / cos a * cos (π / 2 - a) = P 0
      rw [cos_pi_div_two_sub, div_mul_eq_mul_div, mul_div_assoc, ← tan_eq_sin_div_cos,
        show tan a = P 0 / P 1 from tan_arctan _, mul_div_cancel₀ _ hy.ne']
    · change P 1 / cos a * sin (π / 2 - a) = P 1
      rw [sin_pi_div_two_sub, div_mul_cancel₀ _ hc.ne']
  have hn := congrArg norm he
  rw [norm_polar, abs_of_pos (div_pos hy hc)] at hn
  rw [← hn]
  exact he

theorem hasDerivAt_upperAngle {z : ℝ → Point} {v : Point} {s : ℝ}
    (hz : HasDerivAt z v s) (hy : 0 < z s 1) :
    HasDerivAt (fun t => upperAngle (z t)) (planeOrientation.areaForm (z s) v / ‖z s‖ ^ 2) s := by
  have coord (i : Fin 2) : HasDerivAt (fun t => z t i) (v i) s :=
    (EuclideanSpace.proj i : Point →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hz
  refine (((coord 0).fun_div (coord 1) hy.ne').arctan.const_sub (π / 2)).congr_deriv ?_
  rw [planeArea_eq_det, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  field_simp
  ring

structure PolarSegment (T : NormalizedFace) where
  p : ℝ
  q : ℝ
  hp : p ∈ Ioc 0 (sin T.α)
  hq : q ∈ Ioc 0 (sin T.γ)

namespace PolarSegment

variable {T : NormalizedFace} (S : PolarSegment T) {s : ℝ}

def X : Point := polar S.p T.α
def Y : Point := polar S.q T.γ

def z (s : ℝ) : Point := AffineMap.lineMap S.X S.Y s

def r (s : ℝ) : ℝ := ‖S.z s‖
def θ (s : ℝ) : ℝ := upperAngle (S.z s)

@[simp] theorem z_zero : S.z 0 = S.X := AffineMap.lineMap_apply_zero _ _
@[simp] theorem z_one : S.z 1 = S.Y := AffineMap.lineMap_apply_one _ _

@[simp] theorem r_zero : S.r 0 = S.p := by
  rw [r, S.z_zero, X, norm_polar, abs_of_pos S.hp.1]

@[simp] theorem r_one : S.r 1 = S.q := by
  rw [r, S.z_one, Y, norm_polar, abs_of_pos S.hq.1]

@[simp] theorem θ_zero : S.θ 0 = T.α := by
  rw [θ, S.z_zero]
  exact upperAngle_polar S.hp.1 (T.angle_mem (left_mem_Icc.mpr T.α_lt_γ.le))

@[simp] theorem θ_one : S.θ 1 = T.γ := by
  rw [θ, S.z_one]
  exact upperAngle_polar S.hq.1 (T.angle_mem (right_mem_Icc.mpr T.α_lt_γ.le))

theorem second_pos (hs : s ∈ Icc (0 : ℝ) 1) : 0 < S.z s 1 := by
  have hx : 0 < S.X 1 := mul_pos S.hp.1 (T.sin_pos (left_mem_Icc.mpr T.α_lt_γ.le))
  have hy : 0 < S.Y 1 := mul_pos S.hq.1 (T.sin_pos (right_mem_Icc.mpr T.α_lt_γ.le))
  rcases hs.1.eq_or_lt with h | h
  · rwa [← h, S.z_zero]
  rw [z, AffineMap.lineMap_apply_module]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hx.le) (mul_pos h hy)

theorem r_pos (hs : s ∈ Icc (0 : ℝ) 1) : 0 < S.r s := by
  apply norm_pos_iff.mpr
  intro he
  exact (S.second_pos hs).ne' (by rw [he]; rfl)

theorem polar_eq (hs : s ∈ Icc (0 : ℝ) 1) : polar (S.r s) (S.θ s) = S.z s :=
  polar_norm_upperAngle (S.second_pos hs)

theorem det_pos : 0 < planeOrientation.areaForm S.X S.Y := by
  rw [X, Y, planeArea_polar]
  exact mul_pos (mul_pos S.hp.1 S.hq.1) T.sin_gap_pos

theorem area_velocity (s : ℝ) :
    planeOrientation.areaForm (S.z s) (S.Y - S.X) = planeOrientation.areaForm S.X S.Y := by
  rw [z, AffineMap.lineMap_apply_module', map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, Orientation.areaForm_apply_self, smul_zero, zero_add, map_sub,
    Orientation.areaForm_apply_self, sub_zero]

def r' (s : ℝ) : ℝ := ⟪S.z s, S.Y - S.X⟫ / S.r s
def θ' (s : ℝ) : ℝ := planeOrientation.areaForm S.X S.Y / S.r s ^ 2

theorem hasDerivAt_z (s : ℝ) : HasDerivAt S.z (S.Y - S.X) s :=
  AffineMap.hasDerivAt_lineMap

theorem hasDerivAt_r (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt S.r (S.r' s) s := by
  have h := (S.hasDerivAt_z s).norm_sq.sqrt (pow_ne_zero 2 (S.r_pos hs).ne')
  simp only [sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  exact h

theorem hasDerivAt_θ (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt S.θ (S.θ' s) s := by
  have h := hasDerivAt_upperAngle (S.hasDerivAt_z s) (S.second_pos hs)
  rw [S.area_velocity] at h
  exact h

theorem θ'_pos (hs : s ∈ Icc (0 : ℝ) 1) : 0 < S.θ' s :=
  div_pos S.det_pos (pow_pos (S.r_pos hs) 2)

theorem speed_sq (hs : s ∈ Icc (0 : ℝ) 1) :
    S.r' s ^ 2 + (S.r s * S.θ' s) ^ 2 = dist S.X S.Y ^ 2 := by
  have h := planeOrientation.inner_sq_add_areaForm_sq (S.z s) (S.Y - S.X)
  rw [S.area_velocity] at h
  have hr := S.r_pos hs
  rw [r', θ', dist_comm, dist_eq_norm]
  field_simp
  exact h

theorem speed (hs : s ∈ Icc (0 : ℝ) 1) :
    √(S.r' s ^ 2 + (S.r s * S.θ' s) ^ 2) = dist S.X S.Y := by
  rw [S.speed_sq hs, sqrt_sq dist_nonneg]

theorem continuousOn_r : ContinuousOn S.r (Icc 0 1) :=
  fun _ hs => (S.hasDerivAt_r hs).continuousAt.continuousWithinAt

theorem continuousOn_θ : ContinuousOn S.θ (Icc 0 1) :=
  fun _ hs => (S.hasDerivAt_θ hs).continuousAt.continuousWithinAt

theorem strictMonoOn_θ : StrictMonoOn S.θ (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) S.continuousOn_θ ?_
  intro s hs
  rw [(S.hasDerivAt_θ (interior_subset hs)).deriv]
  exact S.θ'_pos (interior_subset hs)

theorem θ_mem (hs : s ∈ Icc (0 : ℝ) 1) : S.θ s ∈ Icc T.α T.γ := by
  have hm := S.strictMonoOn_θ.monotoneOn
  rw [← S.θ_zero, ← S.θ_one]
  exact ⟨hm (left_mem_Icc.mpr zero_le_one) hs hs.1, hm hs (right_mem_Icc.mpr zero_le_one) hs.2⟩

theorem r_mem (hs : s ∈ Icc (0 : ℝ) 1) : S.r s ∈ Ioc 0 (sin (S.θ s)) := by
  have hθ := T.angle_mem.trans Ioo_subset_Icc_self
  refine ⟨S.r_pos hs, (polar_mem_closedBall_iff (S.r_pos hs).le (hθ (S.θ_mem hs))).mp ?_⟩
  rw [S.polar_eq hs]
  exact (convex_closedBall _ _).lineMap_mem
    ((polar_mem_closedBall_iff S.hp.1.le (hθ (left_mem_Icc.mpr T.α_lt_γ.le))).mpr S.hp.2)
    ((polar_mem_closedBall_iff S.hq.1.le (hθ (right_mem_Icc.mpr T.α_lt_γ.le))).mpr S.hq.2) hs

theorem mapsTo_sector : MapsTo (fun s => (S.r s, S.θ s)) (Icc 0 1) T.sector :=
  fun _ hs => ⟨S.θ_mem hs, Ioc_subset_Icc_self (S.r_mem hs)⟩

end PolarSegment

end DelaunayDirect.EdgeReading
