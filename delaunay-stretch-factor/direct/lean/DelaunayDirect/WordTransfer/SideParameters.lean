module

public import DelaunayDirect.WordTransfer.QueryFrame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.WordTransfer.QueryFrame

open Real
open scoped InnerProductSpace

def vector (F : QueryFrame) (a b : ℝ) : Pt :=
  !₂[F.dx * a - F.dy * b, F.dy * a + F.dx * b]

theorem displacement_eq (F : QueryFrame) {P Q : Pt} {r a b : ℝ}
    (hx : F.X P - F.X Q = r * a) (hy : F.Y P - F.Y Q = r * b) :
    P - Q = r • F.vector a b := by
  rw [sub_eq_iff_eq_add]
  apply F.eq_of_coords
  · rw [sub_eq_iff_eq_add.mp hx, X, along_apply, along_apply]
    simp [x, y, vector]
    linear_combination -(r * a) * F.unit_direction
  · rw [sub_eq_iff_eq_add.mp hy, Y, along_apply, along_apply]
    simp [x, y, vector]
    linear_combination -(r * b) * F.unit_direction

theorem upper_semicircle {r a b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hsq : r ^ 2 = a ^ 2 + b ^ 2) :
    arccos (a / r) ∈ Set.Ioo 0 π ∧
    r * cos (arccos (a / r)) = a ∧ r * sin (arccos (a / r)) = b := by
  have h : |a / r| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    exact abs_lt_of_sq_lt_sq (hsq.symm ▸ lt_add_of_pos_right _ (sq_pos_of_pos hb)) hr.le
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  have hθ := arccos_pos.mpr hhi
  have hπ := arccos_lt_pi.mpr hlo
  have hc : r * cos (arccos (a / r)) = a := by
    rw [cos_arccos hlo.le hhi.le, mul_div_cancel₀ _ hr.ne']
  refine ⟨⟨hθ, hπ⟩, hc, ?_⟩
  apply (sq_eq_sq₀ (mul_pos hr (sin_pos_of_pos_of_lt_pi hθ hπ)).le hb.le).mp
  calc
    _ = r ^ 2 - (r * cos (arccos (a / r))) ^ 2 := by
      linear_combination r ^ 2 * sin_sq_add_cos_sq (arccos (a / r))
    _ = b ^ 2 := by rw [hc, hsq, add_sub_cancel_left]

structure CrossedSide (F : QueryFrame) where
  A : Pt
  B : Pt
  straddles : F.Straddles A B

namespace CrossedSide

variable {F : QueryFrame} (s : F.CrossedSide)

def W : Pt := midpoint ℝ s.A s.B
def x : ℝ := dist s.A s.B / 2
def φ : ℝ := arccos ((F.X s.A - F.X s.B) / dist s.A s.B)

theorem x_pos : 0 < s.x := s.straddles.halfLength_pos

theorem two_mul_x : 2 * s.x = dist s.A s.B := by rw [x, mul_div_cancel₀ _ two_ne_zero]

theorem direction :
    s.φ ∈ Set.Ioo 0 π ∧ F.X s.A - F.X s.B = 2 * s.x * cos s.φ ∧
      F.Y s.A - F.Y s.B = 2 * s.x * sin s.φ := by
  obtain ⟨hφ, hc, hs⟩ := upper_semicircle (dist_pos.mpr s.straddles.ne)
    s.straddles.gap_pos (F.dist_sq s.A s.B)
  rw [two_mul_x]
  exact ⟨hφ, hc.symm, hs.symm⟩

theorem sin_pos : 0 < sin s.φ :=
  sin_pos_of_pos_of_lt_pi s.direction.1.1 s.direction.1.2

theorem side_eq : s.A - s.B = (2 * s.x) • F.vector (cos s.φ) (sin s.φ) :=
  F.displacement_eq s.direction.2.1 s.direction.2.2

theorem midpoint_bound : |F.Y s.W| < s.x * sin s.φ := by
  have h := s.straddles.midpoint_bound
  rw [s.direction.2.2, mul_assoc, mul_div_cancel_left₀ _ two_ne_zero] at h
  exact h

def n : Pt := F.vector (sin s.φ) (-cos s.φ)

def tangent : Pt →ᵃ[ℝ] ℝ :=
  cos s.φ • (F.X - AffineMap.const ℝ Pt (F.X s.W)) +
  sin s.φ • (F.Y - AffineMap.const ℝ Pt (F.Y s.W))

def normal : Pt →ᵃ[ℝ] ℝ :=
  sin s.φ • (F.X - AffineMap.const ℝ Pt (F.X s.W)) -
  cos s.φ • (F.Y - AffineMap.const ℝ Pt (F.Y s.W))

theorem tangent_apply (P : Pt) :
    s.tangent P = cos s.φ * (F.X P - F.X s.W) + sin s.φ * (F.Y P - F.Y s.W) := rfl

theorem normal_apply (P : Pt) :
    s.normal P = sin s.φ * (F.X P - F.X s.W) - cos s.φ * (F.Y P - F.Y s.W) := rfl

theorem normal_eq_inner (P : Pt) : s.normal P = ⟪P - s.W, s.n⟫_ℝ := by
  rw [normal_apply, X, Y, along_sub, along_sub]
  simp [n, vector, PiLp.inner_apply, Fin.sum_univ_two, DelaunayDirect.x, y]
  ring

theorem normal_sub (P Q : Pt) :
    s.normal P - s.normal Q =
      sin s.φ * (F.X P - F.X Q) - cos s.φ * (F.Y P - F.Y Q) := by
  rw [normal_apply, normal_apply]
  ring

theorem normal_lt {P Q : Pt} (hy : F.Y P = F.Y Q) (hx : F.X P < F.X Q) :
    s.normal P < s.normal Q := by
  rw [← sub_pos, normal_sub, hy, sub_self, mul_zero, sub_zero]
  exact mul_pos s.sin_pos (sub_pos.mpr hx)

theorem dist_sq (P Q : Pt) :
    dist P Q ^ 2 = (s.tangent P - s.tangent Q) ^ 2 + (s.normal P - s.normal Q) ^ 2 := by
  have ht : s.tangent P - s.tangent Q =
      cos s.φ * (F.X P - F.X Q) + sin s.φ * (F.Y P - F.Y Q) := by
    rw [tangent_apply, tangent_apply]
    ring
  rw [F.dist_sq, ht, normal_sub]
  linear_combination -((F.X P - F.X Q) ^ 2 + (F.Y P - F.Y Q) ^ 2) *
    cos_sq_add_sin_sq s.φ

private theorem coords_along {P : Pt} {u : ℝ}
    (hx : F.X P - F.X s.W = u * cos s.φ) (hy : F.Y P - F.Y s.W = u * sin s.φ) :
    s.tangent P = u ∧ s.normal P = 0 := by
  rw [tangent_apply, normal_apply, hx, hy]
  constructor
  · linear_combination u * cos_sq_add_sin_sq s.φ
  · ring

theorem coords_A : s.tangent s.A = s.x ∧ s.normal s.A = 0 := by
  apply s.coords_along
  · rw [W, F.X_midpoint]
    linear_combination s.direction.2.1 / 2
  · rw [W, F.Y_midpoint]
    linear_combination s.direction.2.2 / 2

theorem coords_B : s.tangent s.B = -s.x ∧ s.normal s.B = 0 := by
  apply s.coords_along
  · rw [W, F.X_midpoint]
    linear_combination -s.direction.2.1 / 2
  · rw [W, F.Y_midpoint]
    linear_combination -s.direction.2.2 / 2

theorem normal_eq_zero {P : Pt} (hp : Wbtw ℝ s.A P s.B) : s.normal P = 0 := by
  have h := hp.map s.normal
  rwa [s.coords_A.2, s.coords_B.2, wbtw_self_iff] at h

structure Incident (T : Triangle) : Prop where
  upper : s.A ∈ T.vertices
  lower : s.B ∈ T.vertices

def ξ (T : Triangle) : ℝ := s.normal T.circumdisk.center
def t (T : Triangle) : ℝ := arccos (-s.ξ T / T.circumdisk.radius)

namespace Incident

variable {s} {T : Triangle} (h : s.Incident T)

include h

theorem center_tangent : s.tangent T.circumdisk.center = 0 := by
  have he : dist s.A T.circumdisk.center ^ 2 = dist s.B T.circumdisk.center ^ 2 := by
    rw [(T.circumdisk.mem_circle _).mp (T.on_circle h.upper),
      (T.circumdisk.mem_circle _).mp (T.on_circle h.lower)]
  rw [s.dist_sq, s.dist_sq, s.coords_A.1, s.coords_A.2, s.coords_B.1, s.coords_B.2] at he
  apply mul_left_cancel₀ s.x_pos.ne'
  linear_combination -he / 4

theorem center_X : F.X T.circumdisk.center = F.X s.W + s.ξ T * sin s.φ := by
  have ht := h.center_tangent
  rw [tangent_apply] at ht
  rw [ξ, normal_apply]
  linear_combination cos s.φ * ht - (F.X T.circumdisk.center - F.X s.W) *
    cos_sq_add_sin_sq s.φ

theorem center_Y : F.Y T.circumdisk.center = F.Y s.W - s.ξ T * cos s.φ := by
  have ht := h.center_tangent
  rw [tangent_apply] at ht
  rw [ξ, normal_apply]
  linear_combination sin s.φ * ht - (F.Y T.circumdisk.center - F.Y s.W) *
    cos_sq_add_sin_sq s.φ

theorem center_eq : T.circumdisk.center = s.W + s.ξ T • s.n := by
  rw [add_comm, ← sub_eq_iff_eq_add, n]
  apply F.displacement_eq
  · rw [h.center_X, add_sub_cancel_left]
  · rw [h.center_Y]
    ring

theorem radius_sq : T.circumdisk.radius ^ 2 = s.ξ T ^ 2 + s.x ^ 2 := by
  rw [← (T.circumdisk.mem_circle _).mp (T.on_circle h.upper), s.dist_sq, s.coords_A.1,
    s.coords_A.2, h.center_tangent, sub_zero, zero_sub, neg_sq, add_comm, ξ]

theorem power_eq (P : Pt) :
    T.circumdisk.power P = s.tangent P ^ 2 + s.normal P ^ 2 - s.x ^ 2 -
      2 * s.normal P * s.ξ T := by
  rw [Disk.power, s.dist_sq, h.center_tangent, h.radius_sq, ξ]
  ring

theorem circle_eq {P : Pt} (hp : P ∈ T.circumdisk.circle) :
    2 * s.normal P * s.ξ T = s.tangent P ^ 2 + s.normal P ^ 2 - s.x ^ 2 := by
  have he := (T.circumdisk.power_eq_zero_iff P).mpr hp
  rw [h.power_eq, sub_eq_zero] at he
  exact he.symm

theorem angle :
    s.t T ∈ Set.Ioo 0 π ∧ T.circumdisk.radius * cos (s.t T) = -s.ξ T ∧
      T.circumdisk.radius * sin (s.t T) = s.x :=
  upper_semicircle T.circumdisk.radius_pos s.x_pos (by rw [neg_sq, h.radius_sq])

theorem ξ_eq_neg_cot : s.ξ T = -s.x * cot (s.t T) := by
  have hs := sin_pos_of_pos_of_lt_pi h.angle.1.1 h.angle.1.2
  rw [cot_eq_cos_div_sin, ← h.angle.2.2, neg_mul, mul_assoc, mul_div_cancel₀ _ hs.ne',
    h.angle.2.1, neg_neg]

end Incident

end CrossedSide

end DelaunayDirect.WordTransfer.QueryFrame
