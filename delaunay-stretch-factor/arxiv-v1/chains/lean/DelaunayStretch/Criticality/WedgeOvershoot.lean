module

public import DelaunayStretch.Criticality.WedgeTipMotion
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Real Set Side
open scoped Topology

theorem deriv_nonneg_of_isLocalMaxOn_Iic {f : ℝ → ℝ} {a f' : ℝ}
    (hm : IsLocalMaxOn f (Iic a) a) (hd : HasDerivAt f f' a) : 0 ≤ f' := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [hm.mono Iio_subset_Iic_self, self_mem_nhdsWithin] with t ht (hlt : t < a)
  rw [slope_comm]
  exact (slope_nonneg_iff_of_le hlt.le).mpr ht

namespace Wedge

def halfWidth (z : ℝ) : ℝ := √(1 - z ^ 2)

theorem mul_halfWidth_div {r : ℝ} (hr : 0 < r) (u : ℝ) :
    r * halfWidth (u / r) = √(r ^ 2 - u ^ 2) := by
  have he : r ^ 2 - u ^ 2 = r ^ 2 * (1 - (u / r) ^ 2) := by
    field_simp
  rw [he, sqrt_mul (sq_nonneg _), sqrt_sq hr.le, halfWidth]

theorem halfWidth_sq {z : ℝ} (h : 0 < halfWidth z) :
    halfWidth z ^ 2 = 1 - z ^ 2 :=
  sq_sqrt (sqrt_pos.mp h).le

theorem halfWidth_sq_sub {B H : ℝ} (hc : 0 < halfWidth B)
    (hv : halfWidth B < halfWidth (H - B)) (hH : 0 < H) :
    halfWidth (H - B) ^ 2 - halfWidth B ^ 2 = H * (2 * B - H) ∧ H < 2 * B := by
  have he : halfWidth (H - B) ^ 2 - halfWidth B ^ 2 = H * (2 * B - H) := by
    rw [halfWidth_sq (hc.trans hv), halfWidth_sq hc]
    ring
  have hp := sub_pos.mpr ((sq_lt_sq₀ hc.le (hc.trans hv).le).mpr hv)
  rw [he, mul_pos_iff_of_pos_left hH, sub_pos] at hp
  exact ⟨he, hp⟩

theorem overshoot_le {d L r c V : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hd : 0 < d) (hdv : d ≤ r * (V - c)) (hL : 2 * r * c ≤ L) :
    d + d ^ 2 / L ≤ r * (V ^ 2 - c ^ 2) / (2 * c) := by
  have hs := (sq_le_sq₀ hd.le (hd.le.trans hdv)).mpr hdv
  calc
    _ ≤ r * (V - c) + (r * (V - c)) ^ 2 / (2 * r * c) :=
      add_le_add hdv (div_le_div₀ (sq_nonneg _) hs (mul_pos (mul_pos zero_lt_two hr) hc) hL)
    _ = _ := by field_simp; ring

end Wedge

open Wedge

theorem Disk.horizontal_offset_of_mem_circle (O : Disk) {T : Pt} (ht : T ∈ O.circle) :
    let B := y O.center / O.radius
    let H := y T / O.radius
    |x T - x O.center| = O.radius * halfWidth (H - B) := by
  have he := dist_sq_coordinates T O.center
  rw [(O.mem_circle T).mp ht] at he
  dsimp only
  rw [← sub_div, mul_halfWidth_div O.radius_pos, he, add_sub_cancel_right, sqrt_sq_eq_abs]

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1)) {T : Pt}

theorem axial_halfWidth_bounds :
    let O := C.disk i
    let c := halfWidth (y O.center / O.radius)
    0 < c ∧ x (C.pos .source) ≤ x O.center - O.radius * c ∧
      x O.center + O.radius * c ≤ x (C.pos .sink) ∧ 2 * O.radius * c ≤ C.L := by
  intro O c
  have he : O.radius * c = √(O.radius ^ 2 - y O.center ^ 2) :=
    mul_halfWidth_div O.radius_pos _
  have hw := O.axialLeft_lt_axialRight_iff.mpr (C.abs_y_center_lt_radius i)
  have hl := C.axial_width_le_L i
  change O.axialRight - O.axialLeft ≤ C.L at hl
  rw [Disk.axialLeft, Disk.axialRight, ← he] at hw hl
  refine ⟨(mul_pos_iff_of_pos_left O.radius_pos).mp ?_, ?_, ?_, ?_⟩
  · linarith only [hw]
  · rw [he]
    exact (C.axial_bounds i).1
  · rw [he]
    exact (C.axial_bounds i).2
  · linarith only [hl]

theorem rotationSpan_overshoot_of_mem_circle (ht : T ∈ (C.disk i).circle)
    (hp : 0 < deriv (deriv (C.rotationSpan T)) 0) :
    let O := C.disk i
    let B := y O.center / O.radius
    let H := y T / O.radius
    ∃ d > 0, (x T = x (C.pos .source) - d ∨ x T = x (C.pos .sink) + d) ∧
      d ≤ O.radius * (halfWidth (H - B) - halfWidth B) ∧
      deriv (deriv (C.rotationSpan T)) 0 = d + d ^ 2 / C.L := by
  obtain ⟨d, hd, hx, he⟩ := C.rotationSpan_overshoot hp
  obtain ⟨_, hl, hu, _⟩ := C.axial_halfWidth_bounds i
  refine ⟨d, hd, hx, ?_, he⟩
  rw [mul_sub, ← (C.disk i).horizontal_offset_of_mem_circle ht]
  rcases hx with hx | hx
  · linarith only [hx, hl, neg_le_abs (x T - x (C.disk i).center)]
  · linarith only [hx, hu, le_abs_self (x T - x (C.disk i).center)]

theorem rotationSpan_height_bounds (ht : T ∈ (C.disk i).circle) (hy : 0 < y T)
    (hp : 0 < deriv (deriv (C.rotationSpan T)) 0) :
    let O := C.disk i
    let B := y O.center / O.radius
    let H := y T / O.radius
    H ∈ Ioo 0 (2 * B) ∧
      deriv (deriv (C.rotationSpan T)) 0 ≤ O.radius * (H * (2 * B - H)) / (2 * halfWidth B) := by
  obtain ⟨d, hd, _, hdv, he⟩ := C.rotationSpan_overshoot_of_mem_circle i ht hp
  obtain ⟨hc, _, _, hL⟩ := C.axial_halfWidth_bounds i
  have hr := (C.disk i).radius_pos
  have hv := sub_pos.mp ((mul_pos_iff_of_pos_left hr).mp (hd.trans_le hdv))
  obtain ⟨hs, hH⟩ := halfWidth_sq_sub hc hv (div_pos hy hr)
  refine ⟨⟨div_pos hy hr, hH⟩, ?_⟩
  rw [he, ← hs]
  exact overshoot_le hr hc hd hdv hL

end DiskChain

namespace Wedge

theorem sqrt_le_mul_halfWidth {ρ B : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ B) (hB : B ≤ 1 / ρ) :
    √(ρ ^ 2 - 1) ≤ ρ * halfWidth B := by
  have hs := (sq_le_sq₀ hb (hb.trans hB)).mpr hB
  calc
    _ = ρ * halfWidth (1 / ρ) := by rw [mul_halfWidth_div hρ, one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub_left hs 1)) hρ.le

theorem normalized_overshoot_le {ρ r B H j ℓ : ℝ} (hρ : 1 < ρ) (hr : 0 < r)
    (hH : H ∈ Ioo 0 (2 * B)) (hB : B ≤ 1 / ρ) (hj : j = ρ * H / 2)
    (hℓ : ℓ ≤ r * (H * (2 * B - H)) / (2 * halfWidth B)) :
    j ∈ Ioo 0 1 ∧ ρ * ℓ / (2 * r) ≤ j * (1 - j) / √(ρ ^ 2 - 1) := by
  have hp := zero_lt_one.trans hρ
  have hb := (le_div_iff₀' hp).mp hB
  have hj₀ : 0 < j := hj.symm ▸ half_pos (mul_pos hp hH.1)
  have hjB : j < ρ * B := by
    rw [hj]
    linarith only [mul_lt_mul_of_pos_left hH.2 hp]
  have hj₁ := hjB.trans_le hb
  have hs : 0 < √(ρ ^ 2 - 1) := sqrt_pos.mpr (sub_pos.mpr ((one_lt_sq_iff₀ hp.le).mpr hρ))
  have hden := sqrt_le_mul_halfWidth hp (by linarith only [hH.1, hH.2]) hB
  have hc := (mul_pos_iff_of_pos_left hp).mp (hs.trans_le hden)
  refine ⟨⟨hj₀, hj₁⟩, ?_⟩
  calc
    _ ≤ ρ * (r * (H * (2 * B - H)) / (2 * halfWidth B)) / (2 * r) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ hp.le) (mul_pos zero_lt_two hr).le
    _ = j * (ρ * B - j) / (ρ * halfWidth B) := by
      rw [hj]
      field_simp
    _ ≤ _ := div_le_div₀ (mul_nonneg hj₀.le (sub_nonneg.mpr hj₁.le))
      (mul_le_mul_of_nonneg_left (sub_le_sub hb le_rfl) hj₀.le) hs hden

end Wedge
end DelaunayStretch
