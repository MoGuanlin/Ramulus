import DelaunayChains.SignedCriterion.GateCoordinates

noncomputable section

namespace DelaunayChains.SignedCriterion.Gate
open Real Set

variable (G : Gate) {O O' : Disk}

def pencilDisk (X : ℝ) : Disk where
  center := !₂[G.midX + X * cos G.phi, G.midY + X * sin G.phi]
  radius := √(X ^ 2 + G.h ^ 2)
  radius_pos := sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos G.h_pos))

theorem offset_pencilDisk (X : ℝ) : G.offset (G.pencilDisk X) = X := by
  change (G.midX + X * cos G.phi - G.midX) / cos G.phi = X
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ G.cos_phi_pos.ne']

theorem onCircle_pencilDisk (X : ℝ) : G.OnCircle (G.pencilDisk X) := by
  have hx : x (G.pencilDisk X).center = G.midX + X * cos G.phi := rfl
  have hy : y (G.pencilDisk X).center = G.midY + X * sin G.phi := rfl
  have hr : (G.pencilDisk X).radius ^ 2 = X ^ 2 + G.h ^ 2 :=
    sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  constructor
  · rw [← Disk.power_eq_zero_iff, Disk.power, hr, dist_sq_coordinates, hx, hy, G.x_a, G.y_a]
    linear_combination (X ^ 2 + G.h ^ 2) * sin_sq_add_cos_sq G.phi
  · rw [← Disk.power_eq_zero_iff, Disk.power, hr, dist_sq_coordinates, hx, hy, G.x_b, G.y_b]
    linear_combination (X ^ 2 + G.h ^ 2) * sin_sq_add_cos_sq G.phi

theorem pencilDisk_offset (hO : G.OnCircle O) : G.pencilDisk (G.offset O) = O := by
  change G.pencilDisk (G.offset O) = Disk.mk O.center O.radius O.radius_pos
  rw [pencilDisk, Disk.mk.injEq]
  refine ⟨PiLp.ext (Fin.forall_fin_two.mpr ⟨(G.center_x O).symm, (G.center_y hO).symm⟩), ?_⟩
  rw [← G.radius_sq hO, sqrt_sq O.radius_pos.le]

theorem pencilDisk_inter {X Y : ℝ} (hne : X ≠ Y) :
    (G.pencilDisk X).circle ∩ (G.pencilDisk Y).circle = {G.a, G.b} := by
  have hd : G.pencilDisk X ≠ G.pencilDisk Y := by
    intro he
    exact hne (by rw [← G.offset_pencilDisk X, he, G.offset_pencilDisk])
  have hX := G.onCircle_pencilDisk X
  have hY := G.onCircle_pencilDisk Y
  exact Disk.circle_inter_circle_of_two hd (dist_pos.mp G.length_pos) ⟨hX.1, hY.1⟩ ⟨hX.2, hY.2⟩

theorem center_lt_iff_offset_lt (O O' : Disk) :
    x O.center < x O'.center ↔ G.offset O < G.offset O' := by
  rw [G.center_x O, G.center_x O', add_lt_add_iff_left, mul_lt_mul_iff_left₀ G.cos_phi_pos]

theorem radius_eq_div_sin (hO : G.OnCircle O) : O.radius = G.h / sin (G.theta O) :=
  (eq_div_iff (sin_pos_of_mem_Ioo (G.theta_mem hO)).ne').mpr (G.radius_mul_sin_theta hO)

theorem offset_eq_mul_cot (hO : G.OnCircle O) : G.offset O = G.h * cot (G.theta O) := by
  rw [← G.radius_mul_cos_theta hO, G.radius_eq_div_sin hO, cot_eq_cos_div_sin]
  ring

private theorem strictAntiOn_cot : StrictAntiOn cot (Ioo 0 π) := by
  intro a ha b hb hab
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    div_lt_div_iff₀ (sin_pos_of_mem_Ioo hb) (sin_pos_of_mem_Ioo ha),
    ← sub_pos, mul_comm (cos a), ← sin_sub]
  exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) ((sub_lt_self b ha.1).trans hb.2)

theorem center_lt_iff_theta_lt (hO : G.OnCircle O) (hO' : G.OnCircle O') :
    x O.center < x O'.center ↔ G.theta O' < G.theta O := by
  rw [G.center_lt_iff_offset_lt, G.offset_eq_mul_cot hO, G.offset_eq_mul_cot hO',
    mul_lt_mul_iff_right₀ G.h_pos, strictAntiOn_cot.lt_iff_gt (G.theta_mem hO) (G.theta_mem hO')]

theorem existsUnique_disk_of_theta {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ∃! O : Disk, G.OnCircle O ∧ G.theta O = θ := by
  have hO := G.onCircle_pencilDisk (G.h * cot θ)
  refine ⟨_, ⟨hO, ?_⟩, ?_⟩
  · apply strictAntiOn_cot.injOn (G.theta_mem hO) hθ
    apply mul_left_cancel₀ G.h_pos.ne'
    rw [← G.offset_eq_mul_cot hO, G.offset_pencilDisk]
  · rintro O ⟨hG, ht⟩
    rw [← ht, ← G.offset_eq_mul_cot hG, G.pencilDisk_offset hG]

end DelaunayChains.SignedCriterion.Gate
