import DelaunayChains.SignedPotential.Piecewise
import DelaunayChains.SignedPotential.SlideGeometry

namespace DelaunayChains.SignedPotential

open ODEModel Interfaces Set Real

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S)

def heightPiece (upper : Bool) : Set ℝ := if upper then Icc 0 1 else Icc (-1) 0

def B_o_z (upper : Bool) (x z : ℝ) : ℝ :=
  if upper then -1 - (1 - x ^ 3) * (-1 - B_coef S.C (minAngle B z))
  else B_coef S.C (minAngle B (-z))

theorem hasDerivWithinAt_B_o {s : Set ℝ} {θ dx dz : ℝ} {x z : ℝ → ℝ} {upper : Bool}
    (hθ : θ ∈ s) (hx : HasDerivWithinAt x dx s θ) (hz : HasDerivWithinAt z dz s θ)
    (hm : MapsTo z s (heightPiece upper)) :
    HasDerivWithinAt (fun y => B_o B (x y) (z y))
      (B_o_x B (x θ) (z θ) * dx + B_o_z B upper (x θ) (z θ) * dz) s θ := by
  cases upper
  · have hn : MapsTo (fun y => -z y) s (Icc 0 1) := by
      intro y hy
      simpa only [neg_mem_Icc_iff, neg_zero] using (show z y ∈ Icc (-1) 0 from hm hy)
    have hd := (hasDerivWithinAt_R_dual_unit B (hn hθ)).comp θ hz.fun_neg hn
    refine (hd.congr_deriv ?_).congr_of_mem (fun y hy => B_o_of_nonpos B _ (hm hy).2) hθ
    rw [B_o_x_of_nonpos B _ (hm hθ).2]
    simp [B_o_z]
  have hd := (hasDerivWithinAt_D_dual_unit B (hm hθ)).comp θ hz hm
  refine ((hz.fun_neg.fun_sub (((hx.fun_pow 3).const_sub 1).fun_mul hd)).congr_deriv
    ?_).congr_of_mem (fun y hy => B_o_of_nonneg B _ (hm hy).1) hθ
  rw [B_o_x_of_nonneg B _ (hm hθ).1]
  simp only [B_o_z, ↓reduceIte, Function.comp_apply, Nat.cast_ofNat]
  ring

theorem B_o_z_abs_le (upper : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    |B_o_z B upper x z| ≤ S.C := by
  have hC : 1 ≤ S.C := le_trans (by norm_num [C_lo18]) S.hC_lo.le
  have hB (g : ℝ) : |B_coef S.C g| ≤ S.C := by
    have hc := zero_le_one.trans hC
    rw [B_coef, abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_sin_le_one g)
  cases upper
  · exact hB (minAngle B (-z))
  have hx₃ := pow_nonneg hx.1 3
  have he : 0 ≤ 1 - x ^ 3 := sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)
  have heq : B_o_z B true x z = x ^ 3 * (-1) + (1 - x ^ 3) * B_coef S.C (minAngle B z) := by
    simp only [B_o_z, ↓reduceIte]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hx₃, abs_of_nonneg he, abs_neg, abs_one]
  linarith only [mul_le_mul_of_nonneg_left hC hx₃,
    mul_le_mul_of_nonneg_left (hB (minAngle B z)) he]

theorem slide_projection {C d p : ℝ} (hd : |d| ≤ C) (hp : 0 < cos p) :
    √(C ^ 2 - d ^ 2) ≤ C / cos p - d * tan p := by
  have hs := sq_sqrt (sub_nonneg.mpr (sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2))
  rw [tan_eq_sin_div_cos, ← mul_div_assoc, ← sub_div, le_div_iff₀ hp, le_sub_iff_add_le]
  apply le_of_sq_le_sq _ ((abs_nonneg d).trans hd)
  calc
    _ ≤ ((√(C ^ 2 - d ^ 2)) ^ 2 + d ^ 2) * (sin p ^ 2 + cos p ^ 2) := by
      nlinarith only [sq_nonneg (√(C ^ 2 - d ^ 2) * sin p - d * cos p)]
    _ = C ^ 2 := by rw [hs, sub_add_cancel, sin_sq_add_cos_sq, mul_one]

def slideValue (x z d : ℝ) : ℝ :=
  let t := √(1 - x ^ 2)
  t * (1 + x * z) * √(S.C ^ 2 - d ^ 2) - 1 + x * B_o B x z -
    x * (x + z) * d - t ^ 2 * B_o_x B x z

private theorem f_eq_signed_B_o {side : Bool} {c : ℝ} (hc : 0 ≤ -signVal side * c) (z : ℝ) :
    f B c z = signVal side * B_o B (-signVal side * c) (signVal side * z) := by
  cases side <;> simp [signVal] at hc ⊢
  · exact f_of_nonneg B hc z
  exact f_of_nonpos B hc z

variable {σ side upper : Bool} {γ ψ θ : ℝ}

def slideRate (t x z p d : ℝ) : ℝ :=
  t * (1 + x * z) * (S.C / cos p - d * tan p) - 1 + x * B_o B x z -
    x * (x + z) * d - t ^ 2 * B_o_x B x z

theorem hasDerivWithinAt_H_piece {s : Set ℝ} (h : SignedDomain σ γ ψ θ) (hθ : θ ∈ s)
    (hm : MapsTo (fun y => (-signVal side * cos y, signVal side * crossingHeight σ γ ψ y))
      s (Icc 0 1 ×ˢ heightPiece upper)) :
    let x := -signVal side * cos θ
    let z := signVal side * crossingHeight σ γ ψ θ
    HasDerivWithinAt (H B σ γ ψ)
      (slideRate B (sin θ) x z (signedAngle σ ψ θ) (B_o_z B upper x z)) s θ := by
  have hx := ((hasDerivAt_cos θ).const_mul (-signVal side)).hasDerivWithinAt (s := s)
  have hz := ((hasDerivAt_crossingHeight h).const_mul (signVal side)).hasDerivWithinAt (s := s)
  have hb := (hasDerivWithinAt_B_o B hθ hx hz (upper := upper)
    (fun _ hy => (hm hy).2)).const_mul (signVal side)
  have ho := ((hasDerivAt_id' θ).const_sub L_pi2).fun_add
    ((hasDerivAt_crossingOffset h).const_mul S.C)
  have hd := ho.hasDerivWithinAt.fun_sub ((hasDerivAt_sin θ).hasDerivWithinAt.fun_mul hb)
  refine (hd.congr_deriv ?_).congr_of_mem ?_ hθ
  · have ht := (sin_pos_of_mem_Ioo (signedDomain_angles h).2.2).ne'
    have hc := (cos_signedAngle_pos h).ne'
    cases side <;> simp only [slideRate, heightRate, signVal, Bool.false_eq_true, ↓reduceIte] <;>
      field_simp <;> ring
  intro y hy
  rw [H, f_eq_signed_B_o B (side := side) (hm hy).1.1]

theorem slideValue_le_slideRate {x z p d : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hx : x = -signVal side * cos θ) (hz : |z| < 1) (hd : |d| ≤ S.C) (hp : 0 < cos p) :
    slideValue B x z d ≤ slideRate B (sin θ) x z p d := by
  have ht := sin_pos_of_mem_Ioo hθ
  have hcos : |x| = |cos θ| := by rw [hx, abs_mul, abs_neg, abs_signVal, one_mul]
  have hs : √(1 - x ^ 2) = sin θ := by
    rw [← sq_abs x, hcos, sq_abs, ← sin_sq, sqrt_sq ht.le]
  have hpos : 0 < 1 + x * z := by
    have h : |x * z| < 1 := by
      rw [abs_mul, hcos]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans_lt hz
    linarith only [(abs_lt.mp h).1]
  simp only [slideValue, slideRate, hs]
  gcongr
  exact slide_projection hd hp

def slidePiece (σ : Bool) (γ ψ : ℝ) (i : Bool × Bool) : Set ℝ :=
  (fun θ => (-signVal i.1 * cos θ, signVal i.1 * crossingHeight σ γ ψ θ)) ⁻¹'
    (Icc 0 1 ×ˢ heightPiece i.2)

theorem slidePiece_cover (h : SignedDomain σ γ ψ θ) : ∃ i, θ ∈ slidePiece σ γ ψ i := by
  obtain ⟨side, hs⟩ : ∃ side, -signVal side * cos θ ∈ Icc (0 : ℝ) 1 := by
    rcases le_total (cos θ) 0 with hc | hc
    · exact ⟨true, by simpa [signVal] using And.intro hc (neg_le.mpr (neg_one_le_cos θ))⟩
    exact ⟨false, by simpa [signVal] using And.intro hc (cos_le_one θ)⟩
  have hz : |signVal side * crossingHeight σ γ ψ θ| < 1 := by
    rw [abs_mul, abs_signVal, one_mul]
    exact crossingHeight_abs_lt_one h
  rcases le_total (signVal side * crossingHeight σ γ ψ θ) 0 with hl | hu
  · exact ⟨(side, false), hs, (abs_lt.mp hz).1.le, hl⟩
  exact ⟨(side, true), hs, hu, (abs_lt.mp hz).2.le⟩

theorem isClosed_slidePiece {a b : ℝ} (hab : Icc a b ⊆ {θ | SignedDomain σ γ ψ θ})
    (i : Bool × Bool) : IsClosed (Icc a b ∩ slidePiece σ γ ψ i) := by
  have hz := (continuousOn_crossingHeight σ γ ψ).mono hab
  have hp : IsClosed (heightPiece i.2) := by unfold heightPiece; split <;> exact isClosed_Icc
  exact ((continuousOn_const.mul continuous_cos.continuousOn).prodMk
    (continuousOn_const.mul hz)).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Icc.prod hp)

theorem one_sign_of_slide
    (bound : ∀ upper, ∀ x ∈ Icc (0 : ℝ) 1, ∀ z ∈ heightPiece upper,
      0 ≤ slideValue B x z (B_o_z B upper x z))
    (σ : Bool) (γ ψ a b : ℝ) (ha : SignedDomain σ γ ψ a) (hb : SignedDomain σ γ ψ b)
    (hab : a ≤ b) : H B σ γ ψ a ≤ H B σ γ ψ b := by
  have hsub := (ordConnected_signedDomain σ γ ψ).out ha hb
  refine monotoneOn_of_piecewise_nonneg ((continuousOn_H B σ γ ψ).mono hsub)
    (isClosed_slidePiece hsub) (fun _ h => slidePiece_cover (hsub h)) ?_
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  intro i θ hθ
  have h : SignedDomain σ γ ψ θ := hsub hθ.1
  have hd := hasDerivWithinAt_H_piece B (side := i.1) (upper := i.2) h hθ (fun _ hy => hy.2)
  have hval := bound i.2 _ hθ.2.1 _ hθ.2.2
  have hz : |signVal i.1 * crossingHeight σ γ ψ θ| < 1 := by
    rw [abs_mul, abs_signVal, one_mul]
    exact crossingHeight_abs_lt_one h
  exact ⟨_, hd, hval.trans (slideValue_le_slideRate B (side := i.1)
    (signedDomain_angles h).2.2 rfl hz (B_o_z_abs_le B i.2 hθ.2.1 _) (cos_signedAngle_pos h))⟩

end

end DelaunayChains.SignedPotential
