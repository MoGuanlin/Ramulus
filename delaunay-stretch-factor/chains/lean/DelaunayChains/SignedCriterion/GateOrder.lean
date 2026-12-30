import DelaunayChains.SignedCriterion.GateStates

noncomputable section

namespace DelaunayChains.SignedCriterion.Gate
open Real Set Side

variable (G G' : Gate) {O : Disk}

def Ordered (O : Disk) : Prop :=
  O.arcPos upper G.a ≤ O.arcPos upper G'.a ∧ O.arcPos lower G.b ≤ O.arcPos lower G'.b

theorem ordered_iff (hG : G.OnCircle O) (hG' : G'.OnCircle O) :
    G.Ordered G' O ↔ |G'.phi - G.phi| ≤ G'.theta O - G.theta O := by
  rw [Ordered, G.arcPos_upper hG, G'.arcPos_upper hG', G.arcPos_lower hG,
    G'.arcPos_lower hG', abs_le]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

def crossingX : ℝ := (y G.a * x G.b - y G.b * x G.a) / (y G.a - y G.b)

theorem crossingX_eq {c : Pt} (hc : c ∈ openSegment ℝ G.a G.b) (hy : y c = 0) :
    G.crossingX = x c := by
  obtain ⟨s, t, _, _, hst, rfl⟩ := hc
  change s * y G.a + t * y G.b = 0 at hy
  change G.crossingX = s * x G.a + t * x G.b
  rw [crossingX, div_eq_iff (sub_pos.mpr (G.below.trans G.above)).ne']
  linear_combination -(y G.a * x G.b - y G.b * x G.a) * hst + (x G.b - x G.a) * hy

theorem ofChain_crossingX {n : ℕ} (C : DiskChain n) (j : Fin n) :
    (ofChain C j).crossingX = x (C.contact j.castSucc.succ) :=
  (ofChain C j).crossingX_eq (C.contact_mem j) (C.axis _)

theorem crossingX_mul_cos :
    G.crossingX * cos G.phi = G.midX * cos G.phi + G.midY * sin G.phi := by
  rw [crossingX, div_mul_eq_mul_div, div_eq_iff (sub_pos.mpr (G.below.trans G.above)).ne',
    G.x_a, G.x_b, G.y_a, G.y_b]
  ring

private def advance (p : Pt) : ℝ := (x p - G.crossingX) * cos G.phi + y p * sin G.phi

private theorem advance_eq (hG : G.OnCircle O) (p : Pt) :
    G.advance p = (x p - x O.center) * cos G.phi + (y p - y O.center) * sin G.phi +
      O.radius * cos (G.theta O) := by
  rw [advance, sub_mul, G.crossingX_mul_cos, G.center_x O, G.center_y hG,
    G.radius_mul_cos_theta hG]
  linear_combination G.offset O * sin_sq_add_cos_sq G.phi

private theorem advance_upper (hG : G.OnCircle O) (hG' : G'.OnCircle O) :
    G.advance G'.a = O.radius * (cos (G.theta O) - cos (G'.theta O - G'.phi + G.phi)) := by
  rw [G.advance_eq hG, ← G'.upper_endpoint hG']
  change (x O.center + O.radius * sin (G'.theta O - G'.phi - π / 2) - x O.center) * _ +
    (y O.center + O.radius * cos (G'.theta O - G'.phi - π / 2) - y O.center) * _ + _ = _
  rw [sin_sub_pi_div_two, cos_sub_pi_div_two, cos_add]
  ring

private theorem advance_lower (hG : G.OnCircle O) (hG' : G'.OnCircle O) :
    G.advance G'.b = O.radius * (cos (G.theta O) - cos (G'.theta O + G'.phi - G.phi)) := by
  rw [G.advance_eq hG, ← G'.lower_endpoint hG']
  change (x O.center + O.radius * sin (G'.theta O + G'.phi - π / 2) - x O.center) * _ +
    (y O.center - O.radius * cos (G'.theta O + G'.phi - π / 2) - y O.center) * _ + _ = _
  rw [sin_sub_pi_div_two, cos_sub_pi_div_two, cos_sub]
  ring

private theorem angle_bounds (hG : G.OnCircle O) :
    G.theta O - G.phi < π + gamma O ∧ G.theta O + G.phi < π - gamma O := by
  have hs := (signedDomain_iff_positions true _ _ _).mp (G.signedDomain hG true)
  simp only [psi, add_sub_cancel_right, mem_Ioo] at hs
  constructor <;> linarith only [hs.1.2, hs.2.2]

private theorem advance_sign {θ t : ℝ} (O : Disk) (hθ : 0 < θ) (hl : θ ≤ t)
    (hr : t < 2 * π - θ) :
    0 ≤ O.radius * (cos θ - cos t) ∧ (O.radius * (cos θ - cos t) = 0 → θ = t) := by
  rcases hl.eq_or_lt with rfl | hlt
  · simp
  have hcos : cos t < cos θ := by
    rcases le_total t π with ht | ht
    · exact cos_lt_cos_of_nonneg_of_le_pi hθ.le ht hlt
    · rw [← cos_two_pi_sub t]
      exact cos_lt_cos_of_nonneg_of_le_pi hθ.le (by linarith) (by linarith)
  have hp := mul_pos O.radius_pos (sub_pos.mpr hcos)
  exact ⟨hp.le, fun he => (hp.ne' he).elim⟩

theorem crossingX_lt (hG : G.OnCircle O) (hG' : G'.OnCircle O) (ho : G.Ordered G' O)
    (hne : G ≠ G') : G.crossingX < G'.crossingX := by
  obtain ⟨hl, hu⟩ := abs_le.mp ((G.ordered_iff G' hG hG').mp ho)
  obtain ⟨ha, hb⟩ := G.angle_bounds hG
  obtain ⟨ha', hb'⟩ := G'.angle_bounds hG'
  have hθ := (G.theta_mem hG).1
  have h₁ := advance_sign (t := G'.theta O - G'.phi + G.phi) O hθ
    (by linarith only [hu]) (by linarith only [ha', hb])
  have h₂ := advance_sign (t := G'.theta O + G'.phi - G.phi) O hθ
    (by linarith only [hl]) (by linarith only [hb', ha])
  rw [← G.advance_upper G' hG hG'] at h₁
  rw [← G.advance_lower G' hG hG'] at h₂
  have hp : 0 < -y G'.b * G.advance G'.a + y G'.a * G.advance G'.b := by
    rcases h₁.1.eq_or_lt with he | ht
    · have ht : 0 < G.advance G'.b := by
        refine h₂.1.lt_of_ne fun he' => hne (Gate.ext ?_ ?_)
        · apply (O.arcPos_injOn upper).eq_iff hG.1 hG'.1 |>.mp
          rw [G.arcPos_upper hG, G'.arcPos_upper hG']
          linarith only [h₁.2 he.symm]
        · apply (O.arcPos_injOn lower).eq_iff hG.2 hG'.2 |>.mp
          rw [G.arcPos_lower hG, G'.arcPos_lower hG']
          linarith only [h₂.2 he'.symm]
      rw [← he, mul_zero, zero_add]
      exact mul_pos G'.above ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr G'.below) ht)
        (mul_nonneg G'.above.le h₂.1)
  have hd := sub_pos.mpr (G'.below.trans G'.above)
  conv_rhs => unfold crossingX
  rw [lt_div_iff₀ hd]
  apply lt_of_mul_lt_mul_right _ G.cos_phi_pos.le
  unfold advance at hp
  linarith only [hp]

end DelaunayChains.SignedCriterion.Gate
