import DelaunayChains.SignedPotential.Dual

namespace DelaunayChains.SignedPotential

open ODEModel Set

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S) {u v g : ℝ}

def dualSlope (u : ℝ) : ℝ := -1 - B_coef S.C (minAngle B u)

theorem dualSlope_zero : dualSlope B 0 = -1 - B_coef S.C B.b_zero := by
  rw [dualSlope, minAngle_zero B]

theorem D_dual_knot (hg : g ∈ Icc B.b_zero (31 / 100))
    (hu : u ∈ Icc (leftSlope S g) (correctedSlope S g)) :
    u ∈ heightRange S ∧ dualSlope B u = -1 - B_coef S.C g ∧
      S.D_dual B.b_zero u = V_of S.C S.T k_corr g + u * (-1 - B_coef S.C g) := by
  obtain ⟨hm, he⟩ := minAngle_eq_of_slope B hg hu
  refine ⟨hm, by rw [dualSlope, he], ?_⟩
  rw [ShootingBounds.D_dual, R_dual_eq B hm, he]
  ring

private theorem D_dual_mean_value (hu : u ∈ heightRange S) (hv : v ∈ heightRange S)
    (huv : u ≤ v) :
    ∃ t ∈ Icc u v, S.D_dual B.b_zero v - S.D_dual B.b_zero u = (v - u) * dualSlope B t := by
  rcases huv.eq_or_lt with rfl | h
  · exact ⟨u, left_mem_Icc.mpr le_rfl, by simp⟩
  have hs : Icc u v ⊆ heightRange S := Icc_subset_Icc hu.1 hv.2
  have hd (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt (S.D_dual B.b_zero) (dualSlope B t) t :=
    ((hasDerivWithinAt_D_dual B (hs (Ioo_subset_Icc_self ht))).mono hs).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ h ((continuousOn_D_dual B).mono hs) hd
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  exact ⟨t, Ioo_subset_Icc_self ht, he.symm.trans (mul_comm _ _)⟩

theorem D_dual_enclosure {u₀ u₁ : ℝ} {U : Set ℝ} (h₀ : u₀ ∈ heightRange S)
    (h₁ : u₁ ∈ heightRange S) (hU : U ⊆ Icc u₀ u₁) :
    let P := Icc (dualSlope B u₁) (dualSlope B u₀)
    let E := fun a => image2 (fun u p => S.D_dual B.b_zero a + (u - a) * p) U P
    MapsTo (dualSlope B) (Icc u₀ u₁) P ∧ S.D_dual B.b_zero '' U ⊆ E u₀ ∩ E u₁ := by
  have hs : Icc u₀ u₁ ⊆ heightRange S := Icc_subset_Icc h₀.1 h₁.2
  have hp : MapsTo (dualSlope B) (Icc u₀ u₁) (Icc (dualSlope B u₁) (dualSlope B u₀)) :=
    fun _ hu => ⟨antitoneOn_D_slope B (hs hu) h₁ hu.2, antitoneOn_D_slope B h₀ (hs hu) hu.1⟩
  refine ⟨hp, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hm := hU hu
  obtain ⟨t, ht, et⟩ := D_dual_mean_value B h₀ (hs hm) hm.1
  obtain ⟨s, hs', es⟩ := D_dual_mean_value B (hs hm) h₁ hm.2
  exact ⟨⟨u, hu, _, hp ⟨ht.1, ht.2.trans hm.2⟩, by linarith only [et]⟩,
    ⟨u, hu, _, hp ⟨hm.1.trans hs'.1, hs'.2⟩, by linarith only [es]⟩⟩

end

end DelaunayChains.SignedPotential
