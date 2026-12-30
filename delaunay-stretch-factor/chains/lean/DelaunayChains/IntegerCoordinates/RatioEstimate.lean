import DelaunayChains.IntegerCoordinates.RationalApproximation

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter Topology

variable {S X : Finset Pt} {D : DelaunayTriangulation S} {p q : S}

def ratioFactor (D : DelaunayTriangulation S) (p q : S) : ℝ :=
  ((6 * S.card - 6 - (hullSites S).card : ℕ) : ℝ) - 1 + d_D D p q / dist p q

theorem ratioFactor_pos (D : DelaunayTriangulation S) (p q : S) :
    0 < ratioFactor D p q := by
  obtain ⟨hl, hu⟩ := card_copyLabels_bounds D
  have hb : 1 < (6 * S.card - 6 - (hullSites S).card : ℕ) :=
    (lt_of_lt_of_le (by decide : 1 < 3) (three_le_card_sites D)).trans_le (hl.trans hu)
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr (by exact_mod_cast hb))
    (div_nonneg (d_D_nonneg D p q) dist_nonneg)

def ratioTolerance (D : DelaunayTriangulation S) (p q : S) (ε : ℝ) : ℝ :=
  ε * dist p q / (8 * ratioFactor D p q)

theorem ratioTolerance_pos (D : DelaunayTriangulation S) (hne : p ≠ q) {ε : ℝ} (hε : 0 < ε) :
    0 < ratioTolerance D p q ε :=
  div_pos (mul_pos hε (dist_pos.mpr hne)) (mul_pos (by norm_num) (ratioFactor_pos D p q))

namespace RationalApproximation

variable {DX : DelaunayTriangulation X} {ρ : ℝ} {π : X → S} {x y : X}
  (h : RationalApproximation D ρ DX π)
include h

theorem half_dist_lt (hne : p ≠ q) :
    dist p q / 2 < dist p q - 2 * maxDisplacement π := by
  linarith only [(lt_min_iff.mp h.displacement).2, siteSeparation_le_dist hne]

theorem ratio_numerator_le (hne : p ≠ q) (hx : π x = p) (hy : π y = q) :
    |d_D DX x y - dist x y * (d_D D p q / dist p q)| ≤
      2 * maxDisplacement π * ratioFactor D p q := by
  subst p q
  let R := d_D D (π x) (π y) / dist (π x) (π y)
  have hR : 0 ≤ R := div_nonneg (d_D_nonneg ..) dist_nonneg
  have he : dist (π x) (π y) * R = d_D D (π x) (π y) :=
    mul_div_cancel₀ _ (dist_pos.mpr hne).ne'
  have hb := (Nat.cast_le (α := ℝ)).mpr h.card_bounds.2
  have hd : |d_D D (π x) (π y) - dist x y * R| ≤ 2 * maxDisplacement π * R := by
    rw [← he, ← sub_mul, abs_mul, abs_of_nonneg hR, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (abs_dist_sub_projected_dist_le π x y) hR
  refine (abs_sub_le _ (d_D D (π x) (π y)) _).trans
    ((add_le_add (h.distance_bound x y) hd).trans ?_)
  rw [ratioFactor, mul_add, mul_right_comm 2 ((X.card : ℝ) - 1)]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hb le_rfl)
    (mul_nonneg two_pos.le (maxDisplacement_nonneg DX π))) le_rfl

theorem ratio_estimate (hne : p ≠ q) (hx : π x = p) (hy : π y = q) :
    |d_D DX x y / dist x y - d_D D p q / dist p q| ≤
      2 * maxDisplacement π * ratioFactor D p q / (dist p q - 2 * maxDisplacement π) := by
  have hpos := (half_pos (dist_pos.mpr hne)).trans (h.half_dist_lt hne)
  have hsep : dist p q - 2 * maxDisplacement π ≤ dist x y := by
    rw [← hx, ← hy]
    exact sub_le_comm.mp (abs_sub_le_iff.mp (abs_dist_sub_projected_dist_le π x y)).2
  rw [div_sub' (hpos.trans_le hsep).ne', abs_div, abs_dist]
  have hn := h.ratio_numerator_le hne hx hy
  exact div_le_div₀ ((abs_nonneg _).trans hn) hn hpos hsep

theorem ratio_error_lt_half (hne : p ≠ q) (hx : π x = p) (hy : π y = q)
    {ε : ℝ} (hε : 0 < ε) (hρ : ρ ≤ ratioTolerance D p q ε) :
    |d_D DX x y / dist x y - d_D D p q / dist p q| < ε / 2 := by
  have hhalf := h.half_dist_lt hne
  have hsmall := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) (ratioFactor_pos D p q))).mp
    ((lt_min_iff.mp h.displacement).1.trans_le hρ)
  refine (h.ratio_estimate hne hx hy).trans_lt
    ((div_lt_iff₀ ((half_pos (dist_pos.mpr hne)).trans hhalf)).mpr ?_)
  linarith only [hsmall, mul_lt_mul_of_pos_left hhalf hε]

end RationalApproximation

section Limit

variable {ι : Type*} {l : Filter ι} {ρ : ι → ℝ} {X : ι → Finset Pt}
  {DX : ∀ i, DelaunayTriangulation (X i)} {π : ∀ i, X i → S}

theorem tendsto_ratio_bound (hne : p ≠ q) (hρ : Tendsto ρ l (𝓝 0))
    (h : ∀ᶠ i in l, RationalApproximation D (ρ i) (DX i) (π i)) :
    Tendsto (fun i => 2 * maxDisplacement (π i) * ratioFactor D p q /
      (dist p q - 2 * maxDisplacement (π i))) l (𝓝 0) := by
  have hh : Tendsto (fun i => maxDisplacement (π i)) l (𝓝 0) :=
    squeeze_zero' (.of_forall fun i => maxDisplacement_nonneg (DX i) _)
      (h.mono fun _ hi => (lt_min_iff.mp hi.displacement).1.le) hρ
  have ht := hh.const_mul 2
  simpa only [mul_zero, zero_mul, sub_zero, zero_div, Pi.div_def] using
    (ht.mul_const (ratioFactor D p q)).div (ht.const_sub (dist p q))
      (by simpa using (dist_pos.mpr hne).ne')

theorem tendsto_ratio (hne : p ≠ q) (hρ : Tendsto ρ l (𝓝 0))
    (h : ∀ᶠ i in l, RationalApproximation D (ρ i) (DX i) (π i))
    {x y : ∀ i, X i} (hx : ∀ᶠ i in l, π i (x i) = p) (hy : ∀ᶠ i in l, π i (y i) = q) :
    Tendsto (fun i => d_D (DX i) (x i) (y i) / dist (x i) (y i)) l
      (𝓝 (d_D D p q / dist p q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (tendsto_ratio_bound hne hρ h)
  filter_upwards [h, hx, hy] with i hi hxi hyi
  rw [Real.norm_eq_abs]
  exact hi.ratio_estimate hne hxi hyi

end Limit
end DelaunayChains.IntegerCoordinates
