import DelaunayDirect.EndRegions.ReplacementTriangle
import DelaunayDirect.EndRegions.StoppingComparison

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real

variable {M : MatchingRootBounds} {P : ProfileBounds M}

theorem IndexedEdge.price_center (E : IndexedEdge) (P : ProfileBounds M) :
    E.price P = (E.A.f + E.B.f) / 2 - M.C_circ * E.center.re +
      E.radius * (K₀ P E.φ E.z E.t - P_pi2 + E.t) := by
  have hd := (eq_div_iff (mul_pos (by norm_num) E.radius_pos).ne').mp E.d_eq
  rw [price, IndexedPoint.g, E.center_re, E.length_eq, u, K₀, convertReward]
  linarith only [hd]

namespace Replacement
open IndexedEdge

variable {E E' : IndexedEdge} {m : Moving} {l : ℝ} (h : Replacement E E' m l)
include h

lemma label_le_length :
    |(E'.moving m).f - (E.moving m).f| ≤ dist (E.moving m).p (E'.moving m).p := by
  rw [h.third_length]
  refine h.change.trans_eq ?_
  have hs := (sin_pos_on_cap E.ht).ne'
  rw [E.length_eq]
  field_simp

theorem ξ_bounds : |E.ξ E' m| ≤ sin l ∧ sin l < l := by
  have hp := mul_pos (by norm_num : (0 : ℝ) < 2) E.radius_pos
  refine ⟨?_, sin_lt h.step.1⟩
  rw [ξ, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm]
  exact h.label_le_length.trans_eq h.third_length

omit h in
theorem increments_A (ha : Replacement E E' .A l) :
    E'.u - E.u = 0 ∧ E'.v - E.v = -2 * l ∧ E'.α - E.α = -l + E.ξ E' .A := by
  have hp : E'.B = E.B := ha.pivot
  simp only [α, d_eq, ha.radius_eq, hp]
  simp only [u, v, ha.turn, ha.time, ξ, moving]
  exact ⟨by ring, by ring, by ring⟩

omit h in
theorem increments_B (hb : Replacement E E' .B l) :
    E'.u - E.u = 2 * l ∧ E'.v - E.v = 0 ∧ E'.α - E.α = l - E.ξ E' .B := by
  have hp : E'.A = E.A := hb.pivot
  simp only [α, d_eq, hb.radius_eq, hp]
  simp only [u, v, hb.turn, hb.time, ξ, moving]
  exact ⟨by ring, by ring, by ring⟩

theorem face_increments :
    E.u ≤ E'.u ∧ E'.v ≤ E.v ∧ |E'.α - E.α| = l - E.ξ E' m := by
  have hl := h.step.1
  have hx := (le_abs_self _).trans_lt (h.ξ_bounds.1.trans_lt h.ξ_bounds.2)
  cases m with
  | A =>
    obtain ⟨hu, hv, ha⟩ := h.increments_A
    rw [ha, abs_of_neg (by linarith)]
    exact ⟨by linarith, by linarith, by ring⟩
  | B =>
    obtain ⟨hu, hv, ha⟩ := h.increments_B
    rw [ha, abs_of_pos (sub_pos.mpr hx)]
    exact ⟨by linarith, by linarith, rfl⟩

theorem K₀_change (cert : EndRegionBounds M P) :
    K₀ P E'.φ E'.z E'.t - K₀ P E.φ E.z E.t ≤ l - E.ξ E' m := by
  obtain ⟨hu, hv, ha⟩ := h.face_increments
  rw [← ha]
  exact cert.K₀_face E.hφ E.hz E.ht E'.hφ E'.hz E'.ht hu hv

theorem price_change (P : ProfileBounds M) :
    (E'.price P - E.price P) / E.radius =
      E.ξ E' m - l + (K₀ P E'.φ E'.z E'.t - K₀ P E.φ E.z E.t) := by
  have hp := h.pivot
  have hs : E'.A.f + E'.B.f - (E.A.f + E.B.f) = (E'.moving m).f - (E.moving m).f := by
    cases m <;> simp only [fixed, moving] at hp ⊢ <;> rw [hp] <;> ring
  rw [E'.price_center, E.price_center, h.center_eq, h.radius_eq, h.time, ξ, ← hs]
  have hr := E.radius_pos.ne'
  field_simp
  ring

theorem price_le (cert : EndRegionBounds M P) : E'.price P ≤ E.price P := by
  have hd : (E'.price P - E.price P) / E.radius ≤ 0 := by
    rw [h.price_change]
    linarith only [h.K₀_change cert]
  simpa only [zero_mul, sub_nonpos] using (div_le_iff₀ E.radius_pos).mp hd

end Replacement
end DelaunayDirect.EndRegions
