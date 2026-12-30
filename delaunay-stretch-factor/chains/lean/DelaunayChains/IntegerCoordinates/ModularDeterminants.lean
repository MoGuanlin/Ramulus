import DelaunayChains.IntegerCoordinates.ResidueMatrices
import DelaunayChains.IntegerCoordinates.RoundedCopies

namespace DelaunayChains.IntegerCoordinates
open Finset

variable {S : Finset Pt} (D : DelaunayTriangulation S)

theorem sum_copyIndex_bounds (l : Fin 4 → copyLabels D) :
    0 < ∑ i, copyIndex D (l i) ∧ ∑ i, copyIndex D (l i) ≤ 4 * (copyLabels D).card := by
  refine ⟨sum_pos (fun i _ => copyIndex_pos D (l i)) univ_nonempty, ?_⟩
  simpa using sum_le_card_nsmul univ (fun i => copyIndex D (l i)) (copyLabels D).card
    (fun i _ => copyIndex_le D (l i))

theorem sum_copyIndex_mod_ne_zero (l : Fin 4 → copyLabels D) :
    ∑ i, (copyIndex D (l i) : ZMod (copyPrime D)) ≠ 0 := by
  obtain ⟨hpos, hle⟩ := sum_copyIndex_bounds D l
  rw [← Nat.cast_sum, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hpos (hle.trans_lt (lt_copyPrime D))

variable (α : ℝ) (k : ℕ)

theorem det_copy_affineRows_mod {l : Fin 3 → copyLabels D} (hl : Function.Injective l) :
    ((affineRows (copyU D α k ∘ l) (copyV D α k ∘ l)).det : ZMod (copyPrime D)) ≠ 0 := by
  let : Fact (copyPrime D).Prime := ⟨copyPrime_prime D⟩
  rw [cast_det_affineRows]
  simp only [Function.comp_apply, copyU_mod, copyV_mod]
  exact det_affineRows_parabola ((copyIndex_mod_injective D).comp hl)

theorem det_copy_circleRows_mod {l : Fin 4 → copyLabels D} (hl : Function.Injective l) :
    ((circleRows (copyU D α k ∘ l) (copyV D α k ∘ l)).det : ZMod (copyPrime D)) ≠ 0 := by
  let : Fact (copyPrime D).Prime := ⟨copyPrime_prime D⟩
  rw [cast_det_circleRows]
  simp only [Function.comp_apply, copyU_mod, copyV_mod]
  exact det_circleRows_parabola ((copyIndex_mod_injective D).comp hl)
    (sum_copyIndex_mod_ne_zero D l)

theorem det_copy_affineRows_ne_zero {l : Fin 3 → copyLabels D} (hl : Function.Injective l) :
    (affineRows (copyU D α k ∘ l) (copyV D α k ∘ l)).det ≠ 0 := by
  intro h
  exact det_copy_affineRows_mod D α k hl (by rw [h, Int.cast_zero])

theorem det_copy_circleRows_ne_zero {l : Fin 4 → copyLabels D} (hl : Function.Injective l) :
    (circleRows (copyU D α k ∘ l) (copyV D α k ∘ l)).det ≠ 0 := by
  intro h
  exact det_copy_circleRows_mod D α k hl (by rw [h, Int.cast_zero])

end DelaunayChains.IntegerCoordinates
