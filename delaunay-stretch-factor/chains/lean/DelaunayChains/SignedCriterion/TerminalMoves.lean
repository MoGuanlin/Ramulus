import DelaunayChains.SignedCriterion.OrderedMoves
import DelaunayChains.SignedCriterion.TerminalRails

noncomputable section

namespace DelaunayChains.SignedCriterion.Gate
open Real Side Interfaces ODEModel

variable (G : Gate) {O : Disk} {σ : Bool} {U : ℝ}

theorem in_difference (hG : G.OnCircle O) :
    G.inRail O upper - G.inRail O lower = 2 * O.radius * (gamma O - G.phi) := by
  rw [(G.inRails hG).1, (G.inRails hG).2]
  ring

theorem out_difference (hG : G.OnCircle O) :
    G.outRail O upper - G.outRail O lower = 2 * O.radius * (gamma O + G.phi) := by
  rw [(G.outRails hG).1, (G.outRails hG).2]
  ring

theorem in_unclipped_iff (hG : G.OnCircle O) :
    G.delta σ = G.inRail O upper - G.inRail O lower ↔ G.psi O σ = gamma O := by
  rw [G.in_difference hG, G.psi_eq hG, ← eq_sub_iff_add_eq',
    div_eq_iff (mul_pos zero_lt_two O.radius_pos).ne', mul_comm (gamma O - G.phi)]

theorem out_raw (hG : G.OnCircle O) (σ : Bool) :
    G.delta σ + (G.outRail O upper - G.outRail O lower) =
      2 * O.radius * (G.psi O σ + gamma O) := by
  rw [G.out_difference hG, G.psi_eq hG, add_right_comm G.phi,
    mul_add (2 * O.radius) (G.phi + gamma O),
    mul_div_cancel₀ _ (mul_pos zero_lt_two O.radius_pos).ne']
  ring

theorem out_unclipped_iff (hG : G.OnCircle O) :
    G.delta σ + (G.outRail O upper - G.outRail O lower) = 0 ↔ G.psi O σ = -gamma O := by
  rw [G.out_raw hG, mul_eq_zero, or_iff_right (mul_pos zero_lt_two O.radius_pos).ne',
    add_eq_zero_iff_eq_neg]

theorem in_mean (hG : G.OnCircle O) :
    (G.inRail O upper + G.inRail O lower) / 2 = O.radius * G.theta O := by
  rw [(G.inRails hG).1, (G.inRails hG).2]
  ring

theorem out_mean (hG : G.OnCircle O) :
    (G.outRail O upper + G.outRail O lower) / 2 = O.radius * (π - G.theta O) := by
  rw [(G.outRails hG).1, (G.outRails hG).2]
  ring

section Identities
variable (U : ℝ) (H : Bool → ℝ → ℝ → ℝ → ℝ)

theorem in_identity (hG : G.OnCircle O) (hδ : G.delta σ = G.inRail O upper - G.inRail O lower) :
    (G.inRail O upper + G.inRail O lower) / 2 - U * (G.crossingX - x (wMinus O)) +
        G.W U H O σ =
      O.radius * (L_pi2 - U * cos (gamma O) - H σ (gamma O) (gamma O) (G.theta O)) := by
  rw [G.in_mean hG, x_wMinus, W, (G.in_unclipped_iff hG).mp hδ]
  ring

theorem out_identity (hG : G.OnCircle O)
    (hδ : G.delta σ + (G.outRail O upper - G.outRail O lower) = 0) :
    (G.outRail O upper + G.outRail O lower) / 2 - U * (x (wPlus O) - G.crossingX) -
        G.W U H O σ =
      O.radius * (L_pi2 - U * cos (gamma O) + H σ (gamma O) (-gamma O) (G.theta O)) := by
  rw [G.out_mean hG, x_wPlus, W, (G.out_unclipped_iff hG).mp hδ, L_pi2]
  ring

theorem in_move_le_iff (hG : G.OnCircle O)
    (hδ : G.delta σ = G.inRail O upper - G.inRail O lower) :
    (G.inRail O upper + G.inRail O lower) / 2 - U * (G.crossingX - x (wMinus O)) +
        G.W U H O σ ≤ 0 ↔
      L_pi2 - U * cos (gamma O) ≤ H σ (gamma O) (gamma O) (G.theta O) := by
  rw [G.in_identity U H hG hδ, ← mul_zero O.radius, mul_le_mul_iff_right₀ O.radius_pos,
    sub_nonpos]

theorem out_move_le_iff (hG : G.OnCircle O)
    (hδ : G.delta σ + (G.outRail O upper - G.outRail O lower) = 0) :
    (G.outRail O upper + G.outRail O lower) / 2 - U * (x (wPlus O) - G.crossingX) -
        G.W U H O σ ≤ 0 ↔
      H σ (gamma O) (-gamma O) (G.theta O) ≤ U * cos (gamma O) - L_pi2 := by
  rw [G.out_identity U H hG hδ, ← mul_zero O.radius, mul_le_mul_iff_right₀ O.radius_pos,
    ← le_neg_iff_add_nonpos_left, neg_sub]

end Identities

theorem in_move_le (crit : SignedPotentialCriterion U) (hG : G.OnCircle O)
    (hδ : G.delta σ = G.inRail O upper - G.inRail O lower) :
    (G.inRail O upper + G.inRail O lower) / 2 - U * (G.crossingX - x (wMinus O)) +
      G.W U crit.H O σ ≤ 0 := by
  have hs := G.signedDomain hG σ
  rw [(G.in_unclipped_iff hG).mp hδ] at hs
  exact (G.in_move_le_iff U crit.H hG hδ).mpr (crit.ends_in _ _ _ hs)

theorem out_move_le (crit : SignedPotentialCriterion U) (hG : G.OnCircle O)
    (hδ : G.delta σ + (G.outRail O upper - G.outRail O lower) = 0) :
    (G.outRail O upper + G.outRail O lower) / 2 - U * (x (wPlus O) - G.crossingX) -
      G.W U crit.H O σ ≤ 0 := by
  have hs := G.signedDomain hG σ
  rw [(G.out_unclipped_iff hG).mp hδ] at hs
  exact (G.out_move_le_iff U crit.H hG hδ).mpr (crit.ends_out _ _ _ hs)

variable (crit : SignedPotentialCriterion U) {n : ℕ} (C : DiskChain (n + 1)) (hs : C.IsSigned)
include hs

theorem chain_in_move_le :
    (C.rail 0 upper + C.rail 0 lower) / 2 -
        U * (x (C.contact (0 : Fin (n + 2)).succ) - x (C.contact 0)) +
        (ofChain C 0).W U crit.H (C.disk 0) (prefixSign C 0) ≤ 0 := by
  have h := (ofChain C 0).in_move_le (O := C.disk 0) (σ := prefixSign C 0)
    crit (ofChain_left C 0) (by
      rw [inRail_ofChain, inRail_ofChain, delta_prefixSign C 0 hs, Fin.castSucc_zero,
        C.d_succ, Fin.castSucc_zero, C.d_zero, zero_add])
  rwa [inRail_ofChain, inRail_ofChain, ofChain_crossingX, Fin.castSucc_zero,
    wMinus_eq_source, ← C.start] at h

theorem chain_out_move_le :
    (C.rail (Fin.last (n + 1)) upper + C.rail (Fin.last (n + 1)) lower) / 2 -
        U * (x (C.contact (Fin.last (n + 1)).succ) - x (C.contact (Fin.last (n + 1)).castSucc)) ≤
      (ofChain C (Fin.last n)).W U crit.H (C.disk (Fin.last (n + 1)))
        (prefixSign C (Fin.last n)) := by
  have h := (ofChain C (Fin.last n)).out_move_le (O := C.disk (Fin.last (n + 1)))
    (σ := prefixSign C (Fin.last n)) crit (ofChain_right C (Fin.last n)) (by
      rw [outRail_ofChain, outRail_ofChain, delta_prefixSign C _ hs, ← Fin.castSucc_succ,
        Fin.succ_last, ← C.d_succ, Fin.succ_last, hs.1])
  rw [outRail_ofChain, outRail_ofChain, ofChain_crossingX, ← Fin.castSucc_succ,
    Fin.succ_last, wPlus_eq_sink, ← C.finish, sub_nonpos] at h
  rwa [Fin.succ_last]

end DelaunayChains.SignedCriterion.Gate
