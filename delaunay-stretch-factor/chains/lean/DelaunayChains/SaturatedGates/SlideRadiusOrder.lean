import DelaunayChains.SaturatedGates.SlideCurvature
import DelaunayChains.SaturatedGates.SlideMaximum

noncomputable section
namespace DelaunayChains.SaturatedGates.MaximalSlackWedge
open Interfaces

variable {n N : ℕ} {C : DiskChain n} {l j : Fin n} {B : MaximalChainContract}
  (h : MaximalSlackWedge B N C j)
include h

theorem slide_stationary (hr : PositivePair C j.succ) (hl : l.succ = j.castSucc) :
    deriv (slideF C l j) 0 = 0 ∧ deriv (deriv (slideF C l j)) 0 ≤ 0 := by
  obtain ⟨hv, ha⟩ := h.left.slideF_derivatives hl
  rw [hv.deriv, ha.deriv]
  exact h.slide_derivative_test hr hl hv ha

theorem slideRatio_neg (hr : PositivePair C j.succ) : slideRatio C j < 0 := by
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr h.left.internal.1
  obtain ⟨hs, ha⟩ := h.slide_stationary hr hl
  exact lt_of_not_ge fun hR => (h.left.slideF_second_pos_of_nonneg hl hs hR).not_ge ha

theorem right_radius_lt (hr : PositivePair C j.succ) :
    (C.disk j.succ).radius < (C.disk j.castSucc).radius := by
  have hR := h.slideRatio_neg hr
  rwa [slideRatio, div_lt_iff₀ (gateCenterDist_pos C j), zero_mul, sub_neg] at hR

end DelaunayChains.SaturatedGates.MaximalSlackWedge
