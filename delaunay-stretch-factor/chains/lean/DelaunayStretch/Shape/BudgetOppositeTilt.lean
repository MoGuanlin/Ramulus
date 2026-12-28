module

public import DelaunayStretch.Shape.BudgetOppositeSecondVariation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Real Set

variable {m n : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))} {j : Fin n}

theorem OppositeTies.negative_tilt_cases_of_mem_openSegment (ho : C.OppositeTies j)
    {ρ : ℝ} (hs : ρ • C.normal j.castSucc.succ ∈
      openSegment ℝ (C.oppositePartials j) ((C.symmetry .reverse).oppositePartials j.rev))
    (hφ : C.normalAngle j < 0)
    (hsum : 0 ≤ C.oppositeTau j + (C.symmetry .reverse).oppositeTau j.rev) :
    let φ := C.normalAngle j
    let τ₁ := C.oppositeTau j
    let τ₂ := (C.symmetry .reverse).oppositeTau j.rev
    (τ₁ < φ ∧ -φ < τ₂) ∨ (τ₂ < φ ∧ -φ < τ₁) := by
  let R := C.symmetry .reverse
  rw [C.normal_eq_angle] at hs
  obtain ⟨p, q, hp, hq, _, he⟩ := hs
  have hx := congrArg x he
  have hy := congrArg y he
  change p * x (C.oppositePartials j) + q * x (R.oppositePartials j.rev) =
    ρ * cos (C.normalAngle j) at hx
  change p * y (C.oppositePartials j) + q * y (R.oppositePartials j.rev) =
    ρ * sin (C.normalAngle j) at hy
  have ha : 0 < p * x (C.oppositePartials j) := mul_pos hp ho.left_wedge.E_pos
  have hb : 0 < q * x (R.oppositePartials j.rev) := mul_pos hq ho.reverse.left_wedge.E_pos
  obtain ⟨h₁, h₂⟩ := ho.oppositeTau_bounds
  have hdir := Wedge.directions_of_slope_balance ha hb (abs_lt.mp (C.normalAngle_spec j).1)
    h₁ h₂ (by
      rw [hx, mul_assoc, mul_comm (cos _), tan_mul_cos (C.cos_normalAngle_pos j).ne',
        mul_assoc p, mul_assoc q, ← ho.left_wedge.oppositePartials_y_eq,
        ← ho.reverse.left_wedge.oppositePartials_y_eq, hy])
  rcases hdir with ⟨hl, _⟩ | ⟨hl, _⟩ | ⟨hl, hr⟩
  · exact Or.inl ⟨hl, by linarith only [hl, hsum]⟩
  · exact Or.inr ⟨hl, by linarith only [hl, hsum]⟩
  · linarith only [hl, hr, hsum, hφ]

theorem le_sec_max_oppositeT_of_mem_segment {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : ρ • C.normal j.castSucc.succ ∈
      segment ℝ (C.oppositePartials j) ((C.symmetry .reverse).oppositePartials j.rev))
    (hl : 0 ≤ C.oppositeT j) (hr : 0 ≤ (C.symmetry .reverse).oppositeT j.rev) :
    ρ ≤ (cos (max (C.oppositeT j) ((C.symmetry .reverse).oppositeT j.rev)))⁻¹ := by
  have he := convexOn_univ_norm.le_max_of_mem_segment (mem_univ _) (mem_univ _) hs
  rw [norm_smul_of_nonneg hρ, C.norm_normal j, mul_one, C.norm_oppositePartials,
    (C.symmetry .reverse).norm_oppositePartials] at he
  exact he.trans_eq (Wedge.strictMonoOn_inv_cos.monotoneOn.map_max
    ⟨hl, arctan_lt_pi_div_two _⟩ ⟨hr, arctan_lt_pi_div_two _⟩).symm

theorem IsWedge.tiltBound_of_oppositeTau_le (hw : C.IsWedge j.castSucc)
    (hφ : C.normalAngle j < 0) (hτ : C.oppositeTau j ≤ C.normalAngle j) :
    C.TiltBound j (-C.normalAngle j) := by
  have ht := (hw.negative_direction_bounds (hτ.trans_lt hφ)).2.2
  have hδ : -C.normalAngle j ≤ C.oppositeA j - C.oppositeT j := by
    rw [← neg_sub, neg_le_neg_iff]
    exact hτ
  exact hw.tiltBound_of_le_oppositeA_sub_opening (neg_pos.mpr hφ).le
    (hδ.trans (sub_le_sub_left ht.le _))

theorem IsWedge.tiltBound_of_oppositeVStar_bounds (hw : C.IsWedge j.castSucc)
    (hφ : C.normalAngle j < 0) (hτ : 0 ≤ C.oppositeTau j)
    (ha : C.meanRailAngle j.castSucc < π / 2)
    (hv : C.oppositeVStar j ≤ C.oppositeT j)
    (hb : C.oppositeVStar j ≤ 2 * C.oppositeT j - Wedge.tiltLambda) :
    C.TiltBound j (-C.normalAngle j) := by
  rcases le_or_gt (C.oppositeVStar j) 0 with hs | hs
  · exact hw.tiltBound_of_oppositeVStar_nonpos hφ hs
  · have ht := (hw.nonnegative_direction_bounds hτ).2.2.2
    exact hw.tiltBound_of_shift_pos (neg_pos.mpr hφ) ha ⟨hs, hv.trans ht⟩ hb

namespace UnusedOrdinaryGate

variable (h : C.UnusedOrdinaryGate m marks j) (ho : C.OppositeTies j)
include h ho

theorem direction_bounds :
    let R := C.symmetry .reverse
    C.gateDelta j / 2 ≤ C.oppositeT j ∧ C.gateDelta j / 2 ≤ R.oppositeT j.rev ∧
      0 ≤ C.oppositeTau j + R.oppositeTau j.rev := by
  obtain ⟨hl, hr⟩ := h.slide_bounds ho
  exact C.direction_bounds_of_slide_bounds j hl.le hr.le

theorem negative_tilt_cases :
    let φ := C.normalAngle j
    let τ₁ := C.oppositeTau j
    let τ₂ := (C.symmetry .reverse).oppositeTau j.rev
    (τ₁ < φ ∧ -φ < τ₂) ∨ (τ₂ < φ ∧ -φ < τ₁) :=
  ho.negative_tilt_cases_of_mem_openSegment (h.scaled_normal_mem_openSegment ho)
    (h.normalAngle_neg ho) (h.direction_bounds ho).2.2

variable (hρ : 159 / 100 < B_m m)
include hρ

theorem tiltLambda_lt_max_oppositeT :
    Wedge.tiltLambda < max (C.oppositeT j) ((C.symmetry .reverse).oppositeT j.rev) := by
  obtain ⟨hl, hr, _⟩ := h.direction_bounds ho
  have hd := (C.half_gateDelta_mem j).1.le
  have hs := openSegment_subset_segment ℝ _ _ (h.scaled_normal_mem_openSegment ho)
  have he := le_sec_max_oppositeT_of_mem_segment (B_m_pos h.maximizer.one_le_budget).le
    hs (hd.trans hl) (hd.trans hr)
  exact Wedge.tiltLambda_lt_of_lt_sec
    ⟨(hd.trans hl).trans (le_max_left _ _), max_lt (arctan_lt_pi_div_two _)
      (arctan_lt_pi_div_two _)⟩ (hρ.trans_le he)

theorem oppositeVStar_bounds
    (hother : (C.symmetry .reverse).oppositeTau j.rev ≤ C.normalAngle j) :
    C.oppositeVStar j ≤ C.gateDelta j - (C.symmetry .reverse).oppositeT j.rev ∧
    C.oppositeVStar j ≤ C.oppositeT j ∧
    C.oppositeVStar j ≤ 2 * C.oppositeT j - Wedge.tiltLambda := by
  obtain ⟨hl, hr, _⟩ := h.direction_bounds ho
  obtain ⟨h₁, h₂, h₃⟩ := Wedge.tilt_shift_bounds (δ := -C.normalAngle j)
    (C.gateDelta_eq_add_oppositeA j) (hother.trans_eq (neg_neg _).symm) hl hr
  exact ⟨h₁, h₂, h₃.trans (sub_le_sub_left (h.tiltLambda_lt_max_oppositeT ho hρ).le _)⟩

theorem tiltBound : C.TiltBound j (-C.normalAngle j) := by
  have hφ := h.normalAngle_neg ho
  rcases h.negative_tilt_cases ho with ⟨hτ, _⟩ | ⟨hother, hτ⟩
  · exact ho.left_wedge.tiltBound_of_oppositeTau_le hφ hτ.le
  · obtain ⟨_, hv, hb⟩ := h.oppositeVStar_bounds ho hρ hother.le
    exact ho.left_wedge.tiltBound_of_oppositeVStar_bounds hφ ((neg_pos.mpr hφ).trans hτ).le
      (h.maximizer.wedge_acute ho.left_wedge).2 hv hb

theorem tiltBounds :
    C.TiltBound j (-C.normalAngle j) ∧
      (C.symmetry .reverse).TiltBound j.rev (-C.normalAngle j) := by
  refine ⟨h.tiltBound ho hρ, ?_⟩
  simpa only [Symmetry.reverse_index, C.reverse_normalAngle] using
    (h.symmetry .reverse).tiltBound ho.reverse hρ

theorem oppositeM_pos :
    0 < C.oppositeM j ∧ 0 < (C.symmetry .reverse).oppositeM j.rev := by
  obtain ⟨hl, hr⟩ := h.tiltBounds ho hρ
  exact ho.oppositeM_pos_of_tilt_bounds (neg_neg _).symm hl hr

omit ho in
theorem not_oppositeTies : ¬ C.OppositeTies j := by
  intro ht
  obtain ⟨hl, hr⟩ := h.oppositeM_pos ht hρ
  exact (h.oppositeM_nonpos_or ht).elim hl.not_ge hr.not_ge

end UnusedOrdinaryGate

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks) (hρ : 159 / 100 < B_m m)
include h hρ

theorem critical_rung_of_ordinary (hl : j.castSucc ∉ marks) (hr : j.succ ∉ marks) :
    Critical C.weight (.rung j) := by
  by_contra hn
  have hu : C.UnusedOrdinaryGate m marks j := ⟨h, hl, hr, hn⟩
  exact hu.oppositeTies_or_reflect.elim (hu.not_oppositeTies hρ)
    ((hu.symmetry .reflect).not_oppositeTies hρ)

theorem abs_d_eq_g_of_ordinary (j : Fin n) (hl : j.castSucc ∉ marks) (hr : j.succ ∉ marks) :
    |C.d j.castSucc.succ| = C.g j.castSucc.succ :=
  (h.critical_rung_iff_abs_d_eq j).mp (h.critical_rung_of_ordinary hρ hl hr)

end IsBudgetMaximizer
end DelaunayStretch.DiskChain
