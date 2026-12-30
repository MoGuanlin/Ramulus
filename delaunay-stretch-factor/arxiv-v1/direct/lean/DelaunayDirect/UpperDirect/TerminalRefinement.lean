module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

def chord (ρ g : ℝ) : ℝ := 2 * ρ * sin (g / 2)

variable {ρ g : ℝ}

theorem chord_pos (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) : 0 < chord ρ g :=
  mul_pos (mul_pos two_pos hρ)
    (sin_pos_of_pos_of_lt_pi (half_pos hg.1) (by linarith only [hg.2]))

theorem dist_circleMap_eq_chord (c : ℂ) (hρ : 0 < ρ) {a b : ℝ}
    (hab : b - a ∈ Ioo 0 (2 * π)) :
    dist (circleMap c ρ a) (circleMap c ρ b) = chord ρ (b - a) := by
  apply (sq_eq_sq₀ dist_nonneg (chord_pos hρ hab).le).mp
  rw [dist_comm, dist_eq_norm, norm_circleMap_sub_circleMap_sq, chord, mul_pow,
    sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  ring

private theorem chord_law_cos (ρ a b : ℝ) :
    chord ρ (b - a) * chord ρ (b - a) =
      chord ρ a * chord ρ a + chord ρ b * chord ρ b -
        2 * chord ρ a * chord ρ b * cos ((b - a) / 2) := by
  unfold chord
  rw [sub_div, sin_sub, cos_sub]
  linear_combination
    (2 * ρ * sin (b / 2)) ^ 2 * sin_sq_add_cos_sq (a / 2) +
    (2 * ρ * sin (a / 2)) ^ 2 * sin_sq_add_cos_sq (b / 2)

theorem angle_circleMap (c : ℂ) (hρ : 0 < ρ) {x a b : ℝ}
    (hxa : x < a) (hab : a < b) (hbx : b < x + 2 * π) :
    ∠ (circleMap c ρ a) (circleMap c ρ x) (circleMap c ρ b) = (b - a) / 2 := by
  have ha : a - x ∈ Ioo 0 (2 * π) := ⟨sub_pos.mpr hxa, by linarith only [hab, hbx]⟩
  have hb : b - x ∈ Ioo 0 (2 * π) := ⟨sub_pos.mpr (hxa.trans hab), by linarith only [hbx]⟩
  have hg : b - a ∈ Ioo 0 (2 * π) := ⟨sub_pos.mpr hab, by linarith only [hxa, hbx]⟩
  apply injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨(half_pos hg.1).le, by linarith only [hg.2]⟩
  have h := law_cos (circleMap c ρ a) (circleMap c ρ x) (circleMap c ρ b)
  rw [dist_circleMap_eq_chord c hρ hg, dist_comm _ (circleMap c ρ x),
    dist_circleMap_eq_chord c hρ ha, dist_comm _ (circleMap c ρ x),
    dist_circleMap_eq_chord c hρ hb] at h
  have he := chord_law_cos ρ (a - x) (b - x)
  rw [sub_sub_sub_cancel_right] at he
  have hp := mul_pos (mul_pos two_pos (chord_pos hρ ha)) (chord_pos hρ hb)
  exact mul_left_cancel₀ hp.ne' (sub_right_inj.mp (h.symm.trans he))

theorem chord_lt_two_mul_half (hρ : 0 < ρ) (hg : g ∈ Ioo 0 (2 * π)) :
    chord ρ g < 2 * chord ρ (g / 2) := by
  have hh : g / 2 ∈ Ioo 0 (2 * π) := ⟨half_pos hg.1, (half_lt_self hg.1).trans hg.2⟩
  have hc : cos (g / 2 / 2) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith only [hh.2]) (half_pos hh.1)
  calc
    chord ρ g = 2 * chord ρ (g / 2) * cos (g / 2 / 2) := by
      have hs := sin_two_mul (g / 2 / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at hs
      rw [chord, hs, chord]
      ring
    _ < _ := mul_lt_of_lt_one_right (mul_pos two_pos (chord_pos hρ hh)) hc

variable {n : ℕ}

def Ordered (θ : Fin (n + 1) → ℝ) : Prop :=
  StrictMono θ ∧ θ (Fin.last n) < θ 0 + 2 * π

def gap (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  (if i = Fin.last n then θ 0 + 2 * π else θ (i + 1)) - θ i

def oppositeAngle (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ := gap θ i / 2

def SideBounds (ρ : ℝ) (θ h : Fin (n + 1) → ℝ) : Prop :=
  ∀ i, |h (i + 1) - h i| ≤ chord ρ (gap θ i)

namespace Ordered

variable {θ : Fin (n + 1) → ℝ} (hθ : Ordered θ)
include hθ

theorem angle_mem (i : Fin (n + 1)) : θ i ∈ Ico (θ 0) (θ 0 + 2 * π) :=
  ⟨hθ.1.monotone (Fin.zero_le i), (hθ.1.monotone (Fin.le_last i)).trans_lt hθ.2⟩

theorem vertices_injective (c : ℂ) (hρ : 0 < ρ) :
    Function.Injective (fun i => circleMap c ρ (θ i)) := by
  have hinj := injOn_circleMap_of_abs_sub_le' (c := c) hρ.ne'
    (show θ 0 + 2 * π - θ 0 ≤ 2 * π by linarith)
  exact fun i j h => hθ.1.injective (hinj (hθ.angle_mem i) (hθ.angle_mem j) h)

theorem angle_eq_oppositeAngle (c : ℂ) (hρ : 0 < ρ) {i j : Fin (n + 1)}
    (hj : j ≠ i) (hj' : j ≠ i + 1) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ j)) (circleMap c ρ (θ (i + 1))) =
      oppositeAngle θ i := by
  unfold oppositeAngle gap
  by_cases hi : i = Fin.last n
  · subst i
    rw [Fin.last_add_one] at hj' ⊢
    rw [ite_eq_left rfl]
    have h₀ := hθ.1 ((Fin.zero_le j).lt_of_ne hj'.symm)
    have h₁ := hθ.1 (Fin.lt_last_iff_ne_last.mpr hj)
    simpa only [periodic_circleMap c ρ (θ 0)] using
      angle_circleMap c hρ h₁ hθ.2 (add_lt_add_left h₀ (2 * π))
  rw [ite_eq_right hi]
  have hil := Fin.lt_last_iff_ne_last.mpr hi
  have hab := hθ.1 (Fin.lt_add_one_iff.mpr hil)
  rcases lt_or_gt_of_ne hj with hji | hij
  · exact angle_circleMap c hρ (hθ.1 hji) hab
      (by linarith only [(hθ.angle_mem (i + 1)).2, (hθ.angle_mem j).1])
  · have hnext : i + 1 < j := by
      apply lt_of_le_of_ne _ hj'.symm
      rw [Fin.le_def, Fin.val_add_one_of_lt hil]
      exact hij
    have h₀ : θ j - 2 * π < θ i := by
      linarith only [(hθ.angle_mem j).2, (hθ.angle_mem i).1]
    have h₁ : θ (i + 1) < θ j - 2 * π + 2 * π := by
      rw [sub_add_cancel]
      exact hθ.1 hnext
    simpa only [(periodic_circleMap c ρ).sub_eq (θ j)] using angle_circleMap c hρ h₀ hab h₁

variable [NeZero n]

theorem gap_mem (i : Fin (n + 1)) : gap θ i ∈ Ioo 0 (2 * π) := by
  unfold gap
  split
  next hi =>
    subst i
    exact ⟨sub_pos.mpr hθ.2, by linarith only [hθ.1 (Fin.last_pos' (n := n))]⟩
  next hi =>
    exact ⟨sub_pos.mpr (hθ.1 (Fin.lt_add_one_iff.mpr (Fin.lt_last_iff_ne_last.mpr hi))),
      by linarith only [(hθ.angle_mem i).1, (hθ.angle_mem (i + 1)).2]⟩

theorem oppositeAngle_mem (i : Fin (n + 1)) : oppositeAngle θ i ∈ Ioo 0 π :=
  ⟨half_pos (hθ.gap_mem i).1, by unfold oppositeAngle; linarith only [(hθ.gap_mem i).2]⟩

theorem dist_eq_chord (c : ℂ) (hρ : 0 < ρ) (i : Fin (n + 1)) :
    dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) = chord ρ (gap θ i) := by
  have hg := hθ.gap_mem i
  by_cases hi : i = Fin.last n
  · subst i
    rw [gap, ite_eq_left rfl] at hg ⊢
    rw [Fin.last_add_one]
    simpa only [periodic_circleMap c ρ (θ 0)] using dist_circleMap_eq_chord c hρ hg
  · rw [gap, ite_eq_right hi] at hg ⊢
    exact dist_circleMap_eq_chord c hρ hg

theorem sideBounds_iff (c : ℂ) (hρ : 0 < ρ) (h : Fin (n + 1) → ℝ) :
    SideBounds ρ θ h ↔ ∀ i, |h (i + 1) - h i| ≤
      dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) := by
  simp only [SideBounds, hθ.dist_eq_chord c hρ]

end Ordered

def refineAngles (θ : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![θ 0, (θ 0 + θ 1) / 2, θ 1, θ 2, (θ 2 + (θ 0 + 2 * π)) / 2]

variable {θ h : Fin 3 → ℝ}

theorem Ordered.refineAngles_ordered (hθ : Ordered θ) : Ordered (refineAngles θ) := by
  have h₀ : θ 0 < θ 1 := hθ.1 (by decide)
  have h₂ : θ 2 < θ 0 + 2 * π := hθ.2
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, add_div_two_lt_right.mpr h₂⟩
  intro i
  fin_cases i
  · exact left_lt_add_div_two.mpr h₀
  · exact add_div_two_lt_right.mpr h₀
  · exact hθ.1 (show (1 : Fin 3) < 2 by decide)
  · exact left_lt_add_div_two.mpr h₂

theorem gap_refineAngles (θ : Fin 3 → ℝ) :
    gap (refineAngles θ) =
      ![gap θ 0 / 2, gap θ 0 / 2, gap θ 1, gap θ 2 / 2, gap θ 2 / 2] := by
  funext i
  fin_cases i
  · change (θ 0 + θ 1) / 2 - θ 0 = (θ 1 - θ 0) / 2
    ring
  · change θ 1 - (θ 0 + θ 1) / 2 = (θ 1 - θ 0) / 2
    ring
  · rfl
  · change (θ 2 + (θ 0 + 2 * π)) / 2 - θ 2 = (θ 0 + 2 * π - θ 2) / 2
    ring
  · change θ 0 + 2 * π - (θ 2 + (θ 0 + 2 * π)) / 2 = (θ 0 + 2 * π - θ 2) / 2
    ring

def commonGain (ρ : ℝ) (θ : Fin 3 → ℝ) : ℝ :=
  min (2 * chord ρ (gap θ 0 / 2) - chord ρ (gap θ 0))
      (2 * chord ρ (gap θ 2 / 2) - chord ρ (gap θ 2))

theorem commonGain_pos (hρ : 0 < ρ) (hθ : Ordered θ) : 0 < commonGain ρ θ :=
  lt_min (sub_pos.mpr (chord_lt_two_mul_half hρ (hθ.gap_mem 0)))
    (sub_pos.mpr (chord_lt_two_mul_half hρ (hθ.gap_mem 2)))

def refineLabels (h : Fin 3 → ℝ) (δ : ℝ) : Fin 5 → ℝ :=
  ![h 0 - δ, (h 0 - δ + h 1) / 2, h 1, h 2, (h 0 - δ + h 2) / 2]

variable {δ : ℝ}

theorem interpolate_lt {x y : ℝ} (hxy : |y - x| ≤ chord ρ g)
    (hδ : 0 ≤ δ) (hg : δ < 2 * chord ρ (g / 2) - chord ρ g) :
    |(x - δ + y) / 2 - (x - δ)| < chord ρ (g / 2) ∧
    |y - (x - δ + y) / 2| < chord ρ (g / 2) := by
  rw [abs_le] at hxy
  rw [abs_lt, abs_lt]
  constructor <;> constructor <;> linarith only [hxy.1, hxy.2, hδ, hg]

theorem refined_strict (hh : SideBounds ρ θ h) (hδ : δ ∈ Ioo 0 (commonGain ρ θ))
    (i : Fin 5) (hi : i ≠ 2) :
    |refineLabels h δ (i + 1) - refineLabels h δ i| < chord ρ (gap (refineAngles θ) i) := by
  obtain ⟨h₀, h₂⟩ := lt_min_iff.mp hδ.2
  have hleft := interpolate_lt (hh 0) hδ.1.le h₀
  have hright := interpolate_lt ((abs_sub_comm _ _).trans_le (hh 2)) hδ.1.le h₂
  rw [gap_refineAngles]
  fin_cases i
  · exact hleft.1
  · exact hleft.2
  · exact (hi rfl).elim
  · rw [abs_sub_comm]
    exact hright.2
  · rw [abs_sub_comm]
    exact hright.1

theorem SideBounds.refined (hh : SideBounds ρ θ h) (hδ : δ ∈ Ioo 0 (commonGain ρ θ)) :
    SideBounds ρ (refineAngles θ) (refineLabels h δ) := by
  intro i
  by_cases hi : i = 2
  · subst i
    exact hh 1
  · exact (refined_strict hh hδ i hi).le

end DelaunayDirect.TerminalRefinement
