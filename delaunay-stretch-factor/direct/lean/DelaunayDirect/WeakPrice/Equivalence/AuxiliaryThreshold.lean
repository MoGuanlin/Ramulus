module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryScoreSupremum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace TerminalRefinement

variable {ρ g : ℝ} {n : ℕ} {θ h : Fin (n + 1) → ℝ}

theorem chord_le_arc (hρ : 0 ≤ ρ) (hg : 0 ≤ g) : chord ρ g ≤ ρ * g := by
  calc
    _ ≤ 2 * ρ * (g / 2) :=
      mul_le_mul_of_nonneg_left (sin_le (div_nonneg hg zero_le_two)) (mul_nonneg zero_le_two hρ)
    _ = _ := by ring

theorem arc_le_pi_div_two_mul_chord (hρ : 0 ≤ ρ) (hg : g ∈ Icc 0 π) :
    ρ * g ≤ π / 2 * chord ρ g := by
  have hs : g / π ≤ sin (g / 2) := by
    rw [show g / π = 2 / π * (g / 2) by ring]
    exact mul_le_sin (div_nonneg hg.1 zero_le_two) (div_le_div_of_nonneg_right hg.2 zero_le_two)
  rw [div_le_iff₀ pi_pos] at hs
  calc
    _ ≤ ρ * (sin (g / 2) * π) := mul_le_mul_of_nonneg_left hs hρ
    _ = _ := by
      unfold chord
      ring

namespace Ordered

variable [NeZero n] (hθ : Ordered θ) (hρ : 0 < ρ) (hh : SideBounds ρ θ h)
include hθ hρ hh

theorem abs_sub_le_gap (i : Fin (n + 1)) : |h (i + 1) - h i| ≤ ρ * gap θ i :=
  (hh i).trans (chord_le_arc hρ.le (hθ.gap_mem i).1.le)

theorem abs_sub_le_arc {i j : Fin (n + 1)} (hij : i ≤ j) :
    |h j - h i| ≤ ρ * (θ j - θ i) := by
  have hstep (k : Fin n) := hθ.abs_sub_le_gap hρ hh k.castSucc
  simp only [gap, ite_eq_right (Fin.castSucc_ne_last _), Fin.coeSucc_eq_succ,
    abs_sub_le_iff] at hstep
  have hp : Monotone (fun k => ρ * θ k + h k) :=
    Fin.monotone_iff_le_succ.mpr fun k => by linarith only [(hstep k).2]
  have hm : Monotone (fun k => ρ * θ k - h k) :=
    Fin.monotone_iff_le_succ.mpr fun k => by linarith only [(hstep k).1]
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hp hij, hm hij]

theorem abs_sub_le_complementary_arc (i j : Fin (n + 1)) :
    |h j - h i| ≤ ρ * (2 * π - (θ j - θ i)) := by
  have hc := hθ.abs_sub_le_gap hρ hh (Fin.last n)
  rw [gap, ite_eq_left rfl, Fin.last_add_one] at hc
  rw [abs_sub_comm]
  calc
    _ ≤ |h i - h 0| + (|h 0 - h (Fin.last n)| + |h (Fin.last n) - h j|) :=
      (abs_sub_le _ (h 0) _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
    _ ≤ _ := by
      linarith only [hθ.abs_sub_le_arc hρ hh (Fin.zero_le i), hc,
        hθ.abs_sub_le_arc hρ hh (Fin.le_last j)]

theorem abs_sub_le_pi_div_two_mul_dist (c : ℂ) (i j : Fin (n + 1)) :
    |h i - h j| ≤ π / 2 * dist (circleMap c ρ (θ i)) (circleMap c ρ (θ j)) := by
  suffices hlt : ∀ a b, a < b →
      |h b - h a| ≤ π / 2 * dist (circleMap c ρ (θ a)) (circleMap c ρ (θ b)) by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [abs_sub_comm]
      exact hlt i j hij
    · simp
    · rw [dist_comm]
      exact hlt j i hji
  intro a b hab
  have hg : θ b - θ a ∈ Ioo 0 (2 * π) :=
    ⟨sub_pos.mpr (hθ.1 hab), by linarith only [(hθ.angle_mem a).1, (hθ.angle_mem b).2]⟩
  rw [dist_circleMap_eq_chord c hρ hg]
  rcases le_total (θ b - θ a) π with he | he
  · exact (hθ.abs_sub_le_arc hρ hh hab.le).trans (arc_le_pi_div_two_mul_chord hρ.le ⟨hg.1.le, he⟩)
  have hg' : 2 * π - (θ b - θ a) ∈ Icc 0 π :=
    ⟨sub_nonneg.mpr hg.2.le, by linarith only [he]⟩
  have hc : chord ρ (2 * π - (θ b - θ a)) = chord ρ (θ b - θ a) := by
    rw [chord, show (2 * π - (θ b - θ a)) / 2 = π - (θ b - θ a) / 2 by ring,
      sin_pi_sub, chord]
  rw [← hc]
  exact (hθ.abs_sub_le_complementary_arc hρ hh a b).trans (arc_le_pi_div_two_mul_chord hρ.le hg')

end Ordered

end TerminalRefinement

namespace SaturatedPrice

variable {n M B b j : ℕ} {r : ℝ}

theorem AuxiliaryDevelopment.d_H_le_pi_div_two_mul_dist (D : AuxiliaryDevelopment n)
    (i : Fin (n + 1)) (x y : (D.cell i).Vertex) :
    D.boundary.d_H D.develop (D.vertexMap i x) (D.vertexMap i y) ≤
      π / 2 * dist (D.develop (D.vertexMap i x)) (D.develop (D.vertexMap i y)) := by
  rw [D.develop_vertexMap, D.develop_vertexMap, D.boundary.d_H_le_iff_labels]
  intro h hh
  exact (D.cell i).ordered.abs_sub_le_pi_div_two_mul_dist (D.cell i).radius_pos
    ((D.sideAdmissible_iff h).mp hh i) (D.cell i).center x y

theorem AuxiliaryTest.distance_le_pi_div_two (T : AuxiliaryTest 0) : T.distance ≤ π / 2 := by
  have h := T.d_H_le_pi_div_two_mul_dist 0 (T.cell 0).entry (T.cell 0).exit
  have ht : T.vertexMap 0 (T.cell 0).exit = T.boundary.target := T.vertexMap_target
  rwa [T.vertexMap_source, ht, T.develop_source, T.develop_target, dist_comm, dist_zero_right,
    norm_one, mul_one] at h

theorem level_lower_bound {W : ℕ → ℝ}
    (hlower : 1.59349860184618 < sInf weakPrices)
    (hbracket : ∀ j ≥ 32, sInf weakPrices ≤ W j + 3 * (1 / 2 : ℝ) ^ j) (hj : 32 ≤ j) :
    1.59 < sInf weakPrices - 3 * (1 / 2 : ℝ) ^ j ∧
      sInf weakPrices - 3 * (1 / 2 : ℝ) ^ j ≤ W j := by
  have he := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) hj
  constructor
  · linarith only [hlower, he]
  · exact sub_le_iff_le_add.mpr (hbracket j hj)

theorem auxiliarySupremum_threshold {W : ℕ → ℝ} {scores : ℕ → Set ℝ}
    (hW : ∀ j ≥ 32, W j = sSup (insert 1 (scores j)))
    (hlift : ∀ j ≥ 32, HasScoreLifts j (scores j))
    (hw : weakPrices.Nonempty) (hlower : 1.59349860184618 < sInf weakPrices)
    (hbracket : ∀ j ≥ 32, sInf weakPrices ≤ W j + 3 * (1 / 2 : ℝ) ^ j) (hj : 32 ≤ j) (M : ℕ) :
    π / 2 < 1.59 ∧ 1.59 < W j ∧ W j ≤ auxiliarySupremum M (initialBudget j M) := by
  obtain ⟨h₁, h₂⟩ := level_lower_bound hlower hbracket hj
  exact ⟨by linarith only [pi_lt_d2], h₁.trans_le h₂, level_le_auxiliarySupremum hW hlift hw hj M⟩

def leastBudget (M B : ℕ) : ℕ :=
  Nat.find (show ∃ b, auxiliarySupremum M b = auxiliarySupremum M B from ⟨B, rfl⟩)

theorem isLeast_leastBudget (M B : ℕ) :
    IsLeast {b | auxiliarySupremum M b = auxiliarySupremum M B} (leastBudget M B) :=
  Nat.isLeast_find _

theorem auxiliarySupremum_leastBudget (M B : ℕ) :
    auxiliarySupremum M (leastBudget M B) = auxiliarySupremum M B :=
  (isLeast_leastBudget M B).1

theorem leastBudget_le (M B : ℕ) : leastBudget M B ≤ B :=
  (isLeast_leastBudget M B).2 rfl

theorem leastBudget_pos (h : 1 < auxiliarySupremum M B) : 0 < leastBudget M B := by
  refine Nat.pos_of_ne_zero fun he => ?_
  have hB := auxiliarySupremum_leastBudget M B
  rw [he, auxiliarySupremum_zero] at hB
  exact h.ne hB

theorem auxiliarySupremum_lt_of_lt_leastBudget (hw : weakPrices.Nonempty)
    (hb : b < leastBudget M B) : auxiliarySupremum M b < auxiliarySupremum M B :=
  lt_of_le_of_ne (monotone_auxiliarySupremum hw M (hb.le.trans (leastBudget_le M B)))
    (fun he => hb.not_ge ((isLeast_leastBudget M B).2 he))

theorem auxiliarySupremum_pred_lt (hw : weakPrices.Nonempty) (h : 1 < auxiliarySupremum M B) :
    auxiliarySupremum M (leastBudget M B - 1) < auxiliarySupremum M B :=
  auxiliarySupremum_lt_of_lt_leastBudget hw (Nat.sub_lt (leastBudget_pos h) Nat.one_pos)

def IsAuxiliaryThreshold (M B : ℕ) (r : ℝ) : Prop :=
  max (auxiliarySupremum M (leastBudget M B - 1)) (π / 2) < r ∧ r < auxiliarySupremum M B

theorem exists_auxiliaryThreshold (hw : weakPrices.Nonempty) (h : π / 2 < auxiliarySupremum M B) :
    ∃ r, IsAuxiliaryThreshold M B r :=
  exists_between (max_lt (auxiliarySupremum_pred_lt hw (one_le_pi_div_two.trans_lt h)) h)

def thresholdFamily (M B : ℕ) (r : ℝ) : Set (Σ n, AuxiliaryTest n) :=
  {a | a.2.boundary.charge M ≤ leastBudget M B ∧ r ≤ a.2.distance}

namespace IsAuxiliaryThreshold

variable (hr : IsAuxiliaryThreshold M B r)
include hr

theorem previous_lt : auxiliarySupremum M (leastBudget M B - 1) < r :=
  (max_lt_iff.mp hr.1).1

theorem pi_div_two_lt : π / 2 < r := (max_lt_iff.mp hr.1).2

theorem one_lt : 1 < r := one_le_pi_div_two.trans_lt hr.pi_div_two_lt

theorem exists_test :
    ∃ a ∈ thresholdFamily M B r, r < a.2.distance := by
  obtain ⟨n, T, hT, hd⟩ := exists_test_of_lt_auxiliarySupremum hr.one_lt.le
    (hr.2.trans_eq (auxiliarySupremum_leastBudget M B).symm)
  exact ⟨⟨n, T⟩, ⟨hT, hd.le⟩, hd⟩

theorem nonempty : (thresholdFamily M B r).Nonempty := by
  obtain ⟨a, ha, _⟩ := hr.exists_test
  exact ⟨a, ha⟩

theorem isLUB (hw : weakPrices.Nonempty) :
    IsLUB ((fun a => a.2.distance) '' thresholdFamily M B r) (auxiliarySupremum M B) := by
  have h := isLUB_testDistances_ge (bddAbove_auxiliaryDistances hw M (leastBudget M B))
    hr.one_lt.le (hr.2.trans_eq (auxiliarySupremum_leastBudget M B).symm)
  rw [auxiliarySupremum_leastBudget] at h
  simpa only [Set.image, Sigma.exists, thresholdFamily, mem_ofPred_eq, and_assoc] using h

theorem two_le_cells {T : AuxiliaryTest n} (hT : ⟨n, T⟩ ∈ thresholdFamily M B r) :
    2 ≤ n + 1 := by
  cases n with
  | zero => exact absurd (hr.pi_div_two_lt.trans_le hT.2) T.distance_le_pi_div_two.not_gt
  | succ n => omega

theorem charge_eq (hw : weakPrices.Nonempty) {T : AuxiliaryTest n}
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r) : T.boundary.charge M = leastBudget M B := by
  refine hT.1.eq_or_lt.resolve_right fun hlt => ?_
  have hc : T.boundary.charge M ≤ leastBudget M B - 1 := Nat.le_sub_one_of_lt hlt
  exact hr.previous_lt.not_ge (hT.2.trans
    (T.distance_le_auxiliarySupremum hc (bddAbove_auxiliaryDistances hw M _)))

end IsAuxiliaryThreshold

end SaturatedPrice

end DelaunayDirect
