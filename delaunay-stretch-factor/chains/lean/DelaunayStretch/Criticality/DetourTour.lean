module

public import DelaunayStretch.Criticality.DetourRailOrder
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side Set
open scoped Real

namespace Disk

variable (O : Disk) (s : Side) {a b : ℝ}

theorem arcPoint_pi_sub (θ : ℝ) : O.arcPoint upper (π - θ) = O.arcPoint lower θ := by
  simp only [arcPoint, Real.sin_pi_sub, Real.cos_pi_sub, mul_neg, ← sub_eq_add_neg]

theorem periodic_arcPoint : Function.Periodic (O.arcPoint s) (2 * π) := by
  intro θ
  simp only [arcPoint, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem dist_arcPoint_eq (h : b - a ∈ Icc 0 (2 * π)) :
    dist (O.arcPoint s a) (O.arcPoint s b) = 2 * O.radius * Real.sin ((b - a) / 2) := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg h.1 zero_le_two)
    (by linarith only [h.2])
  have hr (θ : ℝ) : ‖O.arcPoint s θ - O.center‖ = O.radius :=
    (dist_eq_norm _ _).symm.trans ((O.mem_circle _).mp (O.arcPoint_mem_circle s θ))
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (mul_pos zero_lt_two O.radius_pos).le hs)).mp
  rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ O.center, norm_sub_sq_real,
    hr, hr, O.inner_arcPoint_sub, mul_pow, Real.sin_sq_eq_half_sub,
    mul_div_cancel₀ _ two_ne_zero]
  ring

end Disk

def Side.entranceMark : Side → Fin 5
  | upper => 0
  | lower => 3

def Side.exitMark : Side → Fin 5
  | upper => 1
  | lower => 2

namespace Ladder

variable {n : ℕ}

def Tag.level : Tag n → Fin (n + 2)
  | .source => 0
  | .gate j _ => j.castSucc.succ
  | .sink => Fin.last (n + 1)

@[simp] theorem level_tag (k : Fin (n + 2)) (s : Side) : (tag k s).level = k := by
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    cases k using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; rfl
    | cast j => rw [tag_gate]; rfl

variable (i : Fin (n + 1))

def tourTag : Fin 5 → Tag n :=
  ![tag i.castSucc upper, tag i.succ upper, tag i.succ lower,
    tag i.castSucc lower, tag i.castSucc upper]

@[simp] theorem tourTag_entrance (s : Side) : tourTag i s.entranceMark = tag i.castSucc s := by
  cases s <;> rfl

@[simp] theorem tourTag_exit (s : Side) : tourTag i s.exitMark = tag i.succ s := by
  cases s <;> rfl

@[simp] theorem tourTag_last : tourTag i 4 = tourTag i 0 := rfl

end Ladder

namespace DiskChain

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1))

def tourAngle : Fin 5 → ℝ :=
  let O := C.disk i
  let a := O.arcPos upper (C.pos (tag i.castSucc upper))
  ![a, O.arcPos upper (C.pos (tag i.succ upper)),
    π - O.arcPos lower (C.pos (tag i.succ lower)),
    π - O.arcPos lower (C.pos (tag i.castSucc lower)), a + 2 * π]

theorem tourAngle_last : C.tourAngle i 4 = C.tourAngle i 0 + 2 * π := rfl

theorem arcPoint_tourAngle : ∀ k, (C.disk i).arcPoint upper (C.tourAngle i k) =
    C.pos (tourTag i k) := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  have ha := (C.disk i).arcPoint_arcPos upper (C.entrance_on i upper)
  exact ⟨ha, (C.disk i).arcPoint_arcPos upper (C.exit_on i upper),
    ((C.disk i).arcPoint_pi_sub _).trans ((C.disk i).arcPoint_arcPos lower (C.exit_on i lower)),
    ((C.disk i).arcPoint_pi_sub _).trans ((C.disk i).arcPoint_arcPos lower (C.entrance_on i lower)),
    ((C.disk i).periodic_arcPoint upper _).trans ha⟩

theorem exit_axis_mem_tour : (C.disk i).arcHalfAngle upper ∈
    Icc (C.tourAngle i 1) (C.tourAngle i 2) := by
  have h (s : Side) := ((C.disk i).arcPos_mem_iff s (C.abs_y_center_lt_radius i)
    (C.exit_on i s)).mpr (C.tag_height_nonneg _ s)
  refine ⟨(h upper).2, ?_⟩
  change _ ≤ π - (C.disk i).arcPos lower (C.pos (tag i.succ lower))
  linarith only [(h lower).2, (C.disk i).arcHalfAngle_add]

theorem entrance_axis_mem_tour : -(C.disk i).arcHalfAngle upper + 2 * π ∈
    Icc (C.tourAngle i 3) (C.tourAngle i 4) := by
  have h (s : Side) := ((C.disk i).arcPos_mem_iff s (C.abs_y_center_lt_radius i)
    (C.entrance_on i s)).mpr (C.tag_height_nonneg _ s)
  refine ⟨?_, add_le_add_left (h upper).1 _⟩
  change π - (C.disk i).arcPos lower (C.pos (tag i.castSucc lower)) ≤ _
  linarith only [(h lower).1, (C.disk i).arcHalfAngle_add]

theorem monotone_tourAngle : Monotone (C.tourAngle i) := by
  rw [Fin.monotone_iff_le_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  have hr := C.exit_axis_mem_tour i
  have hl := C.entrance_axis_mem_tour i
  exact ⟨C.ordered i upper, hr.1.trans hr.2, sub_le_sub_left (C.ordered i lower) π,
    hl.1.trans hl.2⟩

theorem tourAngle_sub_mem {p q : Fin 5} (hpq : p ≤ q) :
    C.tourAngle i q - C.tourAngle i p ∈ Icc 0 (2 * π) := by
  have hm := C.monotone_tourAngle i
  have hq : q ≤ 4 := Fin.le_last q
  refine ⟨sub_nonneg.mpr (hm hpq), (sub_le_sub (hm hq) (hm (Fin.zero_le p))).trans_eq ?_⟩
  rw [tourAngle_last, add_sub_cancel_left]

theorem tourAngle_lt_of_ne {p q : Fin 5} (hpq : p ≤ q)
    (hne : C.pos (tourTag i p) ≠ C.pos (tourTag i q)) : C.tourAngle i p < C.tourAngle i q := by
  refine (C.monotone_tourAngle i hpq).lt_of_ne fun he => hne ?_
  rw [← C.arcPoint_tourAngle, ← C.arcPoint_tourAngle, he]

theorem tourAngle_succ_mem (j : Fin 4) : C.tourAngle i j.succ ∈
    Ico (C.tourAngle i j.castSucc) (C.tourAngle i j.castSucc + 2 * π) := by
  have hne : C.pos (tourTag i 0) ≠ C.pos (tourTag i 2) := by
    intro he
    cases (C.side_eq_and_rail_eq_zero i (a := upper) (b := lower) he).1
  have hm := C.monotone_tourAngle i
  refine ⟨hm j.castSucc_le_succ, ?_⟩
  have hj : j.succ ≤ 2 ∨ 2 ≤ j.castSucc :=
    (lt_or_ge j 2).imp Fin.succ_le_castSucc_iff.mpr Fin.castSucc_le_castSucc_iff.mpr
  rcases hj with hj | hj
  · have hr := C.tourAngle_lt_of_ne i (p := 2) (q := 4) (by decide) hne.symm
    rw [C.tourAngle_last] at hr
    exact ((hm hj).trans_lt hr).trans_le (add_le_add_left (hm (Fin.zero_le _)) _)
  · have hl := C.tourAngle_lt_of_ne i (Fin.zero_le 2) hne
    have hr : C.tourAngle i j.succ ≤ C.tourAngle i 4 := hm (Fin.le_last _)
    rw [C.tourAngle_last] at hr
    exact hr.trans_lt (add_lt_add_left (hl.trans_le (hm hj)) _)

def tourArc (j : Fin 4) : ℝ :=
  (C.disk i).radius * (C.tourAngle i j.succ - C.tourAngle i j.castSucc)

theorem tourArc_upper : C.tourArc i 0 = C.rail i upper := rfl

theorem tourArc_lower : C.tourArc i 2 = C.rail i lower := by
  exact congrArg ((C.disk i).radius * ·) (sub_sub_sub_cancel_left
    ((C.disk i).arcPos lower (C.pos (tag i.castSucc lower)))
    ((C.disk i).arcPos lower (C.pos (tag i.succ lower))) π)

theorem tourArc_nonneg (j : Fin 4) : 0 ≤ C.tourArc i j :=
  mul_nonneg (C.disk i).radius_pos.le (sub_nonneg.mpr (C.tourAngle_succ_mem i j).1)

theorem sum_Icc_tourArc {j k : Fin 4} (hjk : j ≤ k) :
    ∑ l ∈ Finset.Icc j k, C.tourArc i l =
      (C.disk i).radius * (C.tourAngle i k.succ - C.tourAngle i j.castSucc) := by
  unfold tourArc
  rw [← Finset.mul_sum, Fin.sum_Icc_sub hjk]

theorem sum_tourArc : ∑ j, C.tourArc i j = (C.disk i).radius * (2 * π) := by
  rw [← show Finset.Icc (0 : Fin 4) 3 = Finset.univ by decide,
    C.sum_Icc_tourArc i (by decide)]
  change (C.disk i).radius * (C.tourAngle i 4 - C.tourAngle i 0) = _
  rw [tourAngle_last, add_sub_cancel_left]

theorem dist_tourTag_eq {p q : Fin 5} (hpq : p ≤ q) :
    dist (C.pos (tourTag i p)) (C.pos (tourTag i q)) =
      2 * (C.disk i).radius * Real.sin ((C.tourAngle i q - C.tourAngle i p) / 2) := by
  rw [← C.arcPoint_tourAngle, ← C.arcPoint_tourAngle,
    (C.disk i).dist_arcPoint_eq upper (C.tourAngle_sub_mem i hpq)]

theorem dist_lt_tourArc {j : Fin 4}
    (hne : C.pos (tourTag i j.castSucc) ≠ C.pos (tourTag i j.succ)) :
    dist (C.pos (tourTag i j.castSucc)) (C.pos (tourTag i j.succ)) < C.tourArc i j := by
  rw [C.dist_tourTag_eq i j.castSucc_le_succ, tourArc]
  have h := C.tourAngle_lt_of_ne i j.castSucc_le_succ hne
  refine (mul_lt_mul_of_pos_left (Real.sin_lt (half_pos (sub_pos.mpr h)))
    (mul_pos zero_lt_two (C.disk i).radius_pos)).trans_eq ?_
  ring

theorem dist_le_tourArc (j : Fin 4) :
    dist (C.pos (tourTag i j.castSucc)) (C.pos (tourTag i j.succ)) ≤ C.tourArc i j := by
  rcases eq_or_ne (C.pos (tourTag i j.castSucc)) (C.pos (tourTag i j.succ)) with he | he
  · rw [he, dist_self]
    exact C.tourArc_nonneg i j
  · exact (C.dist_lt_tourArc i he).le

theorem g_le_tourArc_exit : C.g i.succ ≤ C.tourArc i 1 := C.dist_le_tourArc i 1

theorem g_le_tourArc_entrance : C.g i.castSucc ≤ C.tourArc i 3 := by
  rw [g, dist_comm]
  exact C.dist_le_tourArc i 3

end DiskChain
end DelaunayStretch
