module

public import DelaunayChains.SaturatedGates.SuffixRotation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side
open scoped Real

variable {n : ℕ} (C : DiskChain n) (i : Fin (n + 1)) (s : Side)

def arcDirection : Side → ℝ
  | upper => -1
  | lower => 1

def railAdvance : ℝ :=
  (C.disk i).arcPos s (C.pos (tag i.succ s)) -
    (C.disk i).arcPos s (C.pos (tag i.castSucc s))

theorem rail_eq_radius_mul_advance :
    C.rail i s = (C.disk i).radius * railAdvance C i s := rfl

theorem railAdvance_mem : railAdvance C i s ∈ Set.Ico 0 (2 * π) :=
  ⟨sub_nonneg.mpr (C.ordered i s), (le_abs_self _).trans_lt (Complex.abs_arg_sub_arg_lt _ _)⟩

theorem railAdvance_pos_iff : 0 < railAdvance C i s ↔ 0 < C.rail i s := by
  rw [rail_eq_radius_mul_advance, mul_pos_iff_of_pos_left (C.disk i).radius_pos]

variable {C i} {A : DiskChain n} {t : ℝ} {z : ℂ}

theorem arg_radialFactor_mul_exp (hz : z ≠ 0) (ht : t ∈ Set.Ioc (-π) π) :
    ((radialFactor s (z * (Circle.exp t : ℂ))).arg : Real.Angle) =
      ((radialFactor s z).arg : Real.Angle) + ((arcDirection s * t : ℝ) : Real.Angle) := by
  cases s <;> simp only [arcDirection, radialFactor, Complex.arg_conj_coe_angle,
    Complex.arg_mul_coe_angle hz (Circle.coe_ne_zero _), Circle.arg_exp ht.1 ht.2,
    neg_add, neg_one_mul, one_mul, Real.Angle.coe_neg]

theorem railAdvance_coe_of_exit_rotation (hz : z ≠ 0) (ht : t ∈ Set.Ioc (-π) π)
    (hin : complexCoord (A.pos (tag i.castSucc s) - (A.disk i).center) =
      z * complexCoord (C.pos (tag i.castSucc s) - (C.disk i).center))
    (hout : complexCoord (A.pos (tag i.succ s) - (A.disk i).center) =
      z * (Circle.exp t : ℂ) * complexCoord (C.pos (tag i.succ s) - (C.disk i).center)) :
    (railAdvance A i s : Real.Angle) =
      ((railAdvance C i s + arcDirection s * t : ℝ) : Real.Angle) := by
  rw [railAdvance, railAdvance, Real.Angle.coe_add, Real.Angle.coe_sub, Real.Angle.coe_sub,
    arcPos_shift s (C.exit_on i s) (mul_ne_zero hz (Circle.coe_ne_zero _)) hout,
    arcPos_shift s (C.entrance_on i s) hz hin, arg_radialFactor_mul_exp s hz ht]
  abel

theorem railAdvance_eq_of_coe {a : ℝ} (ha : a ∈ Set.Ico 0 (2 * π))
    (he : (railAdvance A i s : Real.Angle) = (a : Real.Angle)) : railAdvance A i s = a := by
  have hinj := AddCircle.injOn_coe_Ico (2 * π) 0
  rw [zero_add] at hinj
  exact hinj (railAdvance_mem A i s) ha he

theorem SuffixCompetitor.pivot_rail (h : SuffixCompetitor C i t A)
    (ht : t ∈ Set.Ioc (-π) π)
    (ha : railAdvance C i s + arcDirection s * t ∈ Set.Ico 0 (2 * π)) :
    A.rail i s = C.rail i s + arcDirection s * (C.disk i).radius * t := by
  obtain ⟨hin, hout⟩ := h.pivot_vectors s
  have he := railAdvance_coe_of_exit_rotation s (Circle.coe_ne_zero _) ht hin hout
  rw [rail_eq_radius_mul_advance, h.radius, railAdvance_eq_of_coe s ha he,
    rail_eq_radius_mul_advance, mul_add, mul_left_comm _ (arcDirection s), mul_assoc]

variable {F : ℝ → DiskChain n}

theorem eventually_pivot_rail (hp : 0 < C.rail i s)
    (hF : ∀ᶠ t in 𝓝 0, SuffixCompetitor C i t (F t)) :
    ∀ᶠ t in 𝓝 0, (F t).rail i s = C.rail i s + arcDirection s * (C.disk i).radius * t := by
  have hc : Continuous (fun t : ℝ => railAdvance C i s + arcDirection s * t) := by fun_prop
  have ht := hc.tendsto 0
  simp only [mul_zero, add_zero] at ht
  have hm := Ico_mem_nhds ((railAdvance_pos_iff C i s).mpr hp) (railAdvance_mem C i s).2
  filter_upwards [hF, Ioc_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos, ht hm]
    with t h hπ ha
  exact h.pivot_rail s hπ ha

theorem eventually_pivot_rails (hp : PositivePair C i)
    (hF : ∀ᶠ t in 𝓝 0, SuffixCompetitor C i t (F t)) :
    ∀ᶠ t in 𝓝 0, (F t).rail i upper = C.rail i upper - (C.disk i).radius * t ∧
      (F t).rail i lower = C.rail i lower + (C.disk i).radius * t := by
  filter_upwards [eventually_pivot_rail upper (hp upper) hF,
    eventually_pivot_rail lower (hp lower) hF] with t hu hl
  simpa only [arcDirection, neg_one_mul, neg_mul, sub_eq_add_neg, one_mul] using And.intro hu hl

end DelaunayChains.SaturatedGates
