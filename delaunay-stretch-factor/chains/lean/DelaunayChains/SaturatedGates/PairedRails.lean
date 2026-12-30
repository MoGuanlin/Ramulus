module

public import DelaunayChains.SaturatedGates.PairedCompetitor
public import DelaunayChains.SaturatedGates.PivotRails
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side
open scoped Real

variable {n : ℕ} {C : DiskChain n} {i j : Fin (n + 1)}

def GateData.advance (G : GateData n) (k : Fin (n + 1)) (s : Side) : ℝ :=
  (G.disk k).arcPos s (G.pos (tag k.succ s)) -
    (G.disk k).arcPos s (G.pos (tag k.castSucc s))

theorem GateTendsto.advance {α : Type*} {l : Filter α} {F : α → GateData n}
    (h : GateTendsto F l C) (k : Fin (n + 1)) (s : Side) :
    Tendsto (fun t => (F t).advance k s) l (𝓝 (railAdvance C k s)) := by
  simpa only [arcFromLeft_sub, GateData.advance, railAdvance] using
    (h.exit k s).sub (h.entrance k s)

theorem eventually_eq_of_angle {α : Type*} {l : Filter α} {f g : α → ℝ} {x : ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 x))
    (he : ∀ᶠ t in l, (f t : Real.Angle) = (g t : Real.Angle)) : f =ᶠ[l] g := by
  have hm : Set.Ico (x - π) (x - π + 2 * π) ∈ 𝓝 x :=
    Ico_mem_nhds (sub_lt_self _ Real.pi_pos) (by linarith only [Real.pi_pos])
  filter_upwards [hf hm, hg hm, he] with t h₁ h₂ ht
  exact AddCircle.injOn_coe_Ico (2 * π) (x - π) h₁ h₂ ht

private theorem eventually_rail_turn {F : ℝ → GateData n} (h : GateTendsto F (𝓝 0) C)
    (k : Fin (n + 1)) (s : Side) (a : ℝ)
    (hr : ∀ t, ((F t).disk k).radius = (C.disk k).radius)
    (ha : ∀ t, t / (C.disk k).radius ∈ Set.Ioc (-π) π →
      ((F t).advance k s : Real.Angle) =
        ((railAdvance C k s + a * (t / (C.disk k).radius) : ℝ) : Real.Angle)) :
    ∀ᶠ t in 𝓝 0, (F t).rail k s = C.rail k s + a * t := by
  have ht : Tendsto (fun t : ℝ => t / (C.disk k).radius) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_div] using
      (tendsto_id (x := 𝓝 (0 : ℝ))).div_const (C.disk k).radius
  have hg : Tendsto (fun t => railAdvance C k s + a * (t / (C.disk k).radius))
      (𝓝 0) (𝓝 (railAdvance C k s)) := by
    simpa only [mul_zero, add_zero] using (ht.const_mul a).const_add (railAdvance C k s)
  have hm := Ioc_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  have he := eventually_eq_of_angle (h.advance k s) hg ((ht.eventually hm).mono ha)
  filter_upwards [he] with t heq
  change ((F t).disk k).radius * (F t).advance k s = _
  rw [hr, heq, mul_add, mul_left_comm _ a, mul_div_cancel₀ _ (C.disk k).radius_pos.ne',
    rail_eq_radius_mul_advance]

structure PairedRails (C : DiskChain n) (i j : Fin (n + 1)) (t : ℝ)
    (w : Fin (n + 1) → Side → ℝ) : Prop where
  left_upper : w i upper = C.rail i upper + t
  left_lower : w i lower = C.rail i lower - t
  right_upper : w j upper = C.rail j upper - t
  right_lower : w j lower = C.rail j lower + t

namespace pairedRotation

variable (C)

theorem eventually_left_rail (hij : i < j) (s : Side) :
    ∀ᶠ t in 𝓝 0, ((pairedRotation C i j t).aligned (C.pos .source)).rail i s =
      C.rail i s - arcDirection s * t := by
  simp only [sub_eq_add_neg, ← neg_mul]
  refine eventually_rail_turn (tendsto C i j).aligned i s (-arcDirection s) (fun _ => rfl) ?_
  intro t ht
  let G := pairedRotation C i j t
  have hz := Circle.coe_ne_zero (terminalRotation (G.pos .source) (G.pos .sink))
  obtain ⟨hin, hout⟩ := left_vectors C t hij s
  rw [GateData.advance, railAdvance, Real.Angle.coe_add, Real.Angle.coe_sub, Real.Angle.coe_sub,
    arcPos_shift s (C.exit_on i s) hz hout,
    arcPos_shift s (C.entrance_on i s) (mul_ne_zero hz (Circle.coe_ne_zero _)) hin,
    arg_radialFactor_mul_exp s hz ht, neg_mul, Real.Angle.coe_neg]
  abel

theorem eventually_right_rail (hij : i < j) (s : Side) :
    ∀ᶠ t in 𝓝 0, ((pairedRotation C i j t).aligned (C.pos .source)).rail j s =
      C.rail j s + arcDirection s * t := by
  refine eventually_rail_turn (tendsto C i j).aligned j s (arcDirection s) (fun _ => rfl) ?_
  intro t ht
  let G := pairedRotation C i j t
  have hz := Circle.coe_ne_zero (terminalRotation (G.pos .source) (G.pos .sink))
  obtain ⟨hin, hout⟩ := right_vectors C t hij s
  rw [GateData.advance, railAdvance, Real.Angle.coe_add, Real.Angle.coe_sub, Real.Angle.coe_sub,
    arcPos_shift s (C.exit_on j s) (mul_ne_zero hz (Circle.coe_ne_zero _)) hout,
    arcPos_shift s (C.entrance_on j s) hz hin, arg_radialFactor_mul_exp s hz ht]
  abel

theorem eventually_rails (hij : i < j) :
    ∀ᶠ t in 𝓝 0, PairedRails C i j t ((pairedRotation C i j t).aligned (C.pos .source)).rail := by
  filter_upwards [eventually_left_rail C hij upper, eventually_left_rail C hij lower,
    eventually_right_rail C hij upper, eventually_right_rail C hij lower] with t hu hl hu' hl'
  simp only [arcDirection, neg_one_mul, one_mul, sub_neg_eq_add, ← sub_eq_add_neg] at hu hl hu' hl'
  exact ⟨hu, hl, hu', hl'⟩

end pairedRotation

theorem PairedCompetitor.pivot_rails {A : DiskChain n} {t : ℝ} (h : PairedCompetitor C i j t A)
    (hr : PairedRails C i j t ((pairedRotation C i j t).aligned (C.pos .source)).rail) :
    PairedRails C i j t A.rail := by
  rw [show A.rail = _ from funext fun k => funext (h.rail_eq k)]
  exact hr

end DelaunayChains.SaturatedGates
