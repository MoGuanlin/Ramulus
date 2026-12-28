module

public import DelaunayStretch.Criticality.TwoStumpCurvature
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Set
open scoped Real Topology

namespace Wedge

variable {a b c w u v l s : ℝ}

def inverseLength (a b : ℝ) : ℝ → ℝ := Function.invFunOn (f a b) (Ioo 0 π)

theorem inverseLength_f (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    inverseLength a b (f a b w) = w :=
  (strictMonoOn_f ha hb).injOn.leftInvOn_invFunOn hw

theorem inverseLength_spec (hl : l ∈ f a b '' Ioo 0 π) :
    inverseLength a b l ∈ Ioo 0 π ∧ f a b (inverseLength a b l) = l :=
  Function.invFunOn_pos hl

theorem isOpen_image_f (ha : 0 < a) (hb : 0 < b) : IsOpen (f a b '' Ioo 0 π) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have hd := (contDiffAt_f ha hb hw).hasStrictDerivAt_deriv (by simp)
  rw [← hd.map_nhds_eq (deriv_f_pos ha hb hw).ne']
  exact image_mem_map (isOpen_Ioo.mem_nhds hw)

theorem hasDerivAt_inverseLength (ha : 0 < a) (hb : 0 < b) (hl : l ∈ f a b '' Ioo 0 π) :
    HasDerivAt (inverseLength a b) (deriv (f a b) (inverseLength a b l))⁻¹ l := by
  obtain ⟨w, hw, rfl⟩ := hl
  rw [inverseLength_f ha hb hw]
  have hd := (contDiffAt_f ha hb hw).hasStrictDerivAt_deriv (by simp)
  exact (hd.to_local_left_inverse (deriv_f_pos ha hb hw).ne'
    ((isOpen_Ioo.eventually_mem hw).mono fun _ hx => inverseLength_f ha hb hx)).hasDerivAt

theorem hasDerivAt_deriv_inverseLength (ha : 0 < a) (hb : 0 < b) (hl : l ∈ f a b '' Ioo 0 π) :
    let w := inverseLength a b l
    HasDerivAt (deriv (inverseLength a b)) (-deriv (deriv (f a b)) w / deriv (f a b) w ^ 3) l := by
  have hw := (inverseLength_spec hl).1
  have hd := (hasDerivAt_deriv_f ha hb hw).differentiableAt.hasDerivAt.comp l
    (hasDerivAt_inverseLength ha hb hl)
  have hi := hd.inv (deriv_f_pos ha hb hw).ne'
  refine (hi.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [(isOpen_image_f ha hb).eventually_mem hl] with x hx
    exact (hasDerivAt_inverseLength ha hb hx).deriv
  · simp only [Function.comp_apply]
    ring

theorem inverseLength_derivatives (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    deriv (inverseLength a b) (f a b w) = 1 / deriv (f a b) w ∧
    deriv (deriv (inverseLength a b)) (f a b w) =
      -deriv (deriv (f a b)) w / deriv (f a b) w ^ 3 := by
  have hl := mem_image_of_mem (f a b) hw
  rw [(hasDerivAt_inverseLength ha hb hl).deriv, (hasDerivAt_deriv_inverseLength ha hb hl).deriv,
    inverseLength_f ha hb hw, one_div]
  exact ⟨rfl, rfl⟩

def turnForIncrement (a b w s : ℝ) : ℝ := inverseLength a b (f a b w + s) - w

theorem turnForIncrement_zero (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    turnForIncrement a b w 0 = 0 := by
  rw [turnForIncrement, add_zero, inverseLength_f ha hb hw, sub_self]

theorem eventually_increment_turnForIncrement (ha : 0 < a) (hb : 0 < b) (hw : w ∈ Ioo 0 π) :
    ∀ᶠ s in 𝓝 0, w + turnForIncrement a b w s ∈ Ioo 0 π ∧
      increment a b w (turnForIncrement a b w s) = s := by
  have hl : f a b w + 0 ∈ f a b '' Ioo 0 π := by
    rw [add_zero]
    exact mem_image_of_mem _ hw
  have hc : ContinuousAt (fun s => f a b w + s) 0 := continuousAt_const.add continuousAt_id
  filter_upwards [hc.eventually_mem ((isOpen_image_f ha hb).mem_nhds hl)] with s hs
  obtain ⟨hm, he⟩ := inverseLength_spec hs
  rw [increment, turnForIncrement, add_sub_cancel, he, add_sub_cancel_left]
  exact ⟨hm, rfl⟩

end Wedge

namespace DiskChain

variable {n : ℕ} {C : DiskChain n} {i : Fin (n + 1)}

def wedgeTurn (C : DiskChain n) (i : Fin (n + 1)) : ℝ → ℝ :=
  Wedge.turnForIncrement (C.g i.castSucc) (C.g i.succ) (C.meanRailAngle i)

theorem IsWedge.wedgeTurn_zero (hw : C.IsWedge i) : C.wedgeTurn i 0 = 0 :=
  Wedge.turnForIncrement_zero hw.chords_pos.1 hw.chords_pos.2 hw.angle_mem

end DiskChain
end DelaunayStretch
