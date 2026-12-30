module

public import DelaunayChains.SaturatedGates.MovingTerminals
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Side
open scoped Real

def diskAngle (O : Disk) : ℝ := Real.arcsin (y O.center / O.radius)

def arcFromLeft (O : Disk) (s : Side) (p : Pt) : ℝ :=
  O.arcPos s p + O.arcHalfAngle s

section Positions

variable (O : Disk) (s : Side)

theorem arcHalfAngle_upper : O.arcHalfAngle upper = π / 2 + diskAngle O := by
  rw [Disk.arcHalfAngle, Side.height, neg_div, Real.arccos_eq_pi_div_two_sub_arcsin,
    Real.arcsin_neg, sub_neg_eq_add, diskAngle]

theorem arcHalfAngle_lower : O.arcHalfAngle lower = π / 2 - diskAngle O := by
  rw [Disk.arcHalfAngle, Side.height, neg_neg, Real.arccos_eq_pi_div_two_sub_arcsin, diskAngle]

theorem arcFromLeft_eq_sub (hw : |y O.center| < O.radius) (p : Pt) :
    arcFromLeft O s p =
      O.arcPos s p - O.arcPos s (O.arcPoint s (-O.arcHalfAngle s)) := by
  have ha := (O.arcHalfAngle_spec s hw).1
  rw [arcFromLeft, O.arcPos_arcPoint s
    ⟨neg_lt_neg ha.2, (neg_nonpos.mpr ha.1.le).trans Real.pi_pos.le⟩, sub_neg_eq_add]

theorem arcFromLeft_right (hw : |y O.center| < O.radius) :
    arcFromLeft O s (O.arcPoint s (O.arcHalfAngle s)) =
      match s with
      | upper => π + 2 * diskAngle O
      | lower => π - 2 * diskAngle O := by
  have ha := (O.arcHalfAngle_spec s hw).1
  rw [arcFromLeft, O.arcPos_arcPoint s ⟨(neg_lt_zero.mpr Real.pi_pos).trans ha.1, ha.2.le⟩]
  cases s
  · rw [arcHalfAngle_upper]
    linarith
  · rw [arcHalfAngle_lower]
    linarith

theorem arcFromLeft_sub (p q : Pt) :
    arcFromLeft O s q - arcFromLeft O s p = O.arcPos s q - O.arcPos s p :=
  add_sub_add_right_eq_sub _ _ _

end Positions

namespace DiskTendsto

variable {α : Type*} {l : Filter α} {O : α → Disk} {O₀ : Disk} {p : α → Pt} {p₀ : Pt}

theorem diskAngle (h : DiskTendsto O l O₀) :
    Tendsto (fun t => diskAngle (O t)) l (𝓝 (diskAngle O₀)) :=
  (Real.continuous_arcsin.tendsto _).comp ((tendsto_y h.center).div h.radius O₀.radius_pos.ne')

theorem arcHalfAngle (h : DiskTendsto O l O₀) (s : Side) :
    Tendsto (fun t => (O t).arcHalfAngle s) l (𝓝 (O₀.arcHalfAngle s)) := by
  cases s
  · simp only [arcHalfAngle_upper]
    exact tendsto_const_nhds.add h.diskAngle
  · simp only [arcHalfAngle_lower]
    exact tendsto_const_nhds.sub h.diskAngle

theorem radial (h : DiskTendsto O l O₀) (s : Side) (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun t => (O t).radial s (p t)) l (𝓝 (O₀.radial s p₀)) := by
  have hx := (tendsto_x hp).sub (tendsto_x h.center)
  cases s
  · have hy := (tendsto_y hp).sub (tendsto_y h.center)
    exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hy.prodMk_nhds hx)
  · have hy := (tendsto_y h.center).sub (tendsto_y hp)
    exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hy.prodMk_nhds hx)

theorem arcPos (h : DiskTendsto O l O₀) (s : Side) (hp : Tendsto p l (𝓝 p₀))
    (hb : O₀.radial s p₀ ∈ Complex.slitPlane) :
    Tendsto (fun t => (O t).arcPos s (p t)) l (𝓝 (O₀.arcPos s p₀)) :=
  (Complex.continuousAt_arg hb).tendsto.comp (h.radial s hp)

theorem arcFromLeft (h : DiskTendsto O l O₀) (s : Side) (hp : Tendsto p l (𝓝 p₀))
    (hb : O₀.radial s p₀ ∈ Complex.slitPlane) :
    Tendsto (fun t => arcFromLeft (O t) s (p t)) l (𝓝 (arcFromLeft O₀ s p₀)) :=
  (h.arcPos s hp hb).add (h.arcHalfAngle s)

end DiskTendsto

end DelaunayChains.SaturatedGates
