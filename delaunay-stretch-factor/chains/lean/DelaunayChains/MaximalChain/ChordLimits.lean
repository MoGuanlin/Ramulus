module

public import DelaunayChains.MaximalChain.ChordPositions
public import DelaunayChains.MaximalChain.LimitIncidence
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.Affine

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain.IsDiskLimit
open Filter Topology Ladder Side
open scoped Real

variable {n : ℕ} {C : ℕ → DiskChain n} {ε : ℝ} {D : GateData n} {O : Fin (n + 1) → Disk}
  (h : IsDiskLimit C ε D O) (i : Fin (n + 1)) (j : Fin n)
include h

theorem isChord (hi : i = j.castSucc ∨ i = j.succ) :
    IsChord (O i) (D.pos (.gate j upper)) (D.pos (.gate j lower)) :=
  ⟨h.gate_on_incident i j hi upper, h.gate_on_incident i j hi lower, h.straddle j⟩

theorem tendsto_diskGamma :
    Tendsto (fun k => diskGamma ((C k).disk i)) atTop (𝓝 (diskGamma (O i))) :=
  (Real.continuous_arcsin.tendsto _).comp
    ((h.tendsto_centerY i).div (h.tendsto_radius i) (O i).radius_pos.ne')

theorem tendsto_chordMidpoint :
    Tendsto (fun k => midpoint ℝ ((C k).pos (.gate j upper)) ((C k).pos (.gate j lower)))
      atTop (𝓝 (midpoint ℝ (D.pos (.gate j upper)) (D.pos (.gate j lower)))) :=
  (h.tendsto_pos _).midpoint (h.tendsto_pos _)

theorem tendsto_chordNormal :
    Tendsto (fun k => chordNormal ((C k).pos (.gate j upper)) ((C k).pos (.gate j lower)))
      atTop (𝓝 (chordNormal (D.pos (.gate j upper)) (D.pos (.gate j lower)))) := by
  have hd := (h.tendsto_pos (.gate j upper)).dist (h.tendsto_pos (.gate j lower))
  have hx := (h.tendsto_pos_y (.gate j upper)).sub (h.tendsto_pos_y (.gate j lower))
  have hy := (h.tendsto_pos_x (.gate j lower)).sub (h.tendsto_pos_x (.gate j upper))
  unfold chordNormal
  exact (hd.inv₀ (dist_pos.mpr (h.gate_ne j)).ne').smul (tendsto_pt hx hy)

theorem tendsto_chordPhi :
    Tendsto (fun k => chordPhi ((C k).pos (.gate j upper)) ((C k).pos (.gate j lower)))
      atTop (𝓝 (chordPhi (D.pos (.gate j upper)) (D.pos (.gate j lower)))) := by
  have hn := h.tendsto_chordNormal j
  have hx := (continuous_x.tendsto _).comp hn
  have hy := (continuous_y.tendsto _).comp hn
  have hz := (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hx.prodMk_nhds hy)
  have hp := (h.isChord j.castSucc j (Or.inl rfl)).normal_x_pos
  exact (Complex.continuousAt_arg (Or.inl hp)).tendsto.comp hz

theorem tendsto_chordOffset :
    Tendsto (fun k => chordOffset ((C k).disk i) ((C k).pos (.gate j upper))
      ((C k).pos (.gate j lower))) atTop
      (𝓝 (chordOffset (O i) (D.pos (.gate j upper)) (D.pos (.gate j lower)))) :=
  ((h.tendsto_center i).sub (h.tendsto_chordMidpoint j)).inner (h.tendsto_chordNormal j)

theorem tendsto_chordTheta :
    Tendsto (fun k => chordTheta ((C k).disk i) ((C k).pos (.gate j upper))
      ((C k).pos (.gate j lower))) atTop
      (𝓝 (chordTheta (O i) (D.pos (.gate j upper)) (D.pos (.gate j lower)))) :=
  (Real.continuous_arccos.tendsto _).comp
    ((h.tendsto_chordOffset i j).div (h.tendsto_radius i) (O i).radius_pos.ne')

theorem tendsto_gate_arcPos (hi : i = j.castSucc ∨ i = j.succ) (s : Side) :
    Tendsto (fun k => ((C k).disk i).arcPos s ((C k).pos (.gate j s))) atTop
      (𝓝 ((O i).arcPos s (D.pos (.gate j s)))) := by
  have he := (h.isChord i j hi).arcPos_eq
  have hk (k) := (isChord_of_incident (C k) i j hi).arcPos_eq
  cases s
  · rw [he.1]
    exact (((h.tendsto_chordTheta i j).sub (h.tendsto_chordPhi j)).sub_const (π / 2)).congr
      fun k => (hk k).1.symm
  · rw [he.2]
    exact (((h.tendsto_chordTheta i j).add (h.tendsto_chordPhi j)).sub_const (π / 2)).congr
      fun k => (hk k).2.symm

theorem tendsto_gate_arcFromLeft (hi : i = j.castSucc ∨ i = j.succ) (s : Side) :
    Tendsto (fun k => arcFromLeft ((C k).disk i) s ((C k).pos (.gate j s))) atTop
      (𝓝 (arcFromLeft (O i) s (D.pos (.gate j s)))) := by
  have ht := h.tendsto_chordTheta i j
  have hg := h.tendsto_diskGamma i
  have hp := h.tendsto_chordPhi j
  have he := (h.isChord i j hi).arcFromLeft_endpoints
  have hk (k) := (isChord_of_incident (C k) i j hi).arcFromLeft_endpoints
  cases s
  · rw [he.1]
    exact ((h.tendsto_radius i).mul ((ht.add hg).sub hp)).congr fun k => (hk k).1.symm
  · rw [he.2]
    exact ((h.tendsto_radius i).mul ((ht.sub hg).add hp)).congr fun k => (hk k).2.symm

theorem tendsto_arcFromLeft_right (s : Side) :
    Tendsto (fun k => arcFromLeft ((C k).disk i) s (axisRight ((C k).disk i))) atTop
      (𝓝 (arcFromLeft (O i) s (axisRight (O i)))) := by
  have hg := (h.tendsto_diskGamma i).const_mul 2
  have he := arcFromLeft_right (O i) (h.axis_width i)
  have hk (k) := arcFromLeft_right ((C k).disk i) (MaximalChain.axis_width (C k) i)
  cases s
  · rw [he.1]
    exact ((h.tendsto_radius i).mul (hg.const_add π)).congr fun k => (hk k).1.symm
  · rw [he.2]
    exact ((h.tendsto_radius i).mul (hg.const_sub π)).congr fun k => (hk k).2.symm

end DelaunayChains.MaximalChain.IsDiskLimit
