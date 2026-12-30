import DelaunayChains.NumericInterface

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

variable {C x s : ℝ}

def IsControl (C x s : ℝ) : Prop :=
  s ∈ Icc (56 / 100 : ℝ) (88 / 100) ∧ Q_poly C x s ≤ -2 / 10

theorem IsControl.mem_Ioo (hs : IsControl C x s) : s ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩

theorem matched_control (fig : LimitFigureBounds) (hC : C ∈ boxI)
    (hx : x ∈ J_anchor fig.H) : IsControl C x (fig.tFam C x) := by
  obtain ⟨hl, hr, _, _, hQ⟩ := fig.hstrip_t C hC x hx
  exact ⟨⟨hl.le, hr.le⟩, hQ.le⟩

def runSpeed (h s : ℝ) : ℝ := h / s * (1 / ell s - 1)

structure RunDerivAt (I : Set ℝ) (x s : ℝ) (h X F : ℝ → ℝ) : Prop where
  height : HasDerivWithinAt h (-(h x / s)) I x
  horizontal : HasDerivWithinAt X (runSpeed (h x) s * sin (x + arcsin s)) I x
  label : HasDerivWithinAt F (runSpeed (h x) s) I x

structure IsRun (C a g : ℝ) (s h X F : ℝ → ℝ) : Prop where
  continuous : ContinuousOn s (Icc a g)
  control : ∀ x ∈ Icc a g, IsControl C x (s x)
  flow : ∀ x ∈ Icc a g, RunDerivAt (Icc a g) x (s x) h X F

end

end DelaunayChains.LimitFigure
