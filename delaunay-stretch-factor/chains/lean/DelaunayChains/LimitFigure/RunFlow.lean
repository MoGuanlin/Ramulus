import DelaunayChains.LimitFigure.RunEquations
import DelaunayChains.LimitFigure.RunKernel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace DelaunayChains.LimitFigure

open ODEModel Real Set

noncomputable section

@[ext] structure RunState where
  h : ℝ
  X : ℝ
  F : ℝ

def runHeight (a : ℝ) (s : ℝ → ℝ) (h₀ x : ℝ) : ℝ :=
  h₀ * exp (-(∫ u in a..x, 1 / s u))

def runFlow (a : ℝ) (s : ℝ → ℝ) (p : RunState) (x : ℝ) : RunState :=
  let h := runHeight a s p.h
  let v := fun u => runSpeed (h u) (s u)
  ⟨h x, p.X + ∫ u in a..x, v u * sin (u + arcsin (s u)), p.F + ∫ u in a..x, v u⟩

@[simp] theorem runHeight_initial (a : ℝ) (s : ℝ → ℝ) (h₀ : ℝ) :
    runHeight a s h₀ a = h₀ := by simp [runHeight]

@[simp] theorem runFlow_initial (a : ℝ) (s : ℝ → ℝ) (p : RunState) :
    runFlow a s p a = p := by simp [runFlow]

@[simp] theorem runFlow_height (a : ℝ) (s : ℝ → ℝ) (p : RunState) (x : ℝ) :
    (runFlow a s p x).h = runHeight a s p.h x := rfl

variable {C a g x y h₀ : ℝ} {s h X F : ℝ → ℝ}

theorem runHeight_pos (hh : 0 < h₀) (a : ℝ) (s : ℝ → ℝ) (x : ℝ) :
    0 < runHeight a s h₀ x :=
  mul_pos hh (exp_pos _)

theorem runSpeed_pos {b u : ℝ} (hb : 0 < b) (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < runSpeed b u := by
  have he : ell u < 1 := by nlinarith [ell_sq hu, sq_pos_of_pos hu.1]
  refine mul_pos (div_pos hb hu.1) (sub_pos.mpr ?_)
  exact (lt_div_iff₀ (ell_pos hu)).mpr (by simpa using he)

theorem hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hc : ContinuousOn f (Icc a g)) (hx : x ∈ Icc a g) :
    HasDerivWithinAt (fun z => ∫ u in a..z, f u) (f x) (Icc a g) x := by
  have : Fact (x ∈ Icc a g) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hc.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hx)

private theorem continuousOn_reciprocal (hc : ContinuousOn s (Icc a g))
    (hs : ∀ u ∈ Icc a g, IsControl C u (s u)) :
    ContinuousOn (fun u => 1 / s u) (Icc a g) :=
  continuousOn_const.div hc fun u hu => (hs u hu).mem_Ioo.1.ne'

theorem hasDerivWithinAt_runHeight (h₀ : ℝ) (hc : ContinuousOn s (Icc a g))
    (hs : ∀ u ∈ Icc a g, IsControl C u (s u)) (hx : x ∈ Icc a g) :
    HasDerivWithinAt (runHeight a s h₀) (-(runHeight a s h₀ x / s x)) (Icc a g) x := by
  have hd := hasDerivWithinAt_integral_Icc (continuousOn_reciprocal hc hs) hx
  refine (hd.neg.exp.const_mul h₀).congr_deriv ?_
  simp only [runHeight, Pi.neg_apply]
  ring

theorem continuousOn_runSpeed (ch : ContinuousOn h (Icc a g)) (hc : ContinuousOn s (Icc a g))
    (hs : ∀ u ∈ Icc a g, IsControl C u (s u)) :
    ContinuousOn (fun u => runSpeed (h u) (s u)) (Icc a g) := by
  have ce : ContinuousOn (fun u => ell (s u)) (Icc a g) :=
    (continuousOn_const.sub (hc.pow 2)).sqrt
  have hn (u) (hu : u ∈ Icc a g) := (ell_pos (hs u hu).mem_Ioo).ne'
  exact (ch.div hc (fun u hu => (hs u hu).mem_Ioo.1.ne')).mul
    ((continuousOn_const.div ce hn).sub continuousOn_const)

theorem runFlow_isRun (p : RunState) (hc : ContinuousOn s (Icc a g))
    (hs : ∀ u ∈ Icc a g, IsControl C u (s u)) :
    IsRun C a g s (fun u => (runFlow a s p u).h)
      (fun u => (runFlow a s p u).X) (fun u => (runFlow a s p u).F) := by
  have hd (u) (hu : u ∈ Icc a g) := hasDerivWithinAt_runHeight p.h hc hs hu
  have ch : ContinuousOn (runHeight a s p.h) (Icc a g) :=
    fun u hu => (hd u hu).continuousWithinAt
  have cv := continuousOn_runSpeed ch hc hs
  have cX := cv.mul (Real.continuous_sin.comp_continuousOn (continuousOn_id.add hc.arcsin))
  exact ⟨hc, hs, fun u hu => ⟨hd u hu, (hasDerivWithinAt_integral_Icc cX hu).const_add p.X,
    (hasDerivWithinAt_integral_Icc cv hu).const_add p.F⟩⟩

namespace IsRun

variable (R : IsRun C a g s h X F)

include R

theorem height_eq (hx : x ∈ Icc a g) : h x = runHeight a s (h a) x := by
  let I := fun z => ∫ u in a..z, 1 / s u
  let f := fun z => h z * exp (I z)
  have hd (z) (hz : z ∈ Icc a g) : HasDerivWithinAt f 0 (Icc a g) z := by
    have hi := hasDerivWithinAt_integral_Icc (continuousOn_reciprocal R.continuous R.control) hz
    refine ((R.flow z hz).height.mul hi.exp).congr_deriv ?_
    ring
  have hf : ContinuousOn f (Icc a g) := fun z hz => (hd z hz).continuousWithinAt
  have he := constant_of_has_deriv_right_zero hf (fun z hz =>
    (hd z (mem_Icc_of_Ico hz)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hz)) x hx
  rw [runHeight, exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne']
  simpa [f, I] using he

theorem height_pos (hh : 0 < h a) (x : ℝ) (hx : x ∈ Icc a g) : 0 < h x := by
  rw [R.height_eq hx]
  exact runHeight_pos hh a s x

theorem continuous_speed : ContinuousOn (fun u => runSpeed (h u) (s u)) (Icc a g) :=
  continuousOn_runSpeed (fun u hu => (R.flow u hu).height.continuousWithinAt)
    R.continuous R.control

theorem continuous_horizontal_velocity :
    ContinuousOn (fun u => runSpeed (h u) (s u) * sin (u + arcsin (s u))) (Icc a g) :=
  R.continuous_speed.mul
    (Real.continuous_sin.comp_continuousOn (continuousOn_id.add R.continuous.arcsin))

theorem displacements (hx : x ∈ Icc a g) (hy : y ∈ Icc a g) (hxy : x ≤ y) :
    X y - X x = (∫ u in x..y, runSpeed (h u) (s u) * sin (u + arcsin (s u))) ∧
    F y - F x = (∫ u in x..y, runSpeed (h u) (s u)) := by
  have hI : Icc x y ⊆ Icc a g := Icc_subset_Icc hx.1 hy.2
  have integrate {f v : ℝ → ℝ} (hc : ContinuousOn v (Icc a g))
      (hd : ∀ u ∈ Icc a g, HasDerivWithinAt f (v u) (Icc a g) u) :
      f y - f x = ∫ u in x..y, v u := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (fun u hu => ((hd u (hI hu)).mono hI).continuousWithinAt) ?_
      ((hc.mono hI).intervalIntegrable_of_Icc hxy)).symm
    intro u hu
    exact ((hd u (hI (mem_Icc_of_Ioo hu))).mono hI).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  exact ⟨integrate R.continuous_horizontal_velocity (fun u hu => (R.flow u hu).horizontal),
    integrate R.continuous_speed (fun u hu => (R.flow u hu).label)⟩

theorem eq_runFlow (hx : x ∈ Icc a g) :
    (⟨h x, X x, F x⟩ : RunState) = runFlow a s ⟨h a, X a, F a⟩ x := by
  obtain ⟨hX, hF⟩ := R.displacements (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  have hI : uIcc a x ⊆ Icc a g := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc le_rfl hx.2
  refine RunState.ext (R.height_eq hx) ?_ ?_
  · refine (sub_eq_iff_eq_add'.mp hX).trans
      (congrArg (X a + ·) (intervalIntegral.integral_congr ?_))
    intro u hu
    simp only [R.height_eq (hI hu)]
  · refine (sub_eq_iff_eq_add'.mp hF).trans
      (congrArg (F a + ·) (intervalIntegral.integral_congr ?_))
    intro u hu
    simp only [R.height_eq (hI hu)]

end IsRun

end

end DelaunayChains.LimitFigure
