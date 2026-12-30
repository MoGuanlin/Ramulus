import DelaunayChains.LabelExtension.CentralFan
import DelaunayChains.LabelExtension.RunLabelSpeed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

namespace DelaunayChains.LabelExtension

open ODEModel Real Set

variable (N : LimitFigureBounds)

local notation "J" => Icc (-N.H) N.g_star
local notation "t" => N.tFam N.C_star

def FirstTrajectory.speed (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  h s / t s * (1 / ell (t s) - 1)

structure FirstTrajectory where
  h : ℝ → ℝ
  A : ℝ → Pt
  F : ℝ → ℝ
  h_start : h (-N.H) = N.H
  A_start : A (-N.H) = Central.endpoint N
  F_start : F (-N.H) = 2 * N.H
  h_deriv : ∀ s ∈ J, HasDerivWithinAt h (-(h s / t s)) J s
  A_deriv : ∀ s ∈ J, HasDerivWithinAt A
    (FirstTrajectory.speed N h s • -tangent (s + arcsin (t s))) J s
  F_deriv : ∀ s ∈ J, HasDerivWithinAt F (FirstTrajectory.speed N h s) J s

namespace FirstTrajectory

theorem times : -N.H < N.g_star ∧ N.g_star - -N.H < 456 / 1000 := by
  have hg : |N.g_star - g0_center| ≤ 1 / 10 ^ 6 := N.hrootA.2.1.1
  rw [abs_le, g0_center] at hg
  exact ⟨by linarith only [N.hH_bounds.1, hg.1], by linarith only [N.hH_bounds.2, hg.2]⟩

theorem subset_anchor : J ⊆ J_anchor N.H :=
  Icc_subset_Icc le_rfl (by linarith only [(abs_le.mp N.hrootA.2.1.1).2])

theorem profile_deriv (s : ℝ) (hs : s ∈ J) :
    HasDerivWithinAt t (odeRHS N.C_star s (t s)) J s :=
  (N.hrootA.2.2.1.1 s (subset_anchor N hs)).2.2.2.mono (subset_anchor N)

theorem profile_mem {s : ℝ} (hs : s ∈ J) : t s ∈ Ioo (0 : ℝ) 1 := by
  have ht := N.hrootA.2.2.1.1 s (subset_anchor N hs)
  exact ⟨ht.1, ht.2.1⟩

theorem ell_pos {s : ℝ} (hs : s ∈ J) : 0 < ell (t s) := by
  obtain ⟨hl, hu⟩ := profile_mem N hs
  exact sqrt_pos.mpr (sub_pos.mpr ((sq_lt_one_iff₀ hl.le).mpr hu))

private theorem primitive_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f J) {s : ℝ} (hs : s ∈ J) :
    HasDerivWithinAt (fun u => ∫ x in (-N.H)..u, f x) (f s) J s := by
  have : Fact (s ∈ J) := ⟨hs⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)

def flowHeight (s : ℝ) : ℝ := N.H * exp (-(∫ x in (-N.H)..s, 1 / t x))

theorem flowHeight_pos (s : ℝ) : 0 < flowHeight N s := mul_pos N.hH_root.1 (exp_pos _)

theorem flowHeight_deriv (s : ℝ) (hs : s ∈ J) :
    HasDerivWithinAt (flowHeight N) (-(flowHeight N s / t s)) J s := by
  have hc : ContinuousOn (fun x => 1 / t x) J :=
    continuousOn_const.div (HasDerivWithinAt.continuousOn (profile_deriv N))
      fun _ hx => (profile_mem N hx).1.ne'
  refine (((primitive_deriv N hc hs).fun_neg.exp).const_mul N.H).congr_deriv ?_
  rw [flowHeight, mul_neg, mul_neg, ← mul_assoc, mul_one_div]

private theorem continuousOn_speed : ContinuousOn (speed N (flowHeight N)) J := by
  have ht : ContinuousOn t J := HasDerivWithinAt.continuousOn (profile_deriv N)
  have hc : ContinuousOn (fun x => ell (t x)) J :=
    (continuousOn_const.sub (ht.pow 2)).sqrt
  have hh := HasDerivWithinAt.continuousOn (flowHeight_deriv N)
  exact (hh.div ht (fun _ hx => (profile_mem N hx).1.ne')).mul
    ((continuousOn_const.div hc (fun _ hx => (ell_pos N hx).ne')).sub continuousOn_const)

def canonical : FirstTrajectory N where
  h := flowHeight N
  A s := Central.endpoint N + ∫ x in (-N.H)..s,
    speed N (flowHeight N) x • -tangent (x + arcsin (t x))
  F s := 2 * N.H + ∫ x in (-N.H)..s, speed N (flowHeight N) x
  h_start := by simp [flowHeight]
  A_start := by simp
  F_start := by simp
  h_deriv := flowHeight_deriv N
  A_deriv s hs := by
    have ht : ContinuousOn t J := HasDerivWithinAt.continuousOn (profile_deriv N)
    have hd : Continuous tangent :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tangent x).continuousAt
    have ha := hd.comp_continuousOn (continuousOn_id.add ht.arcsin)
    exact (primitive_deriv N ((continuousOn_speed N).smul ha.neg) hs).const_add _
  F_deriv s hs := (primitive_deriv N (continuousOn_speed N) hs).const_add _

variable {N} (M : FirstTrajectory N) {s : ℝ}

theorem h_eq (hs : s ∈ J) : M.h s = flowHeight N s := by
  have hd (x : ℝ) (hx : x ∈ J) :
      HasDerivWithinAt (fun u => M.h u / flowHeight N u) 0 J x := by
    refine ((M.h_deriv x hx).fun_div (flowHeight_deriv N x hx)
      (flowHeight_pos N x).ne').congr_deriv ?_
    ring
  have he := constant_of_has_deriv_right_zero (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) s hs
  rw [M.h_start, show flowHeight N (-N.H) = N.H from (canonical N).h_start,
    div_self N.hH_root.1.ne'] at he
  exact (div_eq_one_iff_eq (flowHeight_pos N s).ne').mp he

theorem h_pos (hs : s ∈ J) : 0 < M.h s := M.h_eq hs ▸ flowHeight_pos N s

theorem unique (V : FirstTrajectory N) :
    EqOn M.h V.h J ∧ EqOn M.A V.A J ∧ EqOn M.F V.F J := by
  have hh : EqOn M.h V.h J := fun _ hs => (M.h_eq hs).trans (V.h_eq hs).symm
  have hv : EqOn (speed N M.h) (speed N V.h) J := by
    intro x hx
    rw [speed, speed, hh hx]
  have hu := uniqueDiffOn_Icc (times N).1
  refine ⟨hh, fun s hs => eq_of_derivWithin_eq
    (fun x hx => (M.A_deriv x hx).differentiableWithinAt)
    (fun x hx => (V.A_deriv x hx).differentiableWithinAt) ?_
    (M.A_start.trans V.A_start.symm) s hs, fun s hs => eq_of_derivWithin_eq
    (fun x hx => (M.F_deriv x hx).differentiableWithinAt)
    (fun x hx => (V.F_deriv x hx).differentiableWithinAt) ?_
    (M.F_start.trans V.F_start.symm) s hs⟩
  · intro x hx
    have hm := Ico_subset_Icc_self hx
    rw [(M.A_deriv x hm).derivWithin (hu x hm), (V.A_deriv x hm).derivWithin (hu x hm), hv hm]
  · intro x hx
    have hm := Ico_subset_Icc_self hx
    rw [(M.F_deriv x hm).derivWithin (hu x hm), (V.F_deriv x hm).derivWithin (hu x hm), hv hm]

end FirstTrajectory
end DelaunayChains.LabelExtension
