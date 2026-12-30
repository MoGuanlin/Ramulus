module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace DelaunayDirect.SignChanges

open Real Set

noncomputable section

def exitR (A f y : ℝ) := π - y - (A - f)
def exitJ (A f : ℝ) := (1 - cos A) / (1 + cos f)
def exitJ' (A f j : ℝ) := (sin A + sin f * j ^ 2) / (1 + cos f)
def kappa (A f j : ℝ) := sin A * cos f * j - cos A * sin f
def ell (A f j : ℝ) := sin A * sin f * (1 - j)

def coord (m d q : ℝ) := m + q * d

theorem coord_deriv (m d q : ℝ) : HasDerivAt (coord m d) d q := by
  simpa only [one_mul] using! ((hasDerivAt_id' q).mul_const d).const_add m

theorem coord_mapsTo {m x : ℝ} {J : Set ℝ} (hJ : Convex ℝ J)
    (hm : m ∈ J) (hx : x ∈ J) : MapsTo (coord m (x - m)) (Icc 0 1) J := by
  intro q hq
  rw [show coord m (x - m) q = (1 - q) • m + q • x by simp only [coord, smul_eq_mul]; ring]
  exact hJ hm hx (sub_nonneg.mpr hq.2) hq.1 (by ring)

structure ExitSegment (a b : ℝ) where
  A₀ : ℝ
  y₀ : ℝ
  f : ℝ → ℝ
  G : ℝ → ℝ
  g : ℝ → ℝ
  gg : ℝ → ℝ
  hs : ∀ q ∈ Icc (0 : ℝ) 1, sin (coord A₀ a q) ≠ 0
  hc : ∀ q ∈ Icc (0 : ℝ) 1, 1 + cos (f q) ≠ 0
  df : ∀ q ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f
    (exitJ (coord A₀ a q) (f q) * a) (Icc 0 1) q
  dG : ∀ q ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G (g q * b) (Icc 0 1) q
  cg : ContinuousOn g (Icc 0 1)

namespace ExitSegment

variable {a b : ℝ} (S : ExitSegment a b)

def A := coord S.A₀ a
def y := coord S.y₀ b
def j (q : ℝ) := exitJ (S.A q) (S.f q)
def jp (q : ℝ) := exitJ' (S.A q) (S.f q) (S.j q)
def r (q : ℝ) := exitR (S.A q) (S.f q) (S.y q)

theorem dj {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt S.j (S.jp q * a) (Icc 0 1) q := by
  have h := (coord_deriv S.A₀ a q).hasDerivWithinAt (s := Icc 0 1)
  refine ((h.cos.const_sub 1).div ((S.df q hq).cos.const_add 1) (S.hc q hq)).congr_deriv ?_
  unfold jp j A exitJ' exitJ
  have := S.hc q hq
  field_simp
  ring

theorem dr {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt S.r (-(1 - S.j q) * a - b) (Icc 0 1) q := by
  have hA : HasDerivWithinAt S.A a (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hy : HasDerivWithinAt S.y b (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  refine ((hy.const_sub π).sub (hA.sub (S.df q hq))).congr_deriv ?_
  unfold j A
  ring

theorem cA : ContinuousOn S.A (Icc 0 1) := by unfold A coord; fun_prop
theorem cy : ContinuousOn S.y (Icc 0 1) := by unfold y coord; fun_prop
theorem cf : ContinuousOn S.f (Icc 0 1) := HasDerivWithinAt.continuousOn S.df
theorem cG : ContinuousOn S.G (Icc 0 1) := HasDerivWithinAt.continuousOn S.dG
theorem cj : ContinuousOn S.j (Icc 0 1) := HasDerivWithinAt.continuousOn fun _ => S.dj

attribute [local fun_prop] cA cf cj in
theorem cjp : ContinuousOn S.jp (Icc 0 1) := by
  unfold jp exitJ'
  exact ContinuousOn.div (by fun_prop) (by fun_prop) S.hc

end ExitSegment

end

end DelaunayDirect.SignChanges
