module

public import DelaunayDirect.UpperDirect.TerminalUnitArguments
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set MeasureTheory
open scoped NNReal

variable {f : ℝ → ℝ → ℝ → ℝ} {a : ℝ × ℝ × ℝ} {P ε ω : ℝ}

def readingMap (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  f a.1 a.2.1 a.2.2

def readingDerivT (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun t => f t a.2.1 a.2.2) a.1

def readingDerivK (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun k => f a.1 k a.2.2) a.2.1

def readingDerivZ (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  deriv (f a.1 a.2.1) a.2.2

theorem fderiv_readingMap_apply (hf : DifferentiableAt ℝ (readingMap f) a) (u v w : ℝ) :
    fderiv ℝ (readingMap f) a (u, v, w) =
      u * readingDerivT f a + v * readingDerivK f a + w * readingDerivZ f a := by
  have hd := hf.hasFDerivAt
  have ht : readingDerivT f a = fderiv ℝ (readingMap f) a (1, 0, 0) :=
    (hd.comp_hasDerivAt_of_eq a.1 ((hasDerivAt_id' a.1).prodMk
      (hasDerivAt_const a.1 a.2)) rfl).deriv
  have hk : readingDerivK f a = fderiv ℝ (readingMap f) a (0, 1, 0) :=
    (hd.comp_hasDerivAt_of_eq a.2.1 ((hasDerivAt_const a.2.1 a.1).prodMk
      ((hasDerivAt_id' a.2.1).prodMk (hasDerivAt_const a.2.1 a.2.2))) rfl).deriv
  have hz : readingDerivZ f a = fderiv ℝ (readingMap f) a (0, 0, 1) :=
    (hd.comp_hasDerivAt_of_eq a.2.2 ((hasDerivAt_const a.2.2 a.1).prodMk
      ((hasDerivAt_const a.2.2 a.2.1).prodMk (hasDerivAt_id' a.2.2))) rfl).deriv
  have he : (u, v, w) = u • ((1, 0, 0) : ℝ × ℝ × ℝ) +
      v • ((0, 1, 0) : ℝ × ℝ × ℝ) + w • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  rw [he, map_add, map_add, map_smul, map_smul, map_smul, ht, hk, hz]
  rfl

def readingRadius (a : ℝ × ℝ × ℝ) : ℝ := sin (readingAngle a.1) * a.2.2

def readingAngularRate (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ × ℝ × ℝ) (ω : ℝ) : ℝ :=
  a.1 * (1 - a.1) * readingDerivT f a +
    cos (readingAngle a.1) *
      (readingMap f a - a.2.1 * readingDerivK f a - a.2.2 * readingDerivZ f a) +
    ω * readingDerivK f a

theorem readingAngularRate_le (hk : 0 ≤ readingDerivK f a) (hω : ω ≤ 1) :
    readingAngularRate f a ω ≤ readingAngularRate f a 1 :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right hω hk)

def ReadingDirectionBound (P ε : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ × ℝ × ℝ) : Prop :=
  ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → 0 ≤ v →
    u * (readingRadius a * readingDerivZ f a) + v * readingAngularRate f a 1 ≤
      P * readingRadius a + ε

theorem ReadingDirectionBound.of_label_rate (h : ReadingDirectionBound P ε f a)
    (hk : 0 ≤ readingDerivK f a) (hω : ω ≤ 1) {u v : ℝ}
    (hu : u ^ 2 + v ^ 2 = 1) (hv : 0 ≤ v) :
    u * (readingRadius a * readingDerivZ f a) + v * readingAngularRate f a ω ≤
      P * readingRadius a + ε :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left (readingAngularRate_le hk hω) hv)).trans
    (h u v hu hv)

namespace UnitTransit

variable {α ψ b c γ t : ℝ} (p : UnitTransit α ψ)

def field (f : ℝ → ℝ → ℝ → ℝ) (b c γ t : ℝ) : ℝ :=
  unitField f (unitLabel α ψ b c) γ (p.angle t) (p.radius t)

theorem field_eq (f : ℝ → ℝ → ℝ → ℝ) (b c γ t : ℝ) :
    p.field f b c γ t = sin (p.angle t) * readingMap f (p.arguments b c γ t) := rfl

@[simp] theorem field_zero (f : ℝ → ℝ → ℝ → ℝ) (b c γ : ℝ) :
    p.field f b c γ 0 = unitField f (unitLabel α ψ b c) γ α ‖p.X‖ := by
  rw [field, angle_zero, radius, point_zero]

@[simp] theorem field_one (f : ℝ → ℝ → ℝ → ℝ) (b c γ : ℝ) :
    p.field f b c γ 1 = unitField f (unitLabel α ψ b c) γ ψ ‖p.Y‖ := by
  rw [field, angle_one, radius, point_one]

theorem readingAngle_arguments (ht : t ∈ Icc 0 1) (b c γ : ℝ) :
    readingAngle (p.arguments b c γ t).1 = p.angle t :=
  readingAngle_readingParam (Ioo_subset_Icc_self (p.angle_mem ht))

theorem readingRadius_arguments (ht : t ∈ Icc 0 1) (b c γ : ℝ) :
    readingRadius (p.arguments b c γ t) = p.radius t := by
  rw [readingRadius, p.readingAngle_arguments ht]
  exact mul_div_cancel₀ _ (p.sin_angle_pos ht).ne'

private theorem lipschitzOnWith_mul {g r : ℝ → ℝ} {K L : ℝ≥0}
    (hg : LipschitzOnWith K g (Icc 0 1)) (hr : LipschitzOnWith L r (Icc 0 1)) :
    ∃ M, LipschitzOnWith M (fun t => g t * r t) (Icc 0 1) := by
  have h := hg.prodMk hr
  have hm : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1 * q.2) := contDiff_fst.mul contDiff_snd
  obtain ⟨M, hM⟩ := hm.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn h.continuousOn)
  exact ⟨_, hM.comp h (mapsTo_image _ _)⟩

theorem lipschitzOnWith_field (hl : UnitLabelBounds α ψ b c) (hγ : γ ∈ Ioo 0 1)
    (hf : LocallyLipschitzOn (p.arguments b c γ '' Icc 0 1) (readingMap f)) :
    ∃ K, LipschitzOnWith K (p.field f b c γ) (Icc 0 1) := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_of_compact (p.compact_arguments hl hγ).1
  rw [funext (p.field_eq f b c γ)]
  exact lipschitzOnWith_mul (lipschitzWith_sin.comp_lipschitzOnWith p.lipschitzOnWith_angle)
    (hK.comp (p.lipschitzOnWith_arguments hl hγ.1.le) (mapsTo_image _ _))

def fieldRate (f : ℝ → ℝ → ℝ → ℝ) (b c γ t : ℝ) : ℝ :=
  let a := p.arguments b c γ t
  let ω := γ * deriv (unitLabel α ψ b c) (p.angle t)
  deriv p.radius t * readingDerivZ f a + deriv p.angle t * readingAngularRate f a ω

theorem hasDerivAt_field (ht : t ∈ Icc 0 1)
    (ha : HasDerivAt (p.arguments b c γ) (p.argumentVelocity b c γ t) t)
    (hf : DifferentiableAt ℝ (readingMap f) (p.arguments b c γ t)) :
    HasDerivAt (p.field f b c γ) (p.fieldRate f b c γ t) t := by
  have hs := (p.hasDerivAt_angle ht).differentiableAt.hasDerivAt.sin
  have hd := hf.hasFDerivAt.comp_hasDerivAt t ha
  rw [funext (p.field_eq f b c γ)]
  refine (hs.fun_mul hd).congr_deriv ?_
  rw [Function.comp_apply, ← smul_eq_mul (sin (p.angle t)), ← map_smul,
    p.sin_smul_argumentVelocity ht, map_add, map_smul, map_smul,
    fderiv_readingMap_apply hf, fderiv_readingMap_apply hf, smul_eq_mul, smul_eq_mul]
  dsimp only [fieldRate, readingAngularRate]
  rw [p.readingAngle_arguments ht]
  ring

theorem ae_hasDerivAt_field
    (hf : ∀ a ∈ p.arguments b c γ '' Icc 0 1, DifferentiableAt ℝ (readingMap f) a) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), |deriv (unitLabel α ψ b c) (p.angle t)| ≤ 1 ∧
      HasDerivAt (p.field f b c γ) (p.fieldRate f b c γ t) t := by
  filter_upwards [p.ae_hasDerivAt_arguments b c, ae_restrict_mem measurableSet_Icc] with t ha ht
  exact ⟨ha.1, p.hasDerivAt_field ht (ha.2 γ) (hf _ (mem_image_of_mem _ ht))⟩

theorem fieldRate_le (ht : t ∈ Icc 0 1) (hγ : γ ∈ Icc 0 1)
    (hg : |deriv (unitLabel α ψ b c) (p.angle t)| ≤ 1)
    (hk : 0 ≤ readingDerivK f (p.arguments b c γ t))
    (hd : ReadingDirectionBound P ε f (p.arguments b c γ t)) :
    p.fieldRate f b c γ t ≤ dist p.Y p.X * (P + ε / p.radius t) := by
  have hω : γ * deriv (unitLabel α ψ b c) (p.angle t) ≤ 1 :=
    (mul_le_of_le_one_right hγ.1 (le_trans (le_abs_self _) hg)).trans hγ.2
  apply p.polar_dot_le ht
  intro u v hu hv
  have h := hd.of_label_rate hk hω hu hv
  rwa [p.readingRadius_arguments ht] at h

theorem ae_deriv_field_le (hγ : γ ∈ Icc 0 1)
    (hf : ∀ a ∈ p.arguments b c γ '' Icc 0 1, DifferentiableAt ℝ (readingMap f) a)
    (hk : ∀ a ∈ p.arguments b c γ '' Icc 0 1, 0 ≤ readingDerivK f a)
    (hd : ∀ a ∈ p.arguments b c γ '' Icc 0 1, ReadingDirectionBound P ε f a) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      deriv (p.field f b c γ) t ≤ dist p.Y p.X * (P + ε / p.radius t) := by
  filter_upwards [p.ae_hasDerivAt_field hf, ae_restrict_mem measurableSet_Icc] with t h ht
  have ha := mem_image_of_mem (p.arguments b c γ) ht
  rw [h.2.deriv]
  exact p.fieldRate_le ht hγ h.1 (hk _ ha) (hd _ ha)

end UnitTransit

end DelaunayDirect.TerminalRefinement
