module

public import DelaunayDirect.WeakPrice.Equivalence.OppositeSign
public import DelaunayDirect.WeakPrice.Equivalence.TraceMarks
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set Filter
open scoped Topology

variable {f : ℝ → ℝ → ℝ → ℝ} {P V k a r s σ τ e b : ℝ}

namespace TerminalRefinement

def ReadingKSecantBound (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1,
    ∀ k' ∈ Icc (-1 : ℝ) 1, slope (fun l => f t l z) k k' ∈ Icc (0 : ℝ) 1

theorem ReadingKSecantBound.nonneg (hf : ReadingKSecantBound f) : ReadingKSecantNonneg f :=
  fun t ht z hz u hu v hv => (hf t ht z hz u hu v hv).1

theorem ReadingKSecantBound.sub_mem (hf : ReadingKSecantBound f) {t z u v : ℝ}
    (ht : t ∈ Ioo 0 1) (hz : z ∈ Icc 0 1) (hu : u ∈ Icc (-1) 1) (hv : v ∈ Icc (-1) 1)
    (huv : u ≤ v) : f t v z - f t u z ∈ Icc 0 (v - u) := by
  have h := mul_le_mul_of_nonneg_left (hf t ht z hz u hu v hv).2 (sub_nonneg.mpr huv)
  rw [← smul_eq_mul, sub_smul_slope, vsub_eq_sub, mul_one] at h
  exact ⟨sub_nonneg.mpr (hf.nonneg.monotoneOn ht hz hu hv huv), h⟩

end TerminalRefinement

namespace SaturatedPrice

open TerminalRefinement

structure WeakReading (P : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop where
  price : P ∈ Icc (1 : ℝ) 2
  regular : ReadingLocallyLipschitz f
  endpoints : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, f t k 0 = 0 ∧ f t k 1 = k
  reversal : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
    f t k z = k + f t (-k) (1 - z)
  kSecants : ReadingKSecantBound f
  zSecants : ReadingZSecantBound P f
  angular : AngularDerivNonnegAE f
  squared : ReadingSquaredBoundAE P f

namespace WeakReading

open MeasureTheory

variable (h : WeakReading P f)
include h

theorem readingLaws : ReadingLaws f :=
  .of_angularDeriv_nonneg_ae h.regular h.angular h.endpoints h.reversal

theorem polygonComparison : PolygonComparison P (readSide f) :=
  h.regular.polygonComparison h.squared h.price.1 h.kSecants.nonneg h.reversal

end WeakReading

def weakPrices : Set ℝ := {P | ∃ f, WeakReading P f}

end SaturatedPrice

end DelaunayDirect
