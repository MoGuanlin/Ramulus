module

public import DelaunayDirect.UpperDirect.TerminalUnitField
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set MeasureTheory Filter
open scoped Topology

variable {P ε m : ℝ} {f h : ℝ → ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)}

structure ReadingApproximationOn (P ε : ℝ) (f h : ℝ → ℝ → ℝ → ℝ)
    (K : Set (ℝ × ℝ × ℝ)) : Prop where
  close : ∀ a ∈ K, |readingMap h a - readingMap f a| ≤ ε
  locallyLipschitz : LocallyLipschitzOn K (readingMap h)
  differentiable : ∀ a ∈ K, DifferentiableAt ℝ (readingMap h) a
  nonnegK : ∀ a ∈ K, 0 ≤ readingDerivK h a
  direction : ∀ a ∈ K, ReadingDirectionBound P ε h a

def HasReadingApproximants (P : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ K : Set (ℝ × ℝ × ℝ), IsCompact K → K ⊆ Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1 →
    ∀ ε > 0, ∃ h, ReadingApproximationOn P ε f h K

namespace UnitTransit

variable {α ψ b c γ s t : ℝ} (p : UnitTransit α ψ)

theorem field_sub_le_of_ae_deriv_le {F : ℝ → ℝ}
    (hF : ∃ L, LipschitzOnWith L F (Icc 0 1))
    (hd : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      deriv F u ≤ dist p.Y p.X * (P + ε / p.radius u))
    (hε : 0 ≤ ε) (hm : 0 < m) (hr : ∀ u ∈ Icc 0 1, m ≤ p.radius u)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    F t - F s ≤ (t - s) * (dist p.Y p.X * (P + ε / m)) := by
  obtain ⟨L, hL⟩ := hF
  have hI : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
  have hac : AbsolutelyContinuousOnInterval F s t := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := L)
    rw [uIcc_of_le hst]
    exact hL.mono hI
  have hbound : ∀ᵐ u ∂volume.restrict (Icc s t),
      deriv F u ≤ dist p.Y p.X * (P + ε / m) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI hd,
      ae_restrict_mem measurableSet_Icc] with u hu hu'
    exact hu.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_left hε hm (hr u (hI hu')))) dist_nonneg)
  rw [← hac.integral_deriv_eq_sub]
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_ae_restrict hst hac.intervalIntegrable_deriv
      (intervalIntegrable_const (c := dist p.Y p.X * (P + ε / m))) hbound

theorem field_increment_le (hl : UnitLabelBounds α ψ b c) (hγ : γ ∈ Ioo 0 1)
    (hloc : LocallyLipschitzOn (p.arguments b c γ '' Icc 0 1) (readingMap h))
    (hh : ∀ a ∈ p.arguments b c γ '' Icc 0 1, DifferentiableAt ℝ (readingMap h) a)
    (hk : ∀ a ∈ p.arguments b c γ '' Icc 0 1, 0 ≤ readingDerivK h a)
    (hd : ∀ a ∈ p.arguments b c γ '' Icc 0 1, ReadingDirectionBound P ε h a)
    (hε : 0 ≤ ε) (hm : 0 < m) (hr : ∀ u ∈ Icc 0 1, m ≤ p.radius u) :
    p.field h b c γ 1 - p.field h b c γ 0 ≤ dist p.Y p.X * (P + ε / m) := by
  simpa only [sub_zero, one_mul] using p.field_sub_le_of_ae_deriv_le
    (p.lipschitzOnWith_field hl hγ hloc) (p.ae_deriv_field_le (Ioo_subset_Icc_self hγ) hh hk hd)
    hε hm hr le_rfl zero_le_one le_rfl

theorem abs_field_sub_le
    (hc : ∀ a ∈ p.arguments b c γ '' Icc 0 1, |readingMap h a - readingMap f a| ≤ ε)
    (ht : t ∈ Icc 0 1) :
    |p.field h b c γ t - p.field f b c γ t| ≤ ε := by
  rw [field_eq, field_eq, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans
    (hc _ (mem_image_of_mem _ ht))

theorem abs_field_increment_sub_le
    (hc : ∀ a ∈ p.arguments b c γ '' Icc 0 1, |readingMap h a - readingMap f a| ≤ ε) :
    |(p.field h b c γ 1 - p.field h b c γ 0) -
      (p.field f b c γ 1 - p.field f b c γ 0)| ≤ 2 * ε := by
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (p.abs_field_sub_le hc (right_mem_Icc.mpr zero_le_one))
    (p.abs_field_sub_le hc (left_mem_Icc.mpr zero_le_one)))

theorem field_increment_le_of_approximation (hl : UnitLabelBounds α ψ b c) (hγ : γ ∈ Ioo 0 1)
    (ha : ReadingApproximationOn P ε f h (p.arguments b c γ '' Icc 0 1))
    (hε : 0 ≤ ε) (hm : 0 < m) (hr : ∀ u ∈ Icc 0 1, m ≤ p.radius u) :
    p.field f b c γ 1 - p.field f b c γ 0 ≤ dist p.Y p.X * (P + ε / m) + 2 * ε := by
  have he := (abs_sub_le_iff.mp (p.abs_field_increment_sub_le ha.close)).2
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add
    (p.field_increment_le hl hγ ha.locallyLipschitz ha.differentiable ha.nonnegK ha.direction
      hε hm hr) le_rfl)

theorem field_increment_le_of_approximants (hl : UnitLabelBounds α ψ b c) (hγ : γ ∈ Ioo 0 1)
    (ha : HasReadingApproximants P f) :
    p.field f b c γ 1 - p.field f b c γ 0 ≤ P * dist p.Y p.X := by
  obtain ⟨m, hm, hr⟩ := p.exists_pos_le_radius
  obtain ⟨hK, hbox⟩ := p.compact_arguments hl hγ
  have hzero : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun ε => dist p.Y p.X * (P + ε / m) + 2 * ε)
      (𝓝[>] 0) (𝓝 (P * dist p.Y p.X)) := by
    simpa only [zero_div, add_zero, mul_zero, mul_comm (dist p.Y p.X) P] using
      (((hzero.div_const m).const_add P).const_mul (dist p.Y p.X)).add (hzero.const_mul 2)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  obtain ⟨h, hh⟩ := ha _ hK hbox ε hε
  exact p.field_increment_le_of_approximation hl hγ hh (le_of_lt hε) hm hr

end UnitTransit

theorem HasReadingApproximants.unitTransitComparison (ha : HasReadingApproximants P f) :
    UnitTransitComparison P f := by
  intro α ψ b c hl γ x y hγ hx hy
  have h := (hl.transit hx hy).field_increment_le_of_approximants hl hγ ha
  rw [UnitTransit.field_one, UnitTransit.field_zero] at h
  exact h

theorem HasReadingApproximants.triangleComparison (ha : HasReadingApproximants P f)
    (hf : ReadingLocallyLipschitz f) : TriangleComparison P (readSide f) :=
  hf.triangleComparison_iff_unitTransit.mpr ha.unitTransitComparison

end DelaunayDirect.TerminalRefinement
