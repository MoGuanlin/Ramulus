module

public import DelaunayDirect.UpperDirect.TerminalReadingAverage
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set Metric MeasureTheory Filter
open scoped NNReal Topology

theorem exists_uniform_sub_le_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {T : Set F} {Φ : E × F → ℝ}
    (hS : IsCompact S) (hT : IsCompact T) (hΦ : ∀ p ∈ S ×ˢ T, ContDiffAt ℝ 1 Φ p) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ S, ∀ b ∈ S, ∀ q ∈ T, |Φ (a, q) - Φ (b, q)| ≤ C * dist a b := by
  have hl : LocallyLipschitzOn (S ×ˢ T) Φ := by
    intro p hp
    obtain ⟨M, U, hu, hm⟩ := (hΦ p hp).exists_lipschitzOnWith
    exact ⟨M, U, mem_nhdsWithin_of_mem_nhds hu, hm⟩
  obtain ⟨C, hc⟩ := hl.exists_lipschitzOnWith_of_compact (hS.prod hT)
  refine ⟨C, C.coe_nonneg, fun a ha b hb q hq => ?_⟩
  simpa only [Real.dist_eq, dist_prod_same_right] using
    hc.dist_le_mul (a, q) ⟨ha, hq⟩ (b, q) ⟨hb, hq⟩

theorem contDiffAt_readingAngle {t : ℝ} (ht : t < 1) : ContDiffAt ℝ 1 readingAngle t := by
  have h : ContDiffAt ℝ 1 (fun s : ℝ => 2 * arctan (s / (1 - s))) t :=
    contDiffAt_const.mul (contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id)
      (sub_pos.mpr ht).ne').arctan
  exact h.congr_of_eventuallyEq ((gt_mem_nhds ht).mono fun _ hs => readingAngle_of_lt_one hs)

def readingDirectionForm (P : ℝ) (a : ℝ × ℝ × ℝ) (d : ℝ × ℝ) (y : ℝ)
    (w : ℝ × ℝ × ℝ) : ℝ :=
  d.2 * cos (readingAngle a.1) * y +
    d.2 * (a.1 * (1 - a.1)) * w.1 +
    d.2 * (1 - cos (readingAngle a.1) * a.2.1) * w.2.1 +
    (d.1 * readingRadius a - d.2 * cos (readingAngle a.1) * a.2.2) * w.2.2 -
    P * readingRadius a

def readingDirectionError (P u v : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (a b : ℝ × ℝ × ℝ) : ℝ :=
  readingDirectionForm P a (u, v) (readingMap g b)
    (readingDerivT g b, readingDerivK g b, readingDerivZ g b)

variable {f g : ℝ → ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {δ r P ε : ℝ} {L : ℝ≥0}
  {μ : Measure (ℝ × ℝ × ℝ)} {a : ℝ × ℝ × ℝ}

theorem readingDirectionError_self (P u v : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (a : ℝ × ℝ × ℝ) :
    readingDirectionError P u v g a a =
      u * (readingRadius a * readingDerivZ g a) + v * readingAngularRate g a 1 -
        P * readingRadius a := by
  unfold readingDirectionError readingDirectionForm readingAngularRate
  ring

theorem readingDirectionBound_iff_error_le :
    ReadingDirectionBound P ε g a ↔
      ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → 0 ≤ v → readingDirectionError P u v g a a ≤ ε := by
  simp only [ReadingDirectionBound, readingDirectionError_self, sub_le_iff_le_add']

theorem ReadingDirectionBound.mono {η : ℝ} (h : ReadingDirectionBound P ε g a) (he : ε ≤ η) :
    ReadingDirectionBound P η g a :=
  fun u v huv hv => (h u v huv hv).trans (add_le_add le_rfl he)

private theorem contDiffAt_directionForm (P : ℝ)
    (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ × ℝ)) (hp : p.1 ∈ readingOpenBox) :
    ContDiffAt ℝ 1 (fun x => readingDirectionForm P x.1 x.2.1 x.2.2.1 x.2.2.2) p := by
  have hφ := contDiffAt_readingAngle hp.1.2
  unfold readingDirectionForm readingRadius
  fun_prop

namespace ReadingExtensionOn

variable (hg : ReadingExtensionOn f g K δ L)
include hg

theorem exists_coefficient_bound (hK : IsCompact K) (P : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ cthickening δ K, ∀ b ∈ cthickening δ K,
      ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
        |readingDirectionError P u v g a b - readingDirectionError P u v g b b| ≤
          C * dist a b := by
  obtain ⟨B, _, hB⟩ := hg.exists_abs_le hK
  let I := Icc (-1 : ℝ) 1
  let J := Icc (-(L : ℝ)) L
  have ht : IsCompact ((I ×ˢ I) ×ˢ Icc (-B) B ×ˢ J ×ˢ J ×ˢ J) :=
    (isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨C, hc, h⟩ := exists_uniform_sub_le_of_contDiffAt (hK.cthickening (r := δ)) ht
    (fun p hp => contDiffAt_directionForm P p (hg.inside hp.1))
  refine ⟨C, hc, fun a ha b hb u v huv => ?_⟩
  have hu : u ∈ I := abs_le.mp ((sq_le_one_iff_abs_le_one u).mp
    ((le_add_of_nonneg_right (sq_nonneg v)).trans_eq huv))
  have hv : v ∈ I := abs_le.mp ((sq_le_one_iff_abs_le_one v).mp
    ((le_add_of_nonneg_left (sq_nonneg u)).trans_eq huv))
  obtain ⟨ht', hk, hz⟩ := hg.abs_derivs_le b
  exact h a ha b hb ((u, v), readingMap g b, readingDerivT g b, readingDerivK g b,
    readingDerivZ g b) ⟨⟨hu, hv⟩, abs_le.mp (hB b hb), abs_le.mp ht', abs_le.mp hk, abs_le.mp hz⟩

theorem exists_ae_directionError_le (hK : IsCompact K) (hs : ReadingSquaredBoundAE P f)
    (hP : 1 ≤ P) (hk : ReadingKSecantNonneg f) :
    ∃ C ≥ (0 : ℝ), ∀ r < δ, ∀ a ∈ K, ∀ᵐ h ∂volume.restrict (closedBall 0 r),
      ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → 0 ≤ v →
        readingDirectionError P u v g a (a - h) ≤ C * r := by
  obtain ⟨C, hc, he⟩ := hg.exists_coefficient_bound hK P
  refine ⟨C, hc, fun r hr a ha => ?_⟩
  filter_upwards [hg.ae_tests_sub hs hP hk ha hr, ae_restrict_mem measurableSet_closedBall]
    with h htest hh
  intro u v huv hv
  have hd : dist (a - h) a ≤ r :=
    (dist_self_sub_left a h).trans_le (mem_closedBall_zero_iff.mp hh)
  have hb := mem_cthickening_of_dist_le _ _ δ K ha (hd.trans hr.le)
  have hdiff := he a (self_subset_cthickening K ha) (a - h) hb u v huv
  rw [dist_comm] at hdiff
  have hzero := readingDirectionBound_iff_error_le.mp htest.2.2 u v huv hv
  exact (sub_le_iff_le_add.mp ((abs_le.mp hdiff).2.trans
    (mul_le_mul_of_nonneg_left hd hc))).trans (add_le_of_nonpos_right hzero)

theorem integral_directionError [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume.restrict (closedBall 0 r)) (P u v : ℝ) (a : ℝ × ℝ × ℝ) :
    Integrable (fun h => readingDirectionError P u v g a (a - h)) μ ∧
      (∫ h, readingDirectionError P u v g a (a - h) ∂μ) =
        readingDirectionError P u v (readingAverage g μ) a a := by
  obtain ⟨it, ik, iz⟩ := hg.integrable_derivs_sub (μ := μ) a
  have iy := (hg.integrable_readingMap_sub hμ a).const_mul (v * cos (readingAngle a.1))
  have iT := it.const_mul (v * (a.1 * (1 - a.1)))
  have iK := ik.const_mul (v * (1 - cos (readingAngle a.1) * a.2.1))
  have iZ := iz.const_mul (u * readingRadius a - v * cos (readingAngle a.1) * a.2.2)
  have iP := integrable_const (μ := μ) (P * readingRadius a)
  have iYT := iy.fun_add iT
  have iYTK := iYT.fun_add iK
  have iYTKZ := iYTK.fun_add iZ
  refine ⟨iYTKZ.sub' iP, ?_⟩
  obtain ⟨ht, hk, hz⟩ := hg.derivs_readingAverage hμ a
  simp only [readingDirectionError, readingDirectionForm, readingMap_readingAverage, ht, hk, hz]
  rw [integral_sub iYTKZ iP, integral_add iYTK iZ, integral_add iYT iK, integral_add iy iT]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

theorem readingDirectionBound_of_ae_error [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume.restrict (closedBall 0 r))
    (he : ∀ᵐ h ∂μ, ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → 0 ≤ v →
      readingDirectionError P u v g a (a - h) ≤ ε) :
    ReadingDirectionBound P ε (readingAverage g μ) a := by
  refine readingDirectionBound_iff_error_le.mpr fun u v huv hv => ?_
  obtain ⟨hi, h⟩ := hg.integral_directionError hμ P u v a
  have hle := integral_mono_ae hi (integrable_const ε) (he.mono fun _ h' => h' u v huv hv)
  rwa [h, integral_const, probReal_univ, one_smul] at hle

theorem exists_readingDirectionBound_readingAverage (hK : IsCompact K)
    (hs : ReadingSquaredBoundAE P f) (hP : 1 ≤ P) (hk : ReadingKSecantNonneg f) :
    ∃ C ≥ (0 : ℝ), ∀ r < δ, ∀ {μ : Measure (ℝ × ℝ × ℝ)} [IsProbabilityMeasure μ],
      μ ≪ volume.restrict (closedBall 0 r) →
        ∀ a ∈ K, ReadingDirectionBound P (C * r) (readingAverage g μ) a := by
  obtain ⟨C, hc, he⟩ := hg.exists_ae_directionError_le hK hs hP hk
  refine ⟨C, hc, fun r hr μ _ hμ a ha => ?_⟩
  exact hg.readingDirectionBound_of_ae_error hμ ((he r hr a ha).filter_mono hμ.ae_le)

theorem exists_readingApproximationOn_readingAverage (hK : IsCompact K)
    (hs : ReadingSquaredBoundAE P f) (hP : 1 ≤ P) (hk : ReadingKSecantNonneg f) :
    ∃ C > (0 : ℝ), ∀ {r ε : ℝ}, 0 < r → r < δ → C * r ≤ ε →
      ∀ {μ : Measure (ℝ × ℝ × ℝ)} [IsProbabilityMeasure μ],
        μ ≪ volume.restrict (closedBall 0 r) →
          ReadingApproximationOn P ε f (readingAverage g μ) K := by
  obtain ⟨C, hc, hd⟩ := hg.exists_readingDirectionBound_readingAverage hK hs hP hk
  have hpos := add_pos_of_nonneg_of_pos (add_nonneg L.coe_nonneg hc) zero_lt_one
  refine ⟨_, hpos, fun {r ε} hr hrδ he μ _ hμ => ?_⟩
  have hle := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le).trans he
  have hv := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) hr.le).trans hle
  have hd' := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left L.coe_nonneg) hr.le).trans hle
  exact hg.readingApproximationOn_of_direction hμ hk hrδ hv
    (fun a ha => (hd r hrδ hμ a ha).mono hd')

end ReadingExtensionOn

end DelaunayDirect.TerminalRefinement
