module

public import DelaunayDirect.WeakPrice.IntegratedErrors.Attainment
public import DelaunayDirect.WeakPrice.Equivalence.TraceLimit
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.AffineSpace.Slope

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set MeasureTheory TerminalRefinement

variable {P : ℝ} {f : ℝ → ℝ → ℝ → ℝ}

namespace WeakPrice.IntegratedErrors

variable {g : Params → ℝ} {a : Params}

theorem Secants.slope_mem {u : ℝ → ℝ} {l r lo hi x y : ℝ}
    (hs : Secants u l r lo hi) (h₀ : 0 ∈ Icc lo hi)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) : slope u x y ∈ Icc lo hi := by
  wlog hxy : x ≤ y generalizing x y
  · rw [slope_comm]
    exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hxy
  · rwa [slope_same]
  rw [slope_def_field, mem_Icc, le_div_iff₀ (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy)]
  exact hs hx hy hxy.le

theorem restrict_Q_eq_readingOpenBox : volume.restrict Q = volume.restrict readingOpenBox := by
  have h : Q =ᵐ[volume] interior Q := Icc_prod_transverseBox_ae_eq_interior 0 1
  rw [interior_Q] at h
  exact Measure.restrict_congr_set h

private theorem lineDeriv_eq_of_eqOn {u v : ℝ → ℝ} {l r x : ℝ}
    (hx : x ∈ Ioo l r) (he : EqOn u v (Ioo l r)) :
    lineDeriv u l r x = deriv v x := by
  rw [lineDeriv, ite_eq_left (mem_Ioo.mp hx)]
  exact he.deriv isOpen_Ioo hx

theorem partials_eq_of_eqOn_angularStrip (he : EqOn g (readingMap f) angularStrip)
    (ha : a ∈ readingOpenBox) :
    dt g a = readingDerivT f a ∧ dk g a = readingDerivK f a ∧ dz g a = readingDerivZ f a := by
  have hk := Ioo_subset_Icc_self ha.2.1
  have hz := Ioo_subset_Icc_self ha.2.2
  unfold dt dk dz readingDerivT readingDerivK readingDerivZ
  refine ⟨lineDeriv_eq_of_eqOn ha.1 ?_, lineDeriv_eq_of_eqOn ha.2.1 ?_,
    lineDeriv_eq_of_eqOn ha.2.2 ?_⟩
  · exact fun t ht => he (x := (t, a.2)) ⟨ht, hk, hz⟩
  · exact fun k h => he (x := (a.1, k, a.2.2)) ⟨ha.1, Ioo_subset_Icc_self h, hz⟩
  · exact fun z h => he (x := (a.1, a.2.1, z)) ⟨ha.1, hk, Ioo_subset_Icc_self h⟩

theorem residuals_eq_of_eqOn_angularStrip (he : EqOn g (readingMap f) angularStrip)
    (ha : a ∈ readingOpenBox) :
    E g P a = readingSupportResidual P f a ∧ M g a = max (-readingDerivT f a) 0 := by
  obtain ⟨ht, hk, hz⟩ := partials_eq_of_eqOn_angularStrip he ha
  have hv := he (x := a) ⟨ha.1, Ioo_subset_Icc_self ha.2.1, Ioo_subset_Icc_self ha.2.2⟩
  have hφ : readingAngle a.1 = φ a.1 :=
    (readingAngle_of_lt_one ha.1.2).trans (φ_eq ha.1.2).symm
  rw [E, B, angular, M, ht, hk, hz, hv, readingSupportResidual, upperSemicircleSupport,
    readingRadius, readingAngularRate, hφ, sin_φ, cos_φ, one_mul, mul_comm P (l a.1 * a.2.2)]
  exact ⟨rfl, rfl⟩

theorem residuals_iff_of_eqOn_angularStrip (he : EqOn g (readingMap f) angularStrip)
    (hP : 1 ≤ P) :
    (∀ᵐ a ∂volume.restrict Q, E g P a = 0 ∧ M g a = 0) ↔
      AngularDerivNonnegAE f ∧ ReadingSquaredBoundAE P f := by
  rw [restrict_Q_eq_readingOpenBox, readingSquaredBoundAE_iff_direction hP]
  change _ ↔ (∀ᵐ a ∂volume.restrict readingOpenBox, 0 ≤ readingDerivT f a) ∧ _
  rw [← Filter.eventually_and]
  apply Filter.eventually_congr
  filter_upwards [ae_restrict_mem isOpen_readingOpenBox.measurableSet] with a ha
  obtain ⟨hE, hM⟩ := residuals_eq_of_eqOn_angularStrip (P := P) he ha
  rw [hE, hM, readingDirectionBound_zero_iff_residual, max_eq_right_iff, neg_nonpos, and_comm]

theorem isWeakReading_iff_of_eqOn_angularStrip (he : EqOn g (readingMap f) angularStrip) :
    IsWeakReading g P ↔ ReadingLaws g P ∧ SaturatedPrice.WeakReading P f := by
  have hreg : LocallyLipschitzOn angularStrip g ↔ ReadingLocallyLipschitz f := by
    change _ ↔ LocallyLipschitzOn angularStrip (readingMap f)
    rw [locallyLipschitzOn_iff_restrict, domRestrict_eq_domRestrict_iff.mpr he,
      locallyLipschitzOn_iff_restrict]
  refine ⟨fun hg => ?_, fun ⟨hl, hf⟩ => ⟨hl, hreg.mpr hf.regular,
    (residuals_iff_of_eqOn_angularStrip he hf.price.1).mpr ⟨hf.angular, hf.squared⟩⟩⟩
  obtain ⟨ht, hs⟩ := (residuals_iff_of_eqOn_angularStrip he hg.price.1).mp hg.residuals
  have hv {t k z : ℝ} (ht : t ∈ Ioo 0 1) (hk : k ∈ Icc (-1) 1) (hz : z ∈ Icc 0 1) :
      f t k z = g (t, k, z) := he.symm (x := (t, k, z)) ⟨ht, hk, hz⟩
  refine ⟨hg.toReadingLaws, hg.price, hreg.mp hg.locallyLipschitz, ?_, ?_, ?_, ?_, ht, hs⟩
  · intro t ht k hk
    rw [hv ht hk (left_mem_Icc.mpr zero_le_one), hv ht hk (right_mem_Icc.mpr zero_le_one)]
    exact ⟨hg.left (Ioo_subset_Icc_self ht) hk, hg.right (Ioo_subset_Icc_self ht) hk⟩
  · intro t ht k hk z hz
    rw [hv ht hk hz, hv ht ⟨neg_le_neg hk.2, neg_le.mp hk.1⟩ (Icc.one_sub_mem hz)]
    exact hg.reverse ⟨Ioo_subset_Icc_self ht, hk, hz⟩
  · intro t ht z hz x hx y hy
    have h : Secants (fun k => f t k z) (-1) 1 0 1 :=
      (hg.k_secants (Ioo_subset_Icc_self ht) hz).congr fun _ hk => hv ht hk hz
    exact h.slope_mem (left_mem_Icc.mpr zero_le_one) hx hy
  · intro t ht k hk x hx y hy
    have h : Secants (f t k) 0 1 (-P) P :=
      (hg.z_secants (Ioo_subset_Icc_self ht) hk).congr fun _ hz => hv ht hk hz
    have hP := zero_le_one.trans hg.price.1
    exact abs_le.mpr (h.slope_mem ⟨neg_nonpos.mpr hP, hP⟩ hx hy)

theorem IsWeakReading.weakReading (hg : IsWeakReading g P) :
    SaturatedPrice.WeakReading P (fun t k z => g (t, k, z)) :=
  ((isWeakReading_iff_of_eqOn_angularStrip (f := fun t k z => g (t, k, z))
    (fun _ _ => rfl)).mp hg).2

end WeakPrice.IntegratedErrors

namespace SaturatedPrice

open WeakPrice.IntegratedErrors

theorem WeakReading.readingLaws_stripRepresentative (hf : WeakReading P f) :
    WeakPrice.IntegratedErrors.ReadingLaws (stripRepresentative (readingMap f)) P where
  price := hf.price
  left _ _ ht hk := (hf.endpoints _ (representative_angle_mem ht) _ hk).1
  right _ _ ht hk := (hf.endpoints _ (representative_angle_mem ht) _ hk).2
  reverse _ _ _ ha := hf.reversal _ (representative_angle_mem ha.1) _ ha.2.1 _ ha.2.2
  k_secants _ _ ht hz := by
    intro x y hx hy hxy
    rw [zero_mul, one_mul]
    exact hf.kSecants.sub_mem (representative_angle_mem ht) hz hx hy hxy
  z_secants _ _ ht hk := by
    intro x y hx hy hxy
    have h := hf.zSecants.abs_sub_le (representative_angle_mem ht) hk hy hx
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le, ← neg_mul] at h
    exact h

theorem WeakReading.isWeakReading (hf : WeakReading P f) :
    IsWeakReading (stripRepresentative (readingMap f)) P :=
  (isWeakReading_iff_of_eqOn_angularStrip (stripRepresentative_eqOn (readingMap f))).mpr
    ⟨hf.readingLaws_stripRepresentative, hf⟩

end SaturatedPrice

namespace WeakPrice.IntegratedErrors

theorem weakPrices_eq : weakPrices = SaturatedPrice.weakPrices := by
  ext P
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, hg.weakReading⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, hf.isWeakReading⟩

theorem V_W_eq_sInf_weakPrices : V_W = sInf SaturatedPrice.weakPrices := by
  rw [V_W, weakPrices_eq]

end WeakPrice.IntegratedErrors

end DelaunayDirect
