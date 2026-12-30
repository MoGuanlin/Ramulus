import DelaunayDirect.MediumAngles.EndTilt

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ t h : ℝ} {p : PhysState}

def tiltParam (φ t q : ℝ) : ℝ :=
  let l := min 0 (φ + t - π)
  l + q * (max 0 (φ - t) - l)

theorem tiltParam_image (φ t : ℝ) : tiltParam φ t '' Icc 0 1 = tiltInterval φ t := by
  have hz := zero_mem_tiltInterval φ t
  have hm : Monotone (tiltParam φ t) := fun _ _ hq =>
    add_le_add_right (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr (hz.1.trans hz.2))) _
  have hc : Continuous (tiltParam φ t) := by unfold tiltParam; fun_prop
  rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotoneOn _)]
  simp [tiltParam, tiltInterval]

theorem G_continuous : Continuous (G P) := by
  have hB := B_continuous P
  unfold G
  fun_prop

section

variable {X : Type*} [TopologicalSpace X] {φ t h θ : X → ℝ}

theorem endTiltCost_continuous (hφ : Continuous φ) (ht : Continuous t)
    (hh : Continuous h) (hθ : Continuous θ) :
    Continuous (fun x => endTiltCost M (G P) (φ x) (t x) (h x) (θ x)) := by
  have hg := G_continuous P
  unfold endTiltCost untiltedK
  fun_prop

theorem endTiltMinimum_continuous (hφ : Continuous φ) (ht : Continuous t) (hh : Continuous h) :
    Continuous (fun x =>
      sInf (endTiltCost M (G P) (φ x) (t x) (h x) '' tiltInterval (φ x) (t x))) := by
  let f (x : X) (q : ℝ) := endTiltCost M (G P) (φ x) (t x) (h x) (tiltParam (φ x) (t x) q)
  have hc : Continuous ↿f := by
    refine endTiltCost_continuous P (hφ.comp continuous_fst) (ht.comp continuous_fst)
      (hh.comp continuous_fst) ?_
    unfold tiltParam
    fun_prop
  refine (isCompact_Icc.continuous_sInf (K := Icc 0 1) (f := f) hc).congr fun x => ?_
  rw [← tiltParam_image, image_image]

end

theorem ClosedAngles.abs_height_sub_cos_le (hc : ClosedAngles φ t h) :
    |h - cos φ| ≤ t := by
  have hl := abs_cos_sub_cos_le (φ + t) φ
  have hu := abs_cos_sub_cos_le (φ - t) φ
  rw [add_sub_cancel_left, abs_of_nonneg hc.2.1.1] at hl
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hc.2.1.1] at hu
  exact abs_le.mpr ⟨(abs_le.mp hl).1.trans (sub_le_sub_right hc.2.2.1 _),
    (sub_le_sub_right hc.2.2.2 _).trans (abs_le.mp hu).2⟩

theorem ClosedAngles.height_zero (hc : ClosedAngles φ 0 h) : h = cos φ :=
  sub_eq_zero.mp (abs_nonpos_iff.mp hc.abs_height_sub_cos_le)

theorem endTiltCost_zero (M : MatchingRootBounds) (w : ℝ → ℝ) (φ θ : ℝ) :
    endTiltCost M w φ 0 (cos φ) θ = P_pi2 - M.C_circ * sin φ * cos θ := by
  simp only [endTiltCost, untiltedK, sin_zero, sub_zero, sin_sub]
  ring

theorem apex_le_leading_term (M : MatchingRootBounds) (hφ : φ ∈ Icc 0 π) (θ : ℝ) :
    P_pi2 - M.C_circ * sin φ ≤ P_pi2 - M.C_circ * sin φ * cos θ :=
  sub_le_sub_left (mul_le_of_le_one_right
    (mul_nonneg (C_pos M).le (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)) (cos_le_one _)) _

theorem endTiltCost_zero_isLeast (M : MatchingRootBounds) (w : ℝ → ℝ) (hφ : φ ∈ Icc 0 π) :
    IsLeast (endTiltCost M w φ 0 (cos φ) '' tiltInterval φ 0) (P_pi2 - M.C_circ * sin φ) := by
  refine ⟨⟨0, zero_mem_tiltInterval _ _, by rw [endTiltCost_zero, cos_zero, mul_one]⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  rw [endTiltCost_zero]
  exact apex_le_leading_term M hφ θ

theorem endTiltCost_uniform_apex :
    ∃ A : ℝ, 0 < A ∧ ∀ ⦃φ t h θ : ℝ⦄, ClosedAngles φ t h → θ ∈ tiltInterval φ t →
      |endTiltCost M (G P) φ t h θ - (P_pi2 - M.C_circ * sin φ * cos θ)| ≤ A * t := by
  have hg : Continuous (fun r => 2 * G P r - 1) :=
    (continuous_const.mul (G_continuous P)).sub continuous_const
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := 0) (b := π)).exists_bound_of_continuousOn hg.continuousOn
  have hL₀ := (norm_nonneg _).trans (hL 0 (left_mem_Icc.mpr pi_pos.le))
  have hC := C_pos M
  refine ⟨L + 1 + 2 * M.C_circ, by positivity, ?_⟩
  intro φ t h θ hc hθ
  have ht := hc.2.1.1
  have hG : |2 * G P (φ - θ) - 1| ≤ L := by
    simpa only [norm_eq_abs] using hL _ (tilt_shift_mem hc hθ)
  have hs : |sin t| ≤ t := abs_sin_le_abs.trans (abs_of_nonneg ht).le
  have hd := abs_sin_sub_sin_le (φ - θ - t) (φ - θ)
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg ht] at hd
  have hh : |(h - cos φ) * sin θ| ≤ t := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hc.abs_height_sub_cos_le
  calc
    _ = |(sin t * (2 * G P (φ - θ) - 1) - t) - M.C_circ *
        ((sin (φ - θ - t) - sin (φ - θ)) + (h - cos φ) * sin θ)| := by
      rw [← endTiltCost_zero M (G P)]
      simp only [endTiltCost, untiltedK, sin_zero, sub_zero]
      ring_nf
    _ ≤ (|sin t * (2 * G P (φ - θ) - 1)| + |t|) +
        |M.C_circ| * (|sin (φ - θ - t) - sin (φ - θ)| + |(h - cos φ) * sin θ|) := by
      refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ (t * L + t) + M.C_circ * (t + t) := by
      rw [abs_mul, abs_of_nonneg ht, abs_of_pos hC]
      exact add_le_add (add_le_add (mul_le_mul hs hG (abs_nonneg _) ht) le_rfl)
        (mul_le_mul_of_nonneg_left (add_le_add hd hh) hC.le)
    _ = _ := by ring

def KLower (p : PhysState) : ℝ :=
  if p.t = 0 then P_pi2 - M.C_circ * sin p.φ else KEnd P p.φ p.t p.h

theorem KLower_zero (ht : p.t = 0) : KLower P p = P_pi2 - M.C_circ * sin p.φ :=
  ite_eq_left ht

theorem KLower_pos (ht : 0 < p.t) : KLower P p = KEnd P p.φ p.t p.h :=
  ite_eq_right ht.ne'

theorem KLower_eq_tilt (hc : ClosedAngles p.φ p.t p.h) (ht : p.t ≤ T M) :
    KLower P p = sInf (endTiltCost M (G P) p.φ p.t p.h '' tiltInterval p.φ p.t) := by
  rcases hc.2.1.1.eq_or_lt with hz | hp
  · rw [KLower_zero P hz.symm, ← hz]
    rw [← hz] at hc
    rw [hc.height_zero]
    exact (endTiltCost_zero_isLeast M (G P) hc.1).csInf_eq.symm
  rw [KLower_pos P hp, KEnd_eq_tilt P hc ⟨hp, ht⟩]

theorem KLower_isLeast_tilt (hc : ClosedAngles p.φ p.t p.h) (ht : p.t ≤ T M) :
    IsLeast (endTiltCost M (G P) p.φ p.t p.h '' tiltInterval p.φ p.t) (KLower P p) := by
  rw [KLower_eq_tilt P hc ht]
  have hf : Continuous (endTiltCost M (G P) p.φ p.t p.h) :=
    endTiltCost_continuous P continuous_const continuous_const continuous_const continuous_id'
  exact (isCompact_Icc.image hf).isLeast_sInf ⟨_, mem_image_of_mem _ (zero_mem_tiltInterval _ _)⟩

theorem KLower_uniform_apex :
    ∃ A : ℝ, 0 < A ∧ ∀ p : PhysState, ClosedAngles p.φ p.t p.h → p.t ≤ T M →
      |KLower P p - (P_pi2 - M.C_circ * sin p.φ)| ≤ A * p.t := by
  obtain ⟨A, hA, herr⟩ := endTiltCost_uniform_apex P
  refine ⟨A, hA, ?_⟩
  intro p hc ht
  have hm := KLower_isLeast_tilt P hc ht
  rw [abs_le]
  constructor
  · obtain ⟨θ, hθ, he⟩ := hm.1
    rw [← he]
    exact (abs_le.mp (herr hc hθ)).1.trans (sub_le_sub_left (apex_le_leading_term M hc.1 θ) _)
  · have hz := zero_mem_tiltInterval p.φ p.t
    have he := (abs_le.mp (herr hc hz)).2
    rw [cos_zero, mul_one] at he
    exact (sub_le_sub_right (hm.2 (mem_image_of_mem _ hz)) _).trans he

theorem KLower_continuous {X : Type*} [TopologicalSpace X] {p : X → PhysState}
    (hφ : Continuous (fun x => (p x).φ)) (ht : Continuous (fun x => (p x).t))
    (hh : Continuous (fun x => (p x).h))
    (hc : ∀ x, ClosedAngles (p x).φ (p x).t (p x).h) (hT : ∀ x, (p x).t ≤ T M) :
    Continuous (fun x => KLower P (p x)) :=
  (endTiltMinimum_continuous P hφ ht hh).congr fun x => (KLower_eq_tilt P (hc x) (hT x)).symm

theorem KLower_continuousOn {X : Type*} [TopologicalSpace X] {p : X → PhysState} {s : Set X}
    (hφ : ContinuousOn (fun x => (p x).φ) s) (ht : ContinuousOn (fun x => (p x).t) s)
    (hh : ContinuousOn (fun x => (p x).h) s)
    (hc : ∀ x ∈ s, ClosedAngles (p x).φ (p x).t (p x).h) (hT : ∀ x ∈ s, (p x).t ≤ T M) :
    ContinuousOn (fun x => KLower P (p x)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact KLower_continuous P (p := s.domRestrict p) hφ.domRestrict ht.domRestrict hh.domRestrict
    (fun x => hc x x.property) (fun x => hT x x.property)

end

end DelaunayDirect.MediumAngles
