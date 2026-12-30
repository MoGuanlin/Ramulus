import DelaunayDirect.EndRegions.FaceCoordinates
import DelaunayDirect.EndRegions.FrozenSecant

noncomputable section
namespace DelaunayDirect.EndRegions

open Filter Real Set Topology

lemma sub_le_of_left_support {g : ℝ → ℝ} {L : ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hs : ∀ q ∈ Ioc (0 : ℝ) 1, ∃ (f : ℝ → ℝ) (d : ℝ), d ≤ L ∧
      HasDerivWithinAt f d (Iio q) q ∧ f q = g q ∧ ∀ᶠ i in 𝓝[<] q, f i ≤ g i) :
    g 1 - g 0 ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let H := fun i => g i - i * (L + ε)
  have hc : ContinuousOn H (Icc 0 1) := hg.sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  rcases hq.1.eq_or_lt with h | h
  · have he : H 1 ≤ H 0 := h ▸ hmax (right_mem_Icc.mpr zero_le_one)
    simp only [H, one_mul, zero_mul, sub_zero] at he
    exact sub_le_comm.mp he
  have hq' : q ∈ Ioc (0 : ℝ) 1 := ⟨h, hq.2⟩
  obtain ⟨f, d, hd, df, he, hlo⟩ := hs q hq'
  have dadj : HasDerivWithinAt (fun i => f i - i * (L + ε)) (d - (L + ε)) (Iio q) q := by
    exact (df.fun_sub ((hasDerivWithinAt_id q (Iio q)).mul_const (L + ε))).congr_deriv
      (by rw [one_mul])
  have hsign := nonneg_of_left_max dadj (by
    filter_upwards [Icc_mem_nhdsLT_of_mem hq', hlo] with i hi hi'
    rw [he]
    exact (sub_le_sub hi' le_rfl).trans (hmax hi))
  exact ((sub_neg.mpr (hd.trans_lt (lt_add_of_pos_right L hε))).not_ge hsign).elim

variable {M : MatchingRootBounds} {P : ProfileBounds M}

theorem EndRegionBounds.K₀_increment_along (cert : EndRegionBounds M P)
    {φ z t : ℝ → ℝ} {du dv dα : ℝ}
    (hadm : ∀ i ∈ Icc (0 : ℝ) 1, (φ i, z i, t i) ∈ stoppingDomain)
    (hU : ∀ i ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q => φ q - t q) du i)
    (hV : ∀ i ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q => φ q + t q) dv i)
    (hA : ∀ i ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q => φ q + z q * sin (t q)) dα i)
    (hu : 0 ≤ du) (hv : dv ≤ 0) :
    K₀ P (φ 1) (z 1) (t 1) - K₀ P (φ 0) (z 0) (t 0) ≤ |dα| := by
  have hc := K₀_continuousOn_along P hadm
    (fun i hi => (hU i hi).continuousAt.continuousWithinAt)
    (fun i hi => (hV i hi).continuousAt.continuousWithinAt)
    (fun i hi => (hA i hi).continuousAt.continuousWithinAt)
  apply sub_le_of_left_support hc
  intro q hq
  have hq' := Ioc_subset_Icc_self hq
  obtain ⟨hφ, hz, ht⟩ := hadm q hq'
  obtain ⟨f, d, hd, df, he, hlo⟩ :=
    cert.face_support_along hφ hz ht (hU q hq') (hV q hq') (hA q hq') hu hv
  refine ⟨f, d, hd, df.hasDerivWithinAt, he, ?_⟩
  filter_upwards [Icc_mem_nhdsLT_of_mem hq, eventually_nhdsWithin_of_eventually_nhds hlo]
    with i hi h
  exact h (hadm i hi).1 (hadm i hi).2.1 (hadm i hi).2.2

theorem EndRegionBounds.K₀_segment (cert : EndRegionBounds M P) {p p' : ℝ × ℝ × ℝ}
    (hadm : segment ℝ p p' ⊆ stoppingFaceDomain) (hu : p.1 ≤ p'.1) (hv : p'.2.1 ≤ p.2.1) :
    inFaceCoords (K₀ P) p' - inFaceCoords (K₀ P) p ≤ |p'.2.2 - p.2.2| := by
  let line := fun i : ℝ => p + i • (p' - p)
  let x := ofFaceCoords ∘ line
  have hm : MapsTo line (Icc 0 1) stoppingFaceDomain := by
    rw [segment_eq_image'] at hadm
    exact mapsTo_iff_image_subset.mpr hadm
  have hx (i : ℝ) (hi : i ∈ Icc 0 1) : x i ∈ stoppingDomain :=
    mem_stoppingFaceDomain_iff.mp (hm hi)
  have hc : Continuous line := by unfold line; fun_prop
  have he (i : ℝ) (hi : i ∈ Icc 0 1) : faceCoords ∘ x =ᶠ[𝓝 i] line :=
    (faceCoords_ofFaceCoords_eventually (hm hi)).comp_tendsto hc.continuousAt
  have vel (a b i : ℝ) : HasDerivAt (fun q => a + q * (b - a)) (b - a) i := by
    simpa only [one_mul] using ((hasDerivAt_id' i).mul_const (b - a)).const_add a
  have inc : inFaceCoords (K₀ P) (line 1) - inFaceCoords (K₀ P) (line 0) ≤ |p'.2.2 - p.2.2| := by
    refine cert.K₀_increment_along (φ := fun q => (x q).1) (z := fun q => (x q).2.1)
      (t := fun q => (x q).2.2) hx ?_ ?_ ?_ (sub_nonneg.mpr hu) (sub_nonpos.mpr hv)
    · exact fun i hi => (vel p.1 p'.1 i).congr_of_eventuallyEq ((he i hi).fun_comp Prod.fst)
    · exact fun i hi => (vel p.2.1 p'.2.1 i).congr_of_eventuallyEq
        ((he i hi).fun_comp fun y => y.2.1)
    · exact fun i hi => (vel p.2.2 p'.2.2 i).congr_of_eventuallyEq
        ((he i hi).fun_comp fun y => y.2.2)
  simpa only [line, one_smul, add_sub_cancel, zero_smul, add_zero] using inc

end DelaunayDirect.EndRegions
