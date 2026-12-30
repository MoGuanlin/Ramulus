import DelaunayDirect.MediumAngles.EndSymmetry
import DelaunayDirect.MediumAngles.FaceSymmetry

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {α h t : ℝ} {p q : PhysState}

theorem KLower_face_pos_mono (α h : ℝ) :
    MonotoneOn (fun t => KLower P (facePoint α h t)) (Ioc 0 (T M)) := by
  apply (KEnd_mono P α h).congr
  intro t ht
  exact (KLower_pos P (p := facePoint α h t) ht.1).symm

theorem KLower_face_continuousOn (α h : ℝ) :
    ContinuousOn (fun t => KLower P (facePoint α h t)) (Icc 0 (T M) ∩ faceTimes α h) :=
  KLower_continuousOn P (p := facePoint α h)
    (continuousOn_const.sub continuous_sin.continuousOn) continuousOn_id continuousOn_const
    (fun _ ht => ht.2) (fun _ ht => ht.1.2)

theorem KLower_face_tendsto_zero (hz : 0 ∈ faceTimes α h)
    (ht : t ∈ Ioc 0 (T M)) (hf : t ∈ faceTimes α h) :
    Tendsto (fun w => KLower P (facePoint α h w)) (𝓝[>] 0)
      (𝓝 (KLower P (facePoint α h 0))) := by
  have h₀ := KLower_face_continuousOn P α h 0 ⟨⟨le_rfl, ht.1.le.trans ht.2⟩, hz⟩
  apply h₀.mono_of_mem_nhdsWithin
  filter_upwards [Ioc_mem_nhdsGT ht.1] with w hw
  exact ⟨⟨hw.1.le, hw.2.trans ht.2⟩, (faceTimes_ordConnected α h).out hz hf
    (Ioc_subset_Icc_self hw)⟩

theorem KLower_face_mono (α h : ℝ) :
    MonotoneOn (fun t => KLower P (facePoint α h t)) (Icc 0 (T M) ∩ faceTimes α h) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hy' : y ∈ Ioc 0 (T M) := ⟨hx.1.1.trans_lt hlt, hy.1.2⟩
  rcases hx.1.1.eq_or_lt with rfl | hx'
  · apply le_of_tendsto (KLower_face_tendsto_zero P hx.2 hy' hy.2)
    filter_upwards [Ioc_mem_nhdsGT hy'.1] with w hw
    exact KLower_face_pos_mono P α h ⟨hw.1, hw.2.trans hy'.2⟩ hy' hw.2
  exact KLower_face_pos_mono P α h ⟨hx', hx.1.2⟩ hy' hxy

theorem KUpper_face_mono (α h : ℝ) :
    MonotoneOn (fun t => KUpper P (facePoint α h t)) (Icc (F M) π ∩ faceTimes α h) := by
  simpa only [F, sub_zero] using monotoneOn_face_supplement (K' := KUpper P)
    (fun _ => rfl) (KLower_face_mono P α (-h))

theorem signed_KLower_face_le (hf : ClosedFace p q) (hp : p.t ≤ T M)
    (he : 0 ≤ p.e * q.e) :
    signedPrice M.C_circ (KLower P) q ≤ signedPrice M.C_circ (KLower P) p :=
  signed_face_le_of_mono (KLower_face_mono P)
    (fun hc ht => signed_KLower_nonneg P hc ht.2) hf hp
    ((closedPriced_iff q).mp hf.2.1).1.2.1.1 he

theorem signed_KUpper_face_le (hf : ClosedFace p q) (hq : F M ≤ q.t)
    (he : 0 ≤ p.e * q.e) :
    signedPrice M.C_circ (KUpper P) q ≤ signedPrice M.C_circ (KUpper P) p :=
  signed_face_le_of_mono (KUpper_face_mono P)
    (fun hc ht => signed_KUpper_nonneg P hc ht.1) hf
    ((closedPriced_iff p).mp hf.1).1.2.1.2 hq he

theorem signed_KLower_exit_le (hf : ClosedFace p q) (hp : p.t ≤ T M) (hq : q.t = 0) :
    P_pi2 - M.C_circ * sin q.φ ≤ signedPrice M.C_circ (KLower P) p := by
  have he := (closedPriced_e_zero_iff hf.2.1).mpr (.inl hq)
  rw [← signedPrice_zero _ (K := KLower P) hf.2.1 hq]
  exact signed_KLower_face_le P hf hp (by rw [he, mul_zero])

theorem signed_KUpper_le_entry (hf : ClosedFace p q) (hq : F M ≤ q.t) (hp : p.t = π) :
    signedPrice M.C_circ (KUpper P) q ≤ -P_pi2 + M.C_circ * sin p.φ := by
  have he := (closedPriced_e_zero_iff hf.1).mpr (.inr hp)
  rw [← signedPrice_pi _ (K := KUpper P) hf.1 hp]
  exact signed_KUpper_face_le P hf hq (by rw [he, zero_mul])

end

end DelaunayDirect.MediumAngles
