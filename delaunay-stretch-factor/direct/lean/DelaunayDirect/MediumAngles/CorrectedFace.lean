import DelaunayDirect.MediumAngles.CorrectedTrial

namespace DelaunayDirect.MediumAngles

open DirectModel Filter Real Set Topology

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {α h x y : ℝ}

theorem middle_faceTimes_ordConnected (M : MatchingRootBounds) (α h : ℝ) :
    OrdConnected (Icc (T M) (F M) ∩ faceTimes α h) :=
  ordConnected_Icc.inter (faceTimes_ordConnected α h)

theorem ContinuousMiddle.face_continuousOn {K : PhysState → ℝ} (hm : ContinuousMiddle.{0} M K)
    (α h : ℝ) : ContinuousOn (fun t => K (facePoint α h t)) (Icc (T M) (F M) ∩ faceTimes α h) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let s := Icc (T M) (F M) ∩ faceTimes α h
  let p := s.domRestrict (facePoint α h)
  have ht : Continuous (fun x => (p x).t) := continuous_subtypeVal
  have hφ : Continuous (fun x => (p x).φ) := continuous_const.sub (continuous_sin.comp ht)
  have hs (x : s) : 0 < sin (p x).t := middle_sin_pos x.property.1
  have hu : Continuous (fun x => trialU (p x)) :=
    (continuous_const.sub ((continuous_cos.comp hφ).mul (continuous_cos.comp ht))).div
      (continuous_sin.comp ht) (fun x => (hs x).ne')
  have hc := hm hφ hu ht (fun x => x.property.2.1)
    (fun x => abs_trialU_le (p := p x) x.property.2 (hs x)) (fun x => x.property.1)
  exact hc.congr fun x => congrArg K (trialPoint_eq (p := p x) rfl (hs x).ne')

def CorrectedFaceLowerRight : Prop :=
  ∀ ⦃α h x y t : ℝ⦄, x ∈ Icc (T M) (F M) ∩ faceTimes α h →
    y ∈ Icc (T M) (F M) ∩ faceTimes α h → t ∈ Ioo x y →
    K₀ P (facePoint α h t) < correctedK P (facePoint α h t) →
    0 ≤ liminf (fun w => (slope (fun v => correctedK P (facePoint α h v)) t w : EReal))
      (𝓝[>] t)

namespace CrossingSigns

variable (H : CrossingSigns M) (E : EndpointSigns M) (S : CentralSigns P)
include H E S

theorem K₀_face_continuousOn (α h : ℝ) :
    ContinuousOn (fun t => K₀ P (facePoint α h t)) (Icc (T M) (F M) ∩ faceTimes α h) :=
  ContinuousMiddle.face_continuousOn (H.K₀_continuous P E S) α h

theorem correctedK_face_continuousOn (α h : ℝ) :
    ContinuousOn (fun t => correctedK P (facePoint α h t)) (Icc (T M) (F M) ∩ faceTimes α h) :=
  ContinuousMiddle.face_continuousOn (H.correctedK_continuous P E S) α h

variable (hd : CorrectedFaceLowerRight P)
include hd

theorem correctedK_face_mono_above (hx : x ∈ Icc (T M) (F M) ∩ faceTimes α h)
    (hy : y ∈ Icc (T M) (F M) ∩ faceTimes α h)
    (hg : ∀ t ∈ Ioo x y, K₀ P (facePoint α h t) < correctedK P (facePoint α h t)) :
    MonotoneOn (fun t => correctedK P (facePoint α h t)) (Ioo x y) := by
  intro a ha b hb hab
  have hseg := Icc_subset_Ioo ha.1 hb.2
  have hsub := (middle_faceTimes_ordConnected M α h).out hx hy
  have hc := (H.correctedK_face_continuousOn P E S α h).mono
    (hseg.trans (Ioo_subset_Icc_self.trans hsub))
  have hm := monotoneOn_of_lowerRight hc fun t ht => by
    have hi := hseg (Ico_subset_Icc_self ht)
    exact hd hx hy hi (hg t hi)
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem correctedK_face_mono_below (hx : x ∈ Icc (T M) (F M) ∩ faceTimes α h)
    (hy : y ∈ Icc (T M) (F M) ∩ faceTimes α h)
    (hg : ∀ t ∈ Ioo x y, correctedK P (facePoint α h t) < K₀ P (facePoint α h t)) :
    MonotoneOn (fun t => correctedK P (facePoint α h t)) (Ioo x y) := by
  have rev : MapsTo (fun t => π - t) (Ioo x y) (Ioo (π - y) (π - x)) :=
    fun _ ht => ⟨sub_lt_sub_left ht.2 π, sub_lt_sub_left ht.1 π⟩
  have hgt (t : ℝ) (ht : t ∈ Ioo (π - y) (π - x)) :
      K₀ P (facePoint α (-h) t) < correctedK P (facePoint α (-h) t) := by
    have hn := neg_lt_neg (hg (π - t) ⟨lt_sub_comm.mp ht.2, sub_lt_comm.mp ht.1⟩)
    rwa [← K₀_supplement, ← correctedK_supplement, supplement_facePoint, sub_sub_cancel] at hn
  have hm := H.correctedK_face_mono_above P E S hd
    ⟨supplement_mem_middle hy.1, mem_faceTimes_supplement hy.2⟩
    ⟨supplement_mem_middle hx.1, mem_faceTimes_supplement hx.2⟩ hgt
  intro a ha b hb hab
  have hn := hm (rev hb) (rev ha) (sub_le_sub_left hab π)
  dsimp only at hn
  rwa [← supplement_facePoint, ← supplement_facePoint, correctedK_supplement,
    correctedK_supplement, neg_le_neg_iff] at hn

theorem correctedK_face_mono_gap (hx : x ∈ Icc (T M) (F M) ∩ faceTimes α h)
    (hy : y ∈ Icc (T M) (F M) ∩ faceTimes α h)
    (hne : ∀ t ∈ Ioo x y, correctedK P (facePoint α h t) ≠ K₀ P (facePoint α h t)) :
    MonotoneOn (fun t => correctedK P (facePoint α h t)) (Ioo x y) := by
  have hsub := Ioo_subset_Icc_self.trans ((middle_faceTimes_ordConnected M α h).out hx hy)
  have hc := (H.correctedK_face_continuousOn P E S α h).sub (H.K₀_face_continuousOn P E S α h)
  rcases isPreconnected_Ioo.mapsTo_Ioi_or_Iio (hc.mono hsub)
      (fun t ht => sub_ne_zero.mpr (hne t ht)) with hp | hn
  · exact H.correctedK_face_mono_above P E S hd hx hy fun _ ht => sub_pos.mp (hp ht)
  exact H.correctedK_face_mono_below P E S hd hx hy fun _ ht => sub_neg.mp (hn ht)

theorem correctedK_face_mono_of_liminf (α h : ℝ) :
    MonotoneOn (fun t => correctedK P (facePoint α h t)) (Icc (T M) (F M) ∩ faceTimes α h) := by
  intro x hx y hy hxy
  have hsub := (middle_faceTimes_ordConnected M α h).out hx hy
  have hc := (H.correctedK_face_continuousOn P E S α h).mono hsub
  let ties := {t | correctedK P (facePoint α h t) = K₀ P (facePoint α h t)}
  have hm : MonotoneOn (fun t => correctedK P (facePoint α h t)) (Icc x y) := by
    refine monotoneOn_glue (s := ties) hc ?_ ?_
    · exact ((H.K₀_face_mono P E S α h).mono (inter_subset_left.trans hsub)).congr
        fun _ ht => Eq.symm ht.2
    intro a ha b hb hg
    exact H.correctedK_face_mono_gap P E S hd (hsub ha) (hsub hb)
      fun _ ht => disjoint_left.mp hg ht
  exact hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

end CrossingSigns

end

end DelaunayDirect.MediumAngles
