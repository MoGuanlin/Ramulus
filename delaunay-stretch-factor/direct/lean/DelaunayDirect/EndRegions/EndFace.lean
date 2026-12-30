import DelaunayDirect.EndRegions.EndPrice
import DelaunayDirect.EndRegions.TiltFace

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real

variable {s m r : PhysState}

@[simp] lemma reflectZ_alpha (s : PhysState) : (reflectZ s).alpha = s.alpha := rfl

lemma IsClosedFace.reflectZ (hf : IsClosedFace s r) :
    IsClosedFace (reflectZ r) (reflectZ s) := by
  refine ⟨hf.dst.reflectZ, hf.src.reflectZ, congrArg Neg.neg hf.height_eq.symm, ?_⟩
  change |s.φ - r.φ| ≤ π - r.t - (π - s.t)
  rw [abs_sub_comm, sub_sub_sub_cancel_left]
  exact hf.width

namespace EndRegionBounds
variable {M : MatchingRootBounds} {P : ProfileBounds M} (cert : EndRegionBounds M P)
include cert

theorem Kend_face_lower (hf : IsClosedFace s r) (hs : s.t ≤ T M) :
    Kend P r - Kend P s ≤ |r.alpha - s.alpha| := by
  rw [Kend_lower P (hf.angle_le.trans hs), Kend_lower P hs]
  exact cert.Kminus_face hf hs

theorem Kend_face_upper (hf : IsClosedFace s r) (hr : F M ≤ r.t) :
    Kend P r - Kend P s ≤ |r.alpha - s.alpha| := by
  have h := cert.Kend_face_lower hf.reflectZ (reflectZ_lower_iff.mpr hr)
  rw [Kend_reflectZ, Kend_reflectZ, neg_sub_neg, reflectZ_alpha, reflectZ_alpha, abs_sub_comm] at h
  exact h

theorem Kplus_face (hf : IsClosedFace s r) (hr : F M ≤ r.t) :
    Kplus P r - Kplus P s ≤ |r.alpha - s.alpha| := by
  simpa only [Kend_upper P hr, Kend_upper P (hr.trans hf.angle_le)] using
    cert.Kend_face_upper hf hr

theorem Kend_face_same_end (hf : IsClosedFace s r) (ht : s.t ≤ T M ∨ F M ≤ r.t) :
    Kend P r - Kend P s ≤ |r.alpha - s.alpha| :=
  ht.elim (cert.Kend_face_lower hf) (cert.Kend_face_upper hf)

theorem Kend_fixed_alpha (hf : IsClosedFace s r) (ht : s.t ≤ T M ∨ F M ≤ r.t)
    (ha : r.alpha = s.alpha) : Kend P r ≤ Kend P s := by
  simpa only [ha, sub_self, abs_zero, sub_nonpos] using cert.Kend_face_same_end hf ht

theorem Kend_eq_between (hsm : IsClosedFace s m) (hmr : IsClosedFace m r)
    (ht : s.t ≤ T M ∨ F M ≤ r.t) (ha : m.alpha = s.alpha) (hb : r.alpha = m.alpha)
    (he : Kend P r = Kend P s) : Kend P m = Kend P s := by
  have h₁ := cert.Kend_fixed_alpha hsm (ht.imp_right (fun h => h.trans hmr.angle_le)) ha
  have h₂ := cert.Kend_fixed_alpha hmr (ht.imp_left (fun h => hsm.angle_le.trans h)) hb
  exact le_antisymm h₁ (he.ge.trans h₂)

theorem Kend_label_bound (hs : IsClosedState s) (hr : IsClosedState r)
    (hφ : s.φ = r.φ) (ht : s.t = r.t) (hh : s.h = r.h) (hend : s.t ≤ T M ∨ F M ≤ s.t) :
    |Kend P r - Kend P s| ≤ |r.e - s.e| := by
  have hsr : IsClosedFace s r := ⟨hs, hr, hh, by simp [hφ, ht]⟩
  have hrs : IsClosedFace r s := ⟨hr, hs, hh.symm, by simp [hφ, ht]⟩
  have h₁ := cert.Kend_face_same_end hsr (hend.imp_right (fun h => h.trans_eq ht))
  have h₂ := cert.Kend_face_same_end hrs (hend.imp_left (fun h => ht.ge.trans h))
  rw [abs_sub_comm s.alpha] at h₂
  have h : |Kend P r - Kend P s| ≤ |r.alpha - s.alpha| := abs_sub_le_iff.mpr ⟨h₁, h₂⟩
  simpa only [PhysState.alpha, hφ, add_sub_add_left_eq_sub] using h

end EndRegionBounds
end DelaunayDirect.EndRegions
