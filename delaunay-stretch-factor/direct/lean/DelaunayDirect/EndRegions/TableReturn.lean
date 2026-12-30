import DelaunayDirect.EndRegions.TableJoins
import DelaunayDirect.EndRegions.EndFace

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {w w' : ℝ}

namespace SignedTable

lemma reflectY_interior {s : PhysState} (hs : s.IsInterior) : (reflectY s).IsInterior := by
  obtain ⟨hp, hp', ht, ht', hd, hl, hu⟩ := hs
  refine ⟨sub_pos.mpr hp', sub_lt_self _ hp, ht, ht', ?_, ?_⟩
  · simpa only [reflectY, abs_neg] using hd
  · dsimp only [reflectY]
    rw [sub_add, sub_sub π s.φ s.t, cos_pi_sub, cos_pi_sub]
    exact ⟨neg_lt_neg hu, neg_lt_neg hl⟩

def returnPoint (P : ProfileBounds M) (w : ℝ) : PhysState :=
  ⟨M.x_star + w, TStar M - w, sin (TStar M) - w, H P M.x_star (TStar M)⟩

def returnHeights (M : MatchingRootBounds) : Set ℝ :=
  Ioo (cos (M.x_star + TStar M)) (cos (M.x_star - TStar M + 2 * bStar M))

variable (P) (w)

lemma returnPoint_zero : returnPoint P 0 = positive P M.x_star (TStar M) := by
  simp [returnPoint, positive]

lemma returnPoint_alpha : (returnPoint P w).alpha = M.x_star + sin (TStar M) := by
  simp only [PhysState.alpha, returnPoint]
  ring

lemma returnPoint_v : (returnPoint P w).φ + (returnPoint P w).t = M.x_star + TStar M :=
  add_add_sub_cancel _ _ _

lemma returnPoint_u : (returnPoint P w).φ - (returnPoint P w).t =
    M.x_star - TStar M + 2 * w := by
  dsimp only [returnPoint]
  ring

lemma returnPoint_affine (q : ℝ) :
    facePoint (returnPoint P 0) (returnPoint P (bStar M)) q = returnPoint P (q * bStar M) := by
  simp only [facePoint, returnPoint, add_zero, sub_zero]
  congr 1 <;> ring

end SignedTable

open SignedTable

namespace EndRegionBounds

variable (cert : EndRegionBounds M P)
include cert

theorem returnPoint_last :
    returnPoint P (bStar M) = reflectY (positive P M.y_star (RStar M)) := by
  have ht : TStar M - bStar M = RStar M := by rw [← TStar_sub_RStar, sub_sub_cancel]
  have hd : sin (TStar M) - bStar M = -sin (RStar M) := by
    rw [← cert.return_sine_sum, sub_add_cancel_left]
  rw [returnPoint, return_direction, ht, hd, cert.H_join]
  rfl

lemma return_endpoints :
    (returnPoint P 0).IsInterior ∧ (returnPoint P (bStar M)).IsInterior := by
  rw [returnPoint_zero, cert.returnPoint_last]
  exact ⟨(cert.x_trial ⟨cert.x_trial_bounds.1.le, le_rfl⟩).saturated.1,
    reflectY_interior (cert.y_trial ⟨le_rfl, cert.y_trial_bounds.1.le⟩).saturated.1⟩

lemma return_closed (hw : w ∈ Icc 0 (bStar M)) : IsClosedState (returnPoint P w) := by
  obtain ⟨hs, hr⟩ := cert.return_endpoints
  have hb : 0 < bStar M := lt_trans (by norm_num) cert.bStar_bounds.1
  have hf : IsClosedFace (returnPoint P 0) (returnPoint P (bStar M)) := by
    refine ⟨.of_physical (.inr (.inr hs)), .of_physical (.inr (.inr hr)), rfl, ?_⟩
    simp [returnPoint, abs_of_pos hb]
  have h := hf.point (show w / bStar M ∈ Icc 0 1 from
    ⟨div_nonneg hw.1 hb.le, (div_le_one hb).mpr hw.2⟩)
  rwa [returnPoint_affine, div_mul_cancel₀ _ hb.ne'] at h

theorem return_angle (hw : w ∈ Icc 0 (bStar M)) :
    (returnPoint P w).t ∈ Icc (RStar M) (TStar M) ∧
    (returnPoint P w).t ∈ Ioo 0 (T M) := by
  have ht := cert.x_trial_bounds.2 (right_mem_Icc.mpr cert.x_trial_bounds.1.le)
  have hr := cert.y_trial_bounds.2 (left_mem_Icc.mpr cert.y_trial_bounds.1.le)
  have hm : TStar M - w ∈ Icc (RStar M) (TStar M) :=
    ⟨by linarith only [hw.2, TStar_sub_RStar M], sub_le_self _ hw.1⟩
  exact ⟨hm, Icc_subset_Ioo hr.1 ht.2 hm⟩

lemma return_label (hw : w ∈ Icc 0 (bStar M)) :
    (sin (TStar M) - w) / sin (TStar M - w) ∈ Icc (-1 : ℝ) 1 := by
  have ht := Ioo_subset_Ioc_self (cert.return_angle hw).2
  exact (label_div_sin_mem_iff (sin_pos_on_cap (lowerAngle_mem_cap ht))).mpr
    (cert.return_closed hw).hd

lemma return_height : H P M.x_star (TStar M) ∈ returnHeights M := by
  obtain ⟨hs, hr⟩ := cert.return_endpoints
  rw [returnHeights, ← returnPoint_v P 0, ← returnPoint_u P (bStar M)]
  exact ⟨hs.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩

theorem return_interior_at_height {h : ℝ} (hh : h ∈ returnHeights M)
    (hw : w ∈ Icc 0 (bStar M)) : PhysState.IsInterior {returnPoint P w with h := h} := by
  have hr := cert.return_endpoints.2
  have ht := (cert.return_angle hw).2
  have hp : M.x_star + w < π :=
    (add_le_add_right hw.2 M.x_star).trans_lt hr.2.1
  have hu : 0 ≤ (returnPoint P w).φ - (returnPoint P w).t :=
    sub_nonneg.mpr (ht.2.le.trans (cert.x_star_regular.1.le.trans (le_add_of_nonneg_right hw.1)))
  have hu' : (returnPoint P (bStar M)).φ - (returnPoint P (bStar M)).t ≤ π :=
    (sub_le_self _ hr.2.2.1.le).trans hr.2.1.le
  refine ⟨lt_of_lt_of_le ((T_pos M).trans cert.x_star_regular.1) (le_add_of_nonneg_right hw.1),
    hp, ht.1, ht.2.trans ((cuts M).2.1.trans (cuts M).2.2), (cert.return_closed hw).hd, ?_, ?_⟩
  · change cos ((returnPoint P w).φ + (returnPoint P w).t) < h
    rw [returnPoint_v]
    exact hh.1
  · have hlast := hh.2
    rw [← returnPoint_u P (bStar M)] at hlast
    refine hlast.trans_le (cos_le_cos_of_nonneg_of_le_pi hu hu' ?_)
    rw [returnPoint_u, returnPoint_u]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hw.2 zero_le_two) _

theorem return_interior (hw : w ∈ Icc 0 (bStar M)) : (returnPoint P w).IsInterior :=
  cert.return_interior_at_height cert.return_height hw

theorem return_lower (hw : w ∈ Icc 0 (bStar M)) :
    coordsOfState (returnPoint P w) ∈ positiveLowerDomain M :=
  ⟨cert.return_closed hw, Ioo_subset_Ioc_self (cert.return_angle hw).2⟩

theorem return_face_at_height {h : ℝ} (hh : h ∈ returnHeights M)
    (hw : w ∈ Icc 0 (bStar M)) (hw' : w' ∈ Icc 0 (bStar M)) (hle : w ≤ w') :
    IsFaceStep {returnPoint P w with h := h} {returnPoint P w' with h := h} := by
  refine ⟨.inr (.inr (cert.return_interior_at_height hh hw)),
    .inr (.inr (cert.return_interior_at_height hh hw')), rfl, ?_⟩
  apply (face_width_iff (s := returnPoint P w) (r := returnPoint P w')).mpr
  rw [returnPoint_v, returnPoint_v, returnPoint_u, returnPoint_u]
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hle zero_le_two) _, le_rfl⟩

theorem return_face (hw : w ∈ Icc 0 (bStar M)) (hw' : w' ∈ Icc 0 (bStar M)) (hle : w ≤ w') :
    IsFaceStep (returnPoint P w) (returnPoint P w') :=
  cert.return_face_at_height cert.return_height hw hw' hle

theorem Kend_return (hw : w ∈ Icc 0 (bStar M)) :
    Kend P (returnPoint P w) = k P M.x_star (TStar M) := by
  have hx := cert.x_trial ⟨cert.x_trial_bounds.1.le, le_rfl⟩
  have hy := cert.y_trial ⟨le_rfl, cert.y_trial_bounds.1.le⟩
  have hb := hw.1.trans hw.2
  have h₁ := cert.return_face ⟨le_rfl, hb⟩ hw hw.1
  have h₂ := cert.return_face hw ⟨hb, le_rfl⟩ hw.2
  have he : Kend P (returnPoint P (bStar M)) = Kend P (returnPoint P 0) := by
    rw [cert.returnPoint_last, returnPoint_zero, Kend_reflectY P _,
      hx.price, hy.price, cert.k_join]
    exact hy.lower.1
  have h := cert.Kend_eq_between (.of_physical h₁) (.of_physical h₂)
    (.inl (cert.return_lower ⟨le_rfl, hb⟩).2.2)
    (by rw [returnPoint_alpha, returnPoint_alpha]) (by rw [returnPoint_alpha, returnPoint_alpha]) he
  rwa [returnPoint_zero, hx.price] at h

end EndRegionBounds
end DelaunayDirect.EndRegions
