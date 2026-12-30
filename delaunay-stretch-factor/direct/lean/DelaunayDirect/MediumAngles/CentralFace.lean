import DelaunayDirect.MediumAngles.FaceSymmetry
import DelaunayDirect.MediumAngles.WFace

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {p q : PhysState} {t : ℝ}

def K₀ : PhysState → ℝ := uncorrectedK M.C_circ (b M) (WState P)
def I₀ : PhysState → ℝ := priceI M.C_circ (K₀ P)

theorem K₀_supplement : SupplementOdd (K₀ P) :=
  uncorrectedK_supplement _ (b_lt_P M).le _

theorem I₀_supplement : SupplementOdd (I₀ P) := priceI_supplement _ (K₀_supplement P)

theorem middle_subset_open (M : MatchingRootBounds) : Icc (T M) (F M) ⊆ Ioo 0 π := by
  have ht : 0 < T M := lt_trans (by norm_num) (T_bounds M).1
  exact Icc_subset_Ioo ht (sub_lt_self _ ht)

theorem middle_sin_pos (ht : t ∈ Icc (T M) (F M)) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi (middle_subset_open M ht).1 (middle_subset_open M ht).2

theorem signed_K₀_nonneg (hp : p.IsClosedPriced) (ht : p.t ∈ Icc (T M) (F M))
    (he : 0 ≤ p.e) : signedPrice M.C_circ (K₀ P) p = K₀ P p := by
  have hpos := (middle_sin_pos ht).trans_eq (e_eq_sin_of_nonneg hp he).symm
  simp [signedPrice, hpos.ne', he.not_gt]

theorem K₀_central (ht : p.t ∈ Icc (b M) (π - b M)) :
    K₀ P p = median (W P p.t p.alpha p.h) (polynomialK M.C_circ p)
      (-W P (π - p.t) p.alpha (-p.h)) := by
  rw [K₀, uncorrectedK, ite_eq_right ht.1.not_gt, ite_eq_right (le_sub_comm.mp ht.2).not_gt]
  rfl

theorem median_mono {x y z x' y' z' : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    median x y z ≤ median x' y' z' :=
  max_le_max (min_le_min hx hz) (min_le_min hy (max_le_max hx hz))

theorem median_eq_left {x y z : ℝ} (hy : y ≤ x) (hz : x ≤ z) : median x y z = x := by
  rw [median, min_eq_left hz, max_eq_right hz, min_eq_left (hy.trans hz), max_eq_left hy]

theorem median_eq_right {x y z : ℝ} (hx : x ≤ z) (hy : z ≤ y) : median x y z = z := by
  rw [median, min_eq_left hx, max_eq_right hx, min_eq_right hy, max_eq_right hx]

theorem monotoneOn_inter_glue {a c e : ℝ} {s : Set ℝ} {f : ℝ → ℝ} (hs : OrdConnected s)
    (hl : MonotoneOn f (Icc a c ∩ s)) (hr : MonotoneOn f (Icc c e ∩ s)) :
    MonotoneOn f (Icc a e ∩ s) := by
  rintro x ⟨⟨hax, hxe⟩, hx⟩ y ⟨⟨hay, hye⟩, hy⟩ hxy
  rcases le_total y c with h | h
  · exact hl ⟨⟨hax, hxy.trans h⟩, hx⟩ ⟨⟨hay, h⟩, hy⟩ hxy
  rcases le_total c x with g | g
  · exact hr ⟨⟨g, hxe⟩, hx⟩ ⟨⟨h, hye⟩, hy⟩ hxy
  have hc := hs.out hx hy (show c ∈ Icc x y from ⟨g, h⟩)
  exact (hl ⟨⟨hax, g⟩, hx⟩ ⟨⟨hax.trans g, le_rfl⟩, hc⟩ g).trans
    (hr ⟨⟨le_rfl, h.trans hye⟩, hc⟩ ⟨⟨h, hye⟩, hy⟩ h)

namespace CrossingSigns

variable (H : CrossingSigns M) (E : EndpointSigns M) (S : CentralSigns P)
include H

theorem K₀_T (he : p.e = sin p.t) (ht : p.t = T M) :
    K₀ P p = KEnd P p.φ (T M) p.h := by
  rw [K₀, uncorrectedK, ite_eq_left (ht.trans_lt H.T_lt_b), WState, PhysState.alpha,
    he, ht, sin_T, H.W_T P]

theorem K₀_F (he : p.e = sin p.t) (ht : p.t = F M) :
    K₀ P p = -KEnd P p.φ (T M) (-p.h) := by
  have hj := H.K₀_T P (p := supplement p) (by simpa only [supplement, sin_pi_sub] using he)
    (by simp only [supplement, ht, F, sub_sub_cancel])
  rw [K₀_supplement] at hj
  exact neg_eq_iff_eq_neg.mp hj

include S

theorem polynomialK_lt_W_b (hp : p.IsClosedPriced) (he : p.e = sin p.t) (ht : p.t = b M) :
    polynomialK M.C_circ p < W P p.t p.alpha p.h := by
  have hc := ((closedPriced_iff p).mp hp).1
  have hs : 0 < sin p.t := by
    rw [ht]
    exact central_sin_pos (left_mem_Icc.mpr (b_le_supplement M))
  obtain ⟨r, hr, hw, _⟩ := H.W_attained P p.t p.alpha p.h
  have hj := S.join _ hc.1 _ (abs_trialU_le hc hs) r hr
  dsimp only at hj
  rw [← ht, height_trialU hs.ne'] at hj
  rw [hw, middleCost, clippedX, H.dStar_central ht.ge hr, PhysState.alpha, he]
  exact hj

theorem neg_W_lt_polynomialK (hp : p.IsClosedPriced) (he : p.e = sin p.t) (ht : p.t = π - b M) :
    -W P (π - p.t) p.alpha (-p.h) < polynomialK M.C_circ p := by
  have hj := H.polynomialK_lt_W_b P S (supplement_closed hp)
    (by simpa only [supplement, sin_pi_sub] using he)
    (by simp only [supplement, ht, sub_sub_cancel])
  rw [polynomialK_supplement] at hj
  simpa only [neg_neg] using! neg_lt_neg hj

theorem K₀_central_mono (α h : ℝ) :
    MonotoneOn (fun t => K₀ P (facePoint α h t)) (Icc (b M) (π - b M) ∩ faceTimes α h) := by
  intro x hx y hy hxy
  dsimp only
  rw [K₀_central P (p := facePoint α h x) hx.1, K₀_central P (p := facePoint α h y) hy.1,
    alpha_facePoint, alpha_facePoint]
  refine median_mono ?_ ((S.polynomialK_strictMono α h).monotoneOn hx hy hxy) ?_
  · exact (H.W_central P hx.1.1 α h).trans_le (H.W_central P hy.1.1 α h).ge
  · exact neg_le_neg ((H.W_central P (le_sub_comm.mp hy.1.2) α (-h)).trans_le
      (H.W_central P (le_sub_comm.mp hx.1.2) α (-h)).ge)

include E

theorem K₀_lower (hp : p.IsClosedPriced) (he : p.e = sin p.t) (ht : p.t ≤ b M) :
    K₀ P p = W P p.t p.alpha p.h := by
  rcases ht.lt_or_eq with h | h
  · rw [K₀, uncorrectedK, ite_eq_left h]; rfl
  have hc : p.t ∈ Icc (b M) (π - b M) := ⟨h.ge, h.trans_le (b_le_supplement M)⟩
  rw [K₀_central P hc]
  exact median_eq_left (H.polynomialK_lt_W_b P S hp he h).le (H.W_lt_supplement P E hc _ _).le

theorem K₀_upper (hp : p.IsClosedPriced) (he : p.e = sin p.t) (ht : π - b M ≤ p.t) :
    K₀ P p = -W P (π - p.t) p.alpha (-p.h) := by
  have hb := (b_le_supplement M).trans ht
  rcases ht.lt_or_eq with h | h
  · rw [K₀, uncorrectedK, ite_eq_right hb.not_gt, ite_eq_left (sub_lt_comm.mp h)]; rfl
  have hc : p.t ∈ Icc (b M) (π - b M) := ⟨hb, h.ge⟩
  rw [K₀_central P hc]
  exact median_eq_right (H.W_lt_supplement P E hc _ _).le (H.neg_W_lt_polynomialK P S hp he h.symm).le

theorem K₀_face_mono (α h : ℝ) :
    MonotoneOn (fun t => K₀ P (facePoint α h t)) (Icc (T M) (F M) ∩ faceTimes α h) := by
  refine monotoneOn_inter_glue (c := b M) (faceTimes_ordConnected α h) ?_
    (monotoneOn_inter_glue (faceTimes_ordConnected α h) (H.K₀_central_mono P S α h) ?_)
  · intro x hx y hy hxy
    dsimp only
    rw [H.K₀_lower P E S (facePoint_closed hx.2) rfl hx.1.2,
      H.K₀_lower P E S (facePoint_closed hy.2) rfl hy.1.2, alpha_facePoint, alpha_facePoint]
    exact H.W_mono P α h hx.1 hy.1 hxy
  · intro x hx y hy hxy
    dsimp only
    rw [H.K₀_upper P E S (facePoint_closed hx.2) rfl hx.1.1,
      H.K₀_upper P E S (facePoint_closed hy.2) rfl hy.1.1, alpha_facePoint, alpha_facePoint]
    exact H.W_supplement_mono P α h hx.1 hy.1 hxy

theorem signed_K₀_face_le (hf : ClosedFace p q) (hp : p.t ≤ F M) (hq : T M ≤ q.t)
    (he : 0 < p.e * q.e) :
    signedPrice M.C_circ (K₀ P) q ≤ signedPrice M.C_circ (K₀ P) p :=
  signed_face_le_of_mono (H.K₀_face_mono P E S) (signed_K₀_nonneg P) hf hp hq he.le

end CrossingSigns

end

end DelaunayDirect.MediumAngles
