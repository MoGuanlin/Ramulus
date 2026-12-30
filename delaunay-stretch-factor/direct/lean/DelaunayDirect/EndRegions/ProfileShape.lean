import DelaunayDirect.EndRegions.ProfilePieces
import Mathlib.Order.Monotone.Union

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set
open scoped NNReal

lemma cuts (M : MatchingRootBounds) : -bCap < T M ∧ T M < F M ∧ F M < π := by
  unfold F bCap
  exact ⟨by linarith [M.hr0_bounds], by linarith [M.hr0_bounds, pi_gt_d4],
    by linarith [M.hr0_bounds]⟩

variable {M : MatchingRootBounds} (P : ProfileBounds M) {x : ℝ}

lemma B_antitone : AntitoneOn (B P) (Icc (T M) (F M)) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun _ hx => (B_hasDerivWithinAt P hx).continuousWithinAt)
    (fun _ hx => (B_hasDerivWithinAt P (interior_subset hx)).mono interior_subset)
    (fun _ hx => (B'_bounds P (interior_subset hx)).2)

lemma B_pos (hx : x ∈ Ico (-bCap) (F M)) : 0 < B P x := by
  rcases le_total x (T M) with h | h
  · rw [B_left P h, ← cos_abs x]
    have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
      (show bCap ≤ π by unfold bCap; linarith [pi_gt_d4])
      (abs_le.mpr ⟨hx.1, h.trans (T_bounds M).2.le⟩)
    have hb : 1013 / 1000 < M.C_circ * cos bCap := P.hcos_bcap
    linarith [mul_le_mul_of_nonneg_left hc (C_pos M).le]
  rcases le_total x P.R_zero with hr | hr
  · rw [B_regular P ⟨h, hr⟩]
    exact (P.hV_ext_reg.2 _ (mem_ext P ⟨h, hr⟩)).1
  rw [B_quad P ⟨hr, hx.2.le⟩, quad]
  have hw := sub_pos.mpr (R_lt_F P)
  refine mul_pos (by linarith [P.hVR_bounds]) (sub_pos.mpr ((div_lt_one (by positivity)).2 ?_))
  exact pow_lt_pow_left₀ (by linarith [hx.2]) (sub_nonneg.mpr hr) (by decide)

lemma B_nonneg (hx : -bCap ≤ x) : 0 ≤ B P x := by
  rcases lt_or_ge x (F M) with h | h
  · exact (B_pos P ⟨hx, h⟩).le
  exact (B_right P h).ge

lemma B_bounds (hx : x ∈ Icc (T M) (F M)) : 0 ≤ B P x ∧ B P x < 0.074 := by
  refine ⟨B_nonneg P ((cuts M).1.le.trans hx.1),
    (B_antitone P ⟨le_rfl, (cuts M).2.1.le⟩ hx hx.1).trans_lt ?_⟩
  rw [B_left P le_rfl]
  have ha : 0.73895 < M.a0 := by
    have h := M.hr0_bounds.2
    unfold r0_of P_pi2 at h
    linarith [pi_gt_d4]
  have hc : cos (T M) < 0.6738 := by
    have h := sin_sq_add_cos_sq (T M)
    rw [sin_T] at h
    by_contra! he
    nlinarith
  linarith [(C_bounds M).2, mul_lt_mul_of_pos_left hc (C_pos M)]

lemma G_strictMono : StrictMonoOn (G P) (Icc (T M) (F M)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun _ hx => (G_hasDerivWithinAt P hx).continuousWithinAt)
    (fun _ hx => (G_hasDerivWithinAt P (interior_subset hx)).mono interior_subset)
    (fun _ hx => by linarith [(G'_bounds P (interior_subset hx)).1])

lemma G_right (hx : F M ≤ x) : G P x = 1 - M.C_circ * cos x := by
  rw [G, G_of, B_right P hx, add_zero]

lemma G_hasDeriv_right (hx : x ∈ Icc (F M) π) :
    HasDerivWithinAt (G P) (M.C_circ * sin x) (Icc (F M) π) x := by
  have hd := ((hasDerivAt_cos x).const_mul M.C_circ).const_sub 1
  rw [mul_neg, neg_neg] at hd
  exact hd.hasDerivWithinAt.congr_of_mem (fun _ hy => G_right P hy.1) hx

lemma G_monotone : MonotoneOn (G P) (Icc (-bCap) π) := by
  obtain ⟨ht, htf, hf⟩ := cuts M
  have hl : MonotoneOn (G P) (Icc (-bCap) (T M)) := by
    intro x hx y hy _
    rw [G_left P hx.2, G_left P hy.2]
  have hr : MonotoneOn (G P) (Icc (F M) π) := by
    intro x hx y hy hxy
    rw [G_right P hx.1, G_right P hy.1]
    have hx0 : 0 ≤ x := by linarith [M.hr0_bounds, hx.1]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (cos_le_cos_of_nonneg_of_le_pi hx0 hy.2 hxy) (C_pos M).le)
  rw [← Icc_union_Icc_eq_Icc ht.le (htf.trans hf).le]
  apply hl.union_right _ (isGreatest_Icc ht.le) (isLeast_Icc (htf.trans hf).le)
  rw [← Icc_union_Icc_eq_Icc htf.le hf.le]
  exact (G_strictMono P).monotoneOn.union_right hr (isGreatest_Icc htf.le) (isLeast_Icc hf.le)

lemma G_pos (hx : x ∈ Ioc (T M) π) : 0 < G P x := by
  obtain ⟨ht, htf, hf⟩ := cuts M
  have hm := lt_min hx.1 htf
  rw [← G_left P (le_refl (T M))]
  exact ((G_strictMono P) ⟨le_rfl, htf.le⟩ ⟨hm.le, min_le_right _ _⟩ hm).trans_le
    (G_monotone P ⟨(ht.trans hm).le, (min_le_right _ _).trans hf.le⟩
      ⟨(ht.trans hx.1).le, hx.2⟩ (min_le_left _ _))

lemma G_nonneg (hx : x ≤ π) : 0 ≤ G P x := by
  rcases le_or_gt x (T M) with h | h
  · exact (G_left P h).ge
  exact (G_pos P ⟨h, hx⟩).le

private lemma lip_join {a b c : ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (hl : LipschitzOnWith K f (Icc a b)) (hr : LipschitzOnWith K f (Icc b c)) :
    LipschitzOnWith K f (Icc a c) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  wlog h : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y hy x hx (le_of_not_ge h)
  rcases le_total y b with h₁ | h₁
  · exact hl.dist_le_mul x ⟨hx.1, h.trans h₁⟩ y ⟨hy.1, h₁⟩
  rcases le_total b x with h₂ | h₂
  · exact hr.dist_le_mul x ⟨h₂, hx.2⟩ y ⟨h₂.trans h, hy.2⟩
  have he : dist x y = dist x b + dist b y := by
    simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h₁)]
    ring
  rw [he, mul_add]
  exact (dist_triangle _ (f b) _).trans (add_le_add
    (hl.dist_le_mul x ⟨hx.1, h₂⟩ b ⟨hx.1.trans h₂, le_rfl⟩)
    (hr.dist_le_mul b ⟨le_rfl, h₁.trans hy.2⟩ y ⟨h₁, hy.2⟩))

private lemma lip_of_deriv {a b : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (hb : ∀ x ∈ Icc a b, |d x| ≤ 1.6) : LipschitzOnWith (16 / 10) f (Icc a b) := by
  refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hd fun x hx => ?_
  rw [← NNReal.coe_le_coe]
  norm_num [Real.norm_eq_abs]
  linarith [hb x hx]

private lemma abs_C_sin (M : MatchingRootBounds) (x : ℝ) : |M.C_circ * sin x| ≤ 1.6 := by
  rw [abs_mul, abs_of_pos (C_pos M)]
  linarith [(C_bounds M).2, mul_le_mul_of_nonneg_left (abs_sin_le_one x) (C_pos M).le]

lemma B_lipschitz : LipschitzOnWith (16 / 10) (B P) (Icc (-bCap) π) := by
  apply lip_join (b := T M)
  · refine lip_of_deriv (d := fun x => M.C_circ * -sin x) (fun x hx => ?_) (fun x _ => ?_)
    · exact (((hasDerivAt_cos x).const_mul M.C_circ).sub_const 1).hasDerivWithinAt.congr_of_mem
        (fun _ hy => B_left P hy.2) hx
    · rw [mul_neg, abs_neg]
      exact abs_C_sin M x
  apply lip_join (b := F M)
  · exact lip_of_deriv (fun _ hx => B_hasDerivWithinAt P hx) fun _ hx =>
      abs_le.mpr (by constructor <;> linarith [B'_bounds P hx])
  exact LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => by
    rw [B_right P hx.1, B_right P hy.1, dist_self]
    positivity

lemma G_lipschitz : LipschitzOnWith (16 / 10) (G P) (Icc (-bCap) π) := by
  apply lip_join (b := T M)
  · exact LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => by
      rw [G_left P hx.2, G_left P hy.2, dist_self]
      positivity
  apply lip_join (b := F M)
  · exact lip_of_deriv (fun _ hx => G_hasDerivWithinAt P hx) fun _ hx =>
      abs_le.mpr (by constructor <;> linarith [G'_bounds P hx])
  exact lip_of_deriv (fun _ hx => G_hasDeriv_right P hx) fun x _ => abs_C_sin M x

lemma B_continuous : ContinuousOn (B P) (Icc (-bCap) π) := (B_lipschitz P).continuousOn
lemma G_continuous : ContinuousOn (G P) (Icc (-bCap) π) := (G_lipschitz P).continuousOn

lemma B_convex_regular : ConvexOn ℝ (Icc (T M) P.R_zero) (B P) := by
  have hv : StrictConvexOn ℝ (Icc (T M) P.R_zero) P.V_ext :=
    strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (fun _ hx => (V_hasDerivAt P (mem_ext P hx)).continuousAt.continuousWithinAt)
      (fun x hx => P.hV_ext_convex x (mem_ext P (interior_subset hx)))
  exact hv.convexOn.congr fun _ hx => (B_regular P hx).symm

lemma B_concave_quad : ConcaveOn ℝ (Icc P.R_zero (F M)) (B P) := by
  have hs := Icc_subset_Icc (T_lt_R P).le (le_refl (F M))
  have hd := interior_subset.trans hs
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (fun _ hx => ((B_hasDerivWithinAt P (hs hx)).mono hs).continuousWithinAt)
    (fun _ hx => (B_hasDerivWithinAt P (hd hx)).mono hd)
    (fun _ hx => (B'_hasDeriv_quad P (interior_subset hx)).mono interior_subset)
    (fun _ _ => neg_nonpos.mpr (curvature_bounds P).1.le)

lemma G_convex : ConvexOn ℝ (Icc (-bCap) (π - P.R_zero)) (G P) := by
  have ht : T M ≤ π - P.R_zero := by
    have h := R_lt_F P
    unfold F at h
    linarith
  have hp : π - P.R_zero ≤ π / 2 := by linarith [half_pi_lt_R P]
  have hc : ConcaveOn ℝ (Icc (T M) (π - P.R_zero)) cos :=
    strictConcaveOn_cos_Icc.concaveOn.subset
      (Icc_subset_Icc (by linarith [M.hr0_bounds, pi_pos]) hp) (convex_Icc _ _)
  have hr := hp.trans (half_pi_lt_R P).le
  have hg : ConvexOn ℝ (Icc (T M) (π - P.R_zero)) (G P) :=
    ((convexOn_const 1 (convex_Icc _ _)).sub (hc.smul (C_pos M).le)).add
      ((B_convex_regular P).subset (Icc_subset_Icc le_rfl hr) (convex_Icc _ _))
  let clip := fun x : ℝ => max (T M) x
  have him : clip '' Icc (-bCap) (π - P.R_zero) = Icc (T M) (π - P.R_zero) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨le_max_left _ _, max_le ht hx.2⟩
    · intro hy
      exact ⟨y, ⟨(cuts M).1.le.trans hy.1, hy.2⟩, max_eq_right hy.1⟩
  have hclip : ConvexOn ℝ (Icc (-bCap) (π - P.R_zero)) clip :=
    (convexOn_const _ (convex_Icc _ _)).sup (convexOn_id (convex_Icc _ _))
  refine ConvexOn.congr (f := G P ∘ clip) (ConvexOn.comp ?_ hclip ?_) ?_
  · rwa [him]
  · rw [him]
    exact (G_strictMono P).monotoneOn.mono (Icc_subset_Icc le_rfl (hr.trans (R_lt_F P).le))
  · intro x _
    rcases le_total x (T M) with h | h
    · simp only [Function.comp_apply, clip, max_eq_left h, G_left P le_rfl, G_left P h]
    · simp only [Function.comp_apply, clip, max_eq_right h]

end DelaunayDirect.EndRegions
