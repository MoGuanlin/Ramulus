import DelaunayDirect.SignChanges.GridCover

namespace DelaunayDirect.SignChanges

open Real DirectModel Set Filter ProfileGrid
open scoped Topology

noncomputable section

variable {M : MatchingRootBounds} {P : ProfileBounds M} {r₁ a b : ℝ}
  {f K K₀ : ℝ → ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ
local notation "𝒟" => profileCandidates P r₁

variable (P r₁ a b K K₀) in
def ExitSupports : Prop :=
  ∀ t ∈ Ioo a b, K₀ t < K t → ∃ (A L : ℝ) (I₀ q : ℝ → ℝ),
    A ∈ Icc t F ∧ I₀ t < L ∧ AntitoneOn I₀ (Icc T F) ∧ (A = F → L ≤ I₀ F) ∧
    q t = K t ∧ (∀ᶠ z in 𝓝[>] t, q z ≤ K z) ∧ (A = t → MonotoneOn q (Icc a b)) ∧
    (t < A → A < F → ∃ (x : FacePoint) (u : ℝ) (m : ExitMode),
      x.A = A ∧ OuterData M P m x u ∧ x.stationary C u ∧
      HasDerivWithinAt q (x.E C t) (Ici t) t ∧
      (∀ Y ∈ Icc T F, L ≤ (𝒟).L x C u Y) ∧
      (∀ τ ∈ Icc T (π - (𝒟).b), ∃ z ≤ I₀ τ, IsLeast ((𝒟).W C x.φ u τ '' (𝒟).X τ) z) ∧
      (∀ σ ∈ Icc T (𝒟).b, IsLeast ((𝒟).W C x.φ (-u) σ '' (𝒟).X σ) (-I₀ (π - σ))))

theorem monotone_of_right_support (hc : ContinuousOn K (Icc a b))
    (hs : ∀ t ∈ Ioo a b, ∃ (q : ℝ → ℝ) (d : ℝ), q t = K t ∧
      (∀ᶠ z in 𝓝[>] t, q z ≤ K z) ∧ HasDerivWithinAt q d (Ici t) t ∧ 0 ≤ d) :
    MonotoneOn K (Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  have sub := Icc_subset_Icc hx.1 hy.2
  have hcl : x ∈ closure (Ioo x y) := by rw [closure_Ioo h.ne]; exact left_mem_Icc.mpr h.le
  refine ContinuousWithinAt.closure_le hcl ((hc x hx).mono (Ioo_subset_Icc_self.trans sub))
    (continuousWithinAt_const (b := K y)) ?_
  intro z hz
  have hsub : Icc z y ⊆ Icc a b := Icc_subset_Icc (hx.1.trans hz.1.le) hy.2
  apply neg_le_neg_iff.mp
  refine image_le_of_liminf_slope_right_le_deriv_boundary (hc.neg.mono hsub)
    (B := fun _ => -K z) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const t _ _) ?_ (right_mem_Icc.mpr hz.2.le)
  intro t ht ε hε
  obtain ⟨q, d, he, hb, hd, hp⟩ :=
    hs t ⟨(hx.1.trans_lt hz.1).trans_le ht.1, ht.2.trans_le hy.2⟩
  have hslope := hd.neg.liminf_right_slope_le ((neg_nonpos.mpr hp).trans_lt hε)
  refine (hslope.and_eventually (hb.and self_mem_nhdsWithin)).mono ?_
  rintro w ⟨hw, hq, htw⟩
  rw [slope_def_field, Pi.neg_apply, Pi.neg_apply, he] at hw
  rw [slope_def_field, Pi.neg_apply, Pi.neg_apply]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub (neg_le_neg hq) le_rfl)
    (sub_nonneg.mpr (mem_Ioi.mp htw).le)) hw

theorem ExitSupports.max_mono (hs : ExitSupports P r₁ a b K K₀)
    (n : SignChangeBounds) (h : IsCrossing P r₁) (hf : IsExitInverse T f)
    (sub : Icc a b ⊆ Icc T F) (hc : ContinuousOn K (Icc a b))
    (hc₀ : ContinuousOn K₀ (Icc a b)) (hm : MonotoneOn K₀ (Icc a b)) :
    MonotoneOn (fun t => max (K t) (K₀ t)) (Icc a b) := by
  apply monotone_of_right_support (hc.sup hc₀)
  intro t ht
  have hmid := Ioo_subset_Icc_self ht
  have near : ∀ᶠ z in 𝓝[>] t, z ∈ Icc a b := Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩
  rcases le_or_gt (K t) (K₀ t) with low | high
  · refine ⟨fun _ => K₀ t, 0, (max_eq_right low).symm, ?_, hasDerivWithinAt_const t _ (K₀ t), le_rfl⟩
    filter_upwards [near, self_mem_nhdsWithin] with z hz htz
    exact (hm hmid hz (mem_Ioi.mp htz).le).trans (le_max_right _ _)
  obtain ⟨A, L, I₀, q, hA, win, trial, top, eq, below, now, later⟩ := hs t ht high
  have htF := sub hmid
  have hF : A < F := hA.2.lt_of_ne fun e =>
    win.not_ge ((top e).trans (trial htF (right_mem_Icc.mpr (htF.1.trans htF.2)) htF.2))
  rw [max_eq_left high.le]
  rcases hA.1.eq_or_lt with hit | delay
  · refine ⟨fun _ => q t, 0, eq, ?_, hasDerivWithinAt_const t _ (q t), le_rfl⟩
    filter_upwards [near, below, self_mem_nhdsWithin] with z hz hz' htz
    exact ((now hit.symm hmid hz (mem_Ioi.mp htz).le).trans hz').trans (le_max_left _ _)
  obtain ⟨x, u, m, rfl, data, stat, dq, exits, pos, neg⟩ := later delay hF
  exact ⟨q, _, eq, below.mono (fun _ hb => hb.trans (le_max_left _ _)), dq,
    delayed_nonneg (n.delayedCover h hf) ⟨htF.1, delay.le⟩ hF.le data.exit data.equation
      data.orientation data.height ⟨m, data.slope⟩ stat (h.cut_lt_start n.steps n.clock).le
      trial win exits pos neg⟩

theorem equal_sign_middle (n : SignChangeBounds) (h : IsCrossing P r₁)
    (hf : IsExitInverse T f) (sub : Icc a b ⊆ Icc T F)
    (hc : ContinuousOn K (Icc a b)) (hc₀ : ContinuousOn K₀ (Icc a b))
    (hm : MonotoneOn K₀ (Icc a b)) (high : ExitSupports P r₁ a b K K₀)
    (low : ExitSupports P r₁ (π - b) (π - a) (fun t => -K (π - t)) (fun t => -K₀ (π - t))) :
    MonotoneOn K (Icc a b) := by
  have up := high.max_mono n h hf sub hc hc₀ hm
  have flip : MapsTo (fun t => π - t) (Icc (π - b) (π - a)) (Icc a b) :=
    fun _ ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have back : MapsTo (fun t => π - t) (Icc a b) (Icc (π - b) (π - a)) :=
    fun _ ht => ⟨sub_le_sub_left ht.2 _, sub_le_sub_left ht.1 _⟩
  have cs : Continuous (fun t : ℝ => π - t) := continuous_const.sub continuous_id
  have rev := low.max_mono n h hf (fun _ ht => by
      obtain ⟨ha, hb⟩ := sub (flip ht)
      constructor <;> linarith)
    (hc.neg.comp cs.continuousOn flip) (hc₀.neg.comp cs.continuousOn flip)
    (fun _ hx _ hy hxy => neg_le_neg (hm (flip hy) (flip hx) (sub_le_sub_left hxy π)))
  have down : MonotoneOn (fun t => min (K t) (K₀ t)) (Icc a b) := by
    intro x hx y hy hxy
    simpa only [sub_sub_cancel, max_neg_neg, neg_le_neg_iff] using
      rev (back hy) (back hx) (sub_le_sub_left hxy π)
  intro x hx y hy hxy
  rcases le_total (K x) (K₀ x) with hl | hl
  · exact (min_eq_left hl).ge.trans ((down hx hy hxy).trans (min_le_left _ _))
  rcases le_total (K₀ y) (K y) with hr | hr
  · exact (le_max_left _ _).trans ((up hx hy hxy).trans (max_eq_left hr).le)
  have hsub := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hxy ((hc.sub hc₀).mono hsub)
    (show (0 : ℝ) ∈ Icc (K y - K₀ y) (K x - K₀ x) from ⟨sub_nonpos.mpr hr, sub_nonneg.mpr hl⟩)
  exact (le_max_left _ _).trans ((up hx (hsub hz) hz.1).trans
    ((show max (K z) (K₀ z) ≤ min (K z) (K₀ z) by simp [sub_eq_zero.mp he]).trans
      ((down (hsub hz) hy hz.2).trans (min_le_left _ _))))

private theorem join_at (c : ℝ) (lo : MonotoneOn K (Icc a (min c b)))
    (hi : MonotoneOn K (Icc (max a c) b)) : MonotoneOn K (Icc a b) := by
  intro x hx y hy hxy
  rcases le_total y c with h | h
  · exact lo ⟨hx.1, le_min (hxy.trans h) hx.2⟩ ⟨hy.1, le_min h hy.2⟩ hxy
  rcases le_total c x with k | k
  · exact hi ⟨max_le hx.1 k, hx.2⟩ ⟨max_le hy.1 (k.trans hxy), hy.2⟩ hxy
  exact (lo ⟨hx.1, le_min k hx.2⟩ ⟨hx.1.trans k, le_min le_rfl (h.trans hy.2)⟩ k).trans
    (hi ⟨max_le (hx.1.trans k) le_rfl, h.trans hy.2⟩ ⟨max_le hy.1 h, hy.2⟩ h)

def MiddlePath (n : SignChangeBounds) (P : ProfileBounds M)
    (a b : ℝ) (K K₀ : ℝ → ℝ) : Prop :=
  let l := max a T
  let r := min F b
  let c := n.crossingPoint P
  ContinuousOn K (Icc l r) ∧ ContinuousOn K₀ (Icc l r) ∧ MonotoneOn K₀ (Icc l r) ∧
    ExitSupports P c l r K K₀ ∧
    ExitSupports P c (π - r) (π - l) (fun t => -K (π - t)) (fun t => -K₀ (π - t))

theorem equal_sign (n : SignChangeBounds) (P : ProfileBounds M) (hf : IsExitInverse T f)
    (ends : MonotoneOn K (Icc a b ∩ (Iic T ∪ Ici F)))
    (middle : MiddlePath n P a b K K₀) :
    MonotoneOn K (Icc a b) := by
  obtain ⟨hc, hc₀, hm, high, low⟩ := middle
  refine join_at T (ends.mono ?_) (join_at F ?_ (ends.mono ?_))
  · exact fun _ h => ⟨⟨h.1, h.2.trans (min_le_right _ _)⟩, .inl (h.2.trans (min_le_left _ _))⟩
  · exact equal_sign_middle n (n.isCrossing P) hf (Icc_subset_Icc (le_max_right _ _)
      (min_le_left _ _)) hc hc₀ hm high low
  · exact fun _ h => ⟨⟨le_trans (le_max_left _ _) ((le_max_left _ _).trans h.1), h.2⟩,
      .inr ((le_max_right _ _).trans h.1)⟩

end

end DelaunayDirect.SignChanges
