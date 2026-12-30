import DelaunayChains.SignedPotential.Dual
import Mathlib.Algebra.Order.Interval.Set.Group

namespace DelaunayChains.SignedPotential

open ODEModel Set

noncomputable section

variable {S : ShootingBounds} (B : BoxBounds S) {x c z : ℝ}

def B_o (x z : ℝ) : ℝ :=
  if z ≤ 0 then S.R_dual B.b_zero (-z)
  else -z - (1 - x ^ 3) * S.D_dual B.b_zero z

def f (c z : ℝ) : ℝ :=
  if c ≤ 0 then B_o B (-c) z else -B_o B c (-z)

theorem B_o_of_nonpos (x : ℝ) (hz : z ≤ 0) : B_o B x z = S.R_dual B.b_zero (-z) :=
  ite_eq_left hz

theorem B_o_zero (x : ℝ) : B_o B x 0 = 0 := by
  rw [B_o_of_nonpos B x le_rfl, neg_zero, R_dual_zero B]

theorem B_o_of_nonneg (x : ℝ) (hz : 0 ≤ z) :
    B_o B x z = -z - (1 - x ^ 3) * S.D_dual B.b_zero z := by
  rcases hz.eq_or_lt with rfl | hz
  · simp [B_o_zero, D_dual_zero]
  exact ite_eq_right hz.not_ge

theorem B_o_zero_neg (z : ℝ) : B_o B 0 (-z) = -B_o B 0 z := by
  rcases le_total z 0 with hz | hz
  · rw [B_o_of_nonneg B 0 (neg_nonneg.mpr hz), B_o_of_nonpos B 0 hz,
      ShootingBounds.D_dual]
    ring
  rw [B_o_of_nonpos B 0 (neg_nonpos.mpr hz), B_o_of_nonneg B 0 hz, neg_neg,
    ShootingBounds.D_dual]
  ring

theorem f_of_nonpos (hc : c ≤ 0) (z : ℝ) : f B c z = B_o B (-c) z :=
  ite_eq_left hc

theorem f_of_nonneg (hc : 0 ≤ c) (z : ℝ) : f B c z = -B_o B c (-z) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [f_of_nonpos B le_rfl, neg_zero, B_o_zero_neg, neg_neg]
  exact ite_eq_right hc.not_ge

theorem f_neg_neg (c z : ℝ) : f B (-c) (-z) = -f B c z := by
  rcases le_total c 0 with hc | hc
  · rw [f_of_nonneg B (neg_nonneg.mpr hc), f_of_nonpos B hc, neg_neg]
  rw [f_of_nonpos B (neg_nonpos.mpr hc), f_of_nonneg B hc, neg_neg, neg_neg]

theorem contDiffOn_B_o_lower :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => B_o B p.1 p.2) (Icc 0 1 ×ˢ Icc (-1) 0) := by
  refine ((contDiffOn_R_dual B).comp contDiffOn_snd.neg ?_).congr
    (fun p hp => B_o_of_nonpos B p.1 hp.2.2)
  intro p hp
  apply unit_subset_heightRange
  simpa only [neg_mem_Icc_iff, neg_zero] using hp.2

theorem contDiffOn_B_o_upper :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => B_o B p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => S.D_dual B.b_zero p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (contDiffOn_D_dual B).comp contDiffOn_snd fun _ hp => unit_subset_heightRange S hp.2
  exact (contDiffOn_snd.neg.sub (((contDiffOn_const (c := (1 : ℝ))).sub
    (contDiffOn_fst.pow 3)).mul hd)).congr fun p hp => B_o_of_nonneg B p.1 hp.2.1

theorem continuousOn_B_o :
    ContinuousOn (fun p : ℝ × ℝ => B_o B p.1 p.2) (Icc 0 1 ×ˢ Icc (-1) 1) := by
  rw [← Icc_union_Icc_eq_Icc neg_one_lt_zero.le zero_le_one, prod_union]
  exact (contDiffOn_B_o_lower B).continuousOn.union_of_isClosed
    (contDiffOn_B_o_upper B).continuousOn (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)

theorem contDiffOn_f_pieces {J : Set ℝ} (hJ : J = Icc (-1) 0 ∨ J = Icc 0 1) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f B p.1 p.2) (Icc (-1) 0 ×ˢ J) ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f B p.1 p.2) (Icc 0 1 ×ˢ J) := by
  have piece : ∀ K : Set ℝ, K = Icc (-1) 0 ∨ K = Icc 0 1 →
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => B_o B p.1 p.2) (Icc 0 1 ×ˢ K) := by
    rintro _ (rfl | rfl)
    · exact contDiffOn_B_o_lower B
    exact contDiffOn_B_o_upper B
  constructor
  · refine ((piece J hJ).comp (contDiffOn_fst.neg.prodMk contDiffOn_snd) ?_).congr
      (fun p hp => f_of_nonpos B hp.1.2 p.2)
    exact fun _ hp => ⟨by simpa only [neg_mem_Icc_iff, neg_zero] using hp.1, hp.2⟩
  have hneg : Neg.neg ⁻¹' J = Icc (-1) 0 ∨ Neg.neg ⁻¹' J = Icc 0 1 := by
    rcases hJ with rfl | rfl
    · right; ext; simp
    left; ext; simp
  refine ((piece _ hneg).comp (contDiffOn_fst.prodMk contDiffOn_snd.neg) ?_).neg.congr
    (fun p hp => f_of_nonneg B hp.1.1 p.2)
  exact fun p hp => ⟨hp.1, by simpa only [mem_preimage, neg_neg] using hp.2⟩

theorem continuousOn_f :
    ContinuousOn (fun p : ℝ × ℝ => f B p.1 p.2) (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  have half (a b : ℝ) (h : Icc a b = Icc (-1) 0 ∨ Icc a b = Icc 0 1) :
      ContinuousOn (fun p : ℝ × ℝ => f B p.1 p.2) (Icc (-1) 1 ×ˢ Icc a b) := by
    rw [← Icc_union_Icc_eq_Icc neg_one_lt_zero.le zero_le_one, union_prod]
    obtain ⟨hl, hr⟩ := contDiffOn_f_pieces B h
    exact hl.continuousOn.union_of_isClosed hr.continuousOn
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  have h := (half (-1) 0 (.inl rfl)).union_of_isClosed (half 0 1 (.inr rfl))
    (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  rwa [← prod_union, Icc_union_Icc_eq_Icc neg_one_lt_zero.le zero_le_one] at h

theorem bounded_B_o :
    ∃ K : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |B_o B x z| ≤ K := by
  obtain ⟨K, h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_B_o B)
  exact ⟨K, fun x hx z hz => by simpa only [Real.norm_eq_abs] using h (x, z) ⟨hx, hz⟩⟩

theorem bounded_f :
    ∃ K : ℝ, ∀ c ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f B c z| ≤ K := by
  obtain ⟨K, h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_f B)
  exact ⟨K, fun c hc z hz => by simpa only [Real.norm_eq_abs] using h (c, z) ⟨hc, hz⟩⟩

def B_o_x (x z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else 3 * x ^ 2 * S.D_dual B.b_zero z

theorem B_o_x_of_nonpos (x : ℝ) (hz : z ≤ 0) : B_o_x B x z = 0 :=
  ite_eq_left hz

theorem B_o_x_of_nonneg (x : ℝ) (hz : 0 ≤ z) :
    B_o_x B x z = 3 * x ^ 2 * S.D_dual B.b_zero z := by
  rcases hz.eq_or_lt with rfl | h
  · simp [B_o_x, D_dual_zero]
  exact ite_eq_right h.not_ge

theorem hasDerivAt_B_o_x (x z : ℝ) :
    HasDerivAt (fun y => B_o B y z) (B_o_x B x z) x := by
  by_cases hz : z ≤ 0
  · simp only [B_o, B_o_x, ite_eq_left hz]
    exact hasDerivAt_const _ _
  simp only [B_o, B_o_x, ite_eq_right hz]
  refine (((((hasDerivAt_id' x).fun_pow 3).const_sub 1).mul_const
    (S.D_dual B.b_zero z)).const_sub (-z)).congr_deriv ?_
  norm_num

theorem B_o_x_nonneg (x : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : 0 ≤ B_o_x B x z := by
  rcases le_total z 0 with h | h
  · exact (B_o_x_of_nonpos B x h).ge
  rw [B_o_x_of_nonneg B x h]
  exact mul_nonneg (by positivity) (D_dual_nonneg B ⟨h, hz.2⟩)

def f_c (c z : ℝ) : ℝ :=
  if c ≤ 0 then -B_o_x B (-c) z else -B_o_x B c (-z)

theorem f_c_of_nonpos (hc : c ≤ 0) (z : ℝ) : f_c B c z = -B_o_x B (-c) z :=
  ite_eq_left hc

theorem f_c_of_nonneg (hc : 0 ≤ c) (z : ℝ) : f_c B c z = -B_o_x B c (-z) := by
  rcases hc.eq_or_lt with rfl | h
  · simp [f_c, B_o_x]
  exact ite_eq_right h.not_ge

theorem hasDerivAt_f_c (c z : ℝ) : HasDerivAt (fun y => f B y z) (f_c B c z) c := by
  have hl (hc : c ≤ 0) : HasDerivWithinAt (fun y => f B y z) (f_c B c z) (Iic 0) c := by
    rw [f_c_of_nonpos B hc]
    exact (((hasDerivAt_B_o_x B (-c) z).comp c (hasDerivAt_neg c)).congr_deriv
      (mul_neg_one _)).hasDerivWithinAt.congr_of_mem (fun _ hy => f_of_nonpos B hy z) hc
  have hr (hc : 0 ≤ c) : HasDerivWithinAt (fun y => f B y z) (f_c B c z) (Ici 0) c := by
    rw [f_c_of_nonneg B hc]
    exact (hasDerivAt_B_o_x B c (-z)).neg.hasDerivWithinAt.congr_of_mem
      (fun _ hy => f_of_nonneg B hy z) hc
  rcases lt_trichotomy c 0 with h | rfl | h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using (hl le_rfl).union (hr le_rfl)
  exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

theorem f_c_nonpos (c : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : f_c B c z ≤ 0 := by
  unfold f_c
  split
  · exact neg_nonpos.mpr (B_o_x_nonneg B _ hz)
  exact neg_nonpos.mpr (B_o_x_nonneg B _ (by simpa only [neg_mem_Icc_iff, neg_neg] using hz))

theorem antitone_f (hz : z ∈ Icc (-1 : ℝ) 1) : Antitone (fun c => f B c z) :=
  antitone_of_hasDerivAt_nonpos (fun c => hasDerivAt_f_c B c z) fun c => f_c_nonpos B c hz

end

end DelaunayChains.SignedPotential
