import DelaunayDirect.MediumAngles.ExitFace
import DelaunayDirect.SignChanges.GridCover

namespace DelaunayDirect.PriceBridge

open DirectModel MediumAngles SignChanges Real Set

noncomputable section

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ u t A y g : ℝ}

local notation "𝒟" => profileCandidates P (r₁ M)

private theorem crossing_endpoints :
    ProfileGrid.crossingBox.lo = gridLo ∧ ProfileGrid.crossingBox.hi = gridHi := by
  rw [ProfileGrid.crossingBox_raw]
  norm_num [ExitInterval.raw, ExitInterval.grid, gridLo, gridHi]

include P in
theorem crossingSigns_of_cert (n : SignChangeBounds) : CrossingSigns M := by
  have hs := (ProfileGrid.crossing_signs P n.steps n.clock n.crossing).2
  have agree : EqOn (M.beta_fam M.C_circ) P.beta_ext ProfileGrid.crossingBox.carrier := by
    intro r hr
    have h := ProfileGrid.crossingBox_subset hr
    exact ProfileGrid.beta_agree P ⟨M.hr0_bounds.2.le.trans (le_trans (by norm_num) h.1.le),
      h.2.le.trans (by norm_num)⟩
  have ho := ProfileGrid.crossingBox_bounds.2.1.le
  rw [← agree (left_mem_Icc.mpr ho), ← agree (right_mem_Icc.mpr ho),
    crossing_endpoints.1, crossing_endpoints.2] at hs
  exact ⟨hs.1, hs.2⟩

theorem crossingPoint_eq (n : SignChangeBounds) : n.crossingPoint P = r₁ M := by
  have h := n.isCrossing P
  have hr : n.crossingPoint P ∈ Icc (T M) (135 / 100) :=
    ⟨h.domain.1, h.domain.2.trans (by norm_num)⟩
  have he : beta M (n.crossingPoint P) = T M := (ProfileGrid.beta_agree P hr).trans h.eq
  rw [r₁, ← he, crossing_beta M ⟨(T_mem_domR M).1.trans hr.1, hr.2⟩]

theorem candidates_b : (𝒟).b = b M :=
  (ProfileGrid.beta_agree P (left_mem_Icc.mpr (T_mem_domR M).2)).symm

theorem candidates_X (t : ℝ) : (𝒟).X t = trialX M t := by
  change Icc (T M + sin (min t (𝒟).b)) (F M + sin (T M)) = trialX M t
  rw [candidates_b, sin_T, trialX]

theorem frozenD_eq_d (H : CrossingSigns M) {r : ℝ} (hr : T M ≤ r) :
    frozenD P.beta_ext (T M) (r₁ M) r = d M r := by
  rcases le_or_gt r (r₁ M) with hl | hu
  · rw [frozenD, ite_eq_left hl, d, min_eq_left hl]
    exact (ProfileGrid.beta_agree P ⟨hr, (H.free_subset ⟨hr, hl⟩).2⟩).symm
  · rw [frozenD, ite_eq_right hu.not_ge, H.d_fixed hu.le]

theorem candidates_k (H : CrossingSigns M) (hc : ProfileGrid.IsCrossing P (r₁ M))
    (ht : T M ≤ t) : EqOn ((𝒟).k t) (kt P t) (trialX M t) := by
  intro x hx
  rw [trialX, ← H.clippedX_image ht] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  have he := hc.price ht r hr
  change (𝒟).k t (r + sin (min t (frozenD P.beta_ext (T M) (r₁ M) r))) =
    rawK M.C_circ (B P) (min t (frozenD P.beta_ext (T M) (r₁ M) r)) r at he
  rw [frozenD_eq_d P H hr.1] at he
  rw [H.kt_clippedX P ht hr]
  exact he

theorem candidates_W (H : CrossingSigns M) (hc : ProfileGrid.IsCrossing P (r₁ M))
    (φ u : ℝ) (ht : T M ≤ t) :
    EqOn ((𝒟).W M.C_circ φ u t) (trialCandidate P φ u t) (trialX M t) := by
  intro x hx
  rw [Candidates.W, candidates_k P H hc ht hx, wQuotient, trialCandidate, tiltI, trialHeight]
  ring

theorem exitAngle_isExitInverse (M : MatchingRootBounds) : IsExitInverse (T M) (exitAngle M) where
  value _ hA := exitAngle_mem hA
  equation _ hA := exitAngle_eq hA
  df _ hA := exitAngle_hasDerivWithinAt hA
  slope _ hA := ⟨(exitSlope_pos hA).le, exitSlope_le_one hA⟩

theorem exitSlope_of_incident (hy : y ∈ Ioc (T M) π) (hg : IsExitSlope P φ u A y g) :
    ∃ gg, ExitSlope M.C_circ (T M) P.R_zero (F M) P.V_ext y (G P y) g gg := by
  rcases lt_trichotomy y (F M) with hl | rfl | hu
  · have hm : y ∈ Icc (T M) (F M) := ⟨hy.1.le, hl.le⟩
    obtain ⟨q, hq⟩ := ProfileGrid.exists_middle_curvature P hm
    rw [hg.eq_of_hasDerivAt ((ProfileGrid.dProfileG P hm).hasDerivAt (Icc_mem_nhds hy.1 hl))]
    exact ⟨some q, .middle, hq⟩
  · exact ⟨none, .clip, (ProfileGrid.modeSlope_G_clip_iff P).mpr hg.incident⟩
  · rw [hg.above_F hu, G, B_zero P hu.le, add_zero]
    exact ⟨_, .upper, .upper ⟨hu.le, hy.2⟩⟩

def exitPoint (φ A y g : ℝ) (gg : Option ℝ) : FacePoint :=
  ⟨A, exitAngle M A, y, φ, G P y, g, gg⟩

theorem exitPoint_stationary (gg : Option ℝ) (hy : IsExitMin P φ u A y)
    (hg : IsExitSlope P φ u A y g) (hH : exitH P φ A y g = 0) :
    (exitPoint P φ A y g gg).stationary M.C_circ u :=
  ⟨le_sub_iff_add_le.mp hy.1.2, hg.stationary, hH⟩

theorem exitPoint_E (φ t A y g : ℝ) (gg : Option ℝ) :
    (exitPoint P φ A y g gg).E M.C_circ t = exitE P φ t A y g := by
  rw [exitE, exitZ, cot_eq_cos_div_sin]
  rfl

theorem candidates_L (φ u y g : ℝ) (gg : Option ℝ) (hA : A ∈ Icc (T M) (F M)) (Y : ℝ) :
    (𝒟).L (exitPoint P φ A y g gg) M.C_circ u Y = exitCandidate P φ u A Y := by
  rw [exitCandidate_eq P φ u Y hA, exitD_eq, exitCoord_involutive M A Y, cot_eq_cos_div_sin]
  rfl

theorem exitL_le_candidates (φ u y g : ℝ) (gg : Option ℝ) (hA : A ∈ Icc (T M) (F M)) :
    ∀ Y ∈ Icc (T M) (F M), exitL P φ u A ≤ (𝒟).L (exitPoint P φ A y g gg) M.C_circ u Y := by
  intro Y hY
  rw [candidates_L P φ u y g gg hA]
  have hf := (exitAngle_mem hA).2
  have hy : Y ∈ exitInterval M A := Icc_subset_Icc hf (sub_le_sub_left hf π) hY
  exact (exitL_isLeast P φ u hA).2 (mem_image_of_mem _ hy)

end

end DelaunayDirect.PriceBridge
