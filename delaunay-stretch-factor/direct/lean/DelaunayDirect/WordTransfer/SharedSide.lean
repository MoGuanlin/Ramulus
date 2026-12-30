import DelaunayDirect.WordTransfer.SideOrder
import DelaunayDirect.WordTransfer.SideState

namespace DelaunayDirect.WordTransfer.QueryFrame.CrossedSide.Incident

open DirectModel Real

noncomputable section

variable {F : QueryFrame} {s : F.CrossedSide} {L R : Triangle}
  (hL : s.Incident L) (hR : s.Incident R) {C fA fB : ℝ}

include hL hR

theorem trial_of_ξ_le (hξ : s.ξ L ≤ s.ξ R) (hf : |fA - fB| ≤ dist s.A s.B) :
    IsTrialStep L.circumdisk.radius R.circumdisk.radius
      (s.state L fA fB) (s.state R fA fB) :=
  ⟨L.circumdisk.radius_pos, R.circumdisk.radius_pos,
    hL.state_isInterior hf, hR.state_isInterior hf, rfl,
    (hL.ξ_le_iff_t_le hR).mp hξ, hL.angle.2.2.trans hR.angle.2.2.symm,
    (s.weight_mul_e L fA fB).trans (s.weight_mul_e R fA fB).symm,
    (hL.weight_mul_height_residual fA fB).trans (hR.weight_mul_height_residual fA fB).symm⟩

theorem trialMu_eq (fA fB : ℝ) :
    trialMu L.circumdisk.radius R.circumdisk.radius (s.state L fA fB) (s.state R fA fB) =
      s.ξ R - s.ξ L := by
  change L.circumdisk.radius * cos (s.t L) - R.circumdisk.radius * cos (s.t R) = _
  rw [hL.angle.2.1, hR.angle.2.1, neg_sub_neg]

theorem center_X_sub (fA fB : ℝ) :
    F.X R.circumdisk.center - F.X L.circumdisk.center =
      trialMu L.circumdisk.radius R.circumdisk.radius
        (s.state L fA fB) (s.state R fA fB) * sin s.φ := by
  rw [hL.trialMu_eq hR, hR.center_X, hL.center_X, add_sub_add_left_eq_sub, sub_mul]

theorem value_sub_value (C fA fB : ℝ) :
    s.value C L fA fB - s.value C R fA fB =
      L.circumdisk.radius * H C (s.state L fA fB) -
      R.circumdisk.radius * H C (s.state R fA fB) +
      C * trialMu L.circumdisk.radius R.circumdisk.radius
        (s.state L fA fB) (s.state R fA fB) * sin s.φ := by
  rw [mul_assoc C, ← hL.center_X_sub hR]
  unfold value incidenceValue
  ring

theorem value_le_of_ξ_le (hpass : ∀ W : PhysWord, W.PassesAt C)
    (hξ : s.ξ L ≤ s.ξ R) (hf : |fA - fB| ≤ dist s.A s.B) :
    s.value C R fA fB ≤ s.value C L fA fB := by
  have h := H_trial hpass (hL.trial_of_ξ_le hR hξ hf)
  rw [neg_mul, neg_mul, neg_add_eq_sub] at h
  rw [← sub_nonneg, hL.value_sub_value hR, sub_add_eq_add_sub, sub_nonneg]
  exact sub_le_iff_le_add.mp h

theorem value_le_of_section {S : Finset Pt} {𝒟 : DelaunayTriangulation S}
    {f : S → ℝ} {P Q : Pt} (hpass : ∀ W : PhysWord, W.PassesAt C) (hf : EdgeLabels 𝒟 f)
    (hl : L ∈ 𝒟.triangles) (hr : R ∈ 𝒟.triangles) (hp : Wbtw ℝ s.A P s.B)
    (hq : Q ∈ R.region) (hy : F.Y P = F.Y Q) (hx : F.X P < F.X Q) :
    let A : S := ⟨s.A, 𝒟.vertices_subset L hl hL.upper⟩
    let B : S := ⟨s.B, 𝒟.vertices_subset L hl hL.lower⟩
    s.value C R (f A) (f B) ≤ s.value C L (f A) (f B) := by
  intro A B
  exact hL.value_le_of_ξ_le hR hpass (hL.ξ_le_of_section hR hl hr hp hq hy hx)
    (hf.on_triangle hl (A := A) (B := B) hL.upper hL.lower)

theorem identity_of_ξ_eq (hξ : s.ξ L = s.ξ R) (fA fB : ℝ) :
    L.circumdisk.radius = R.circumdisk.radius ∧ s.state L fA fB = s.state R fA fB ∧
      trialMu L.circumdisk.radius R.circumdisk.radius (s.state L fA fB) (s.state R fA fB) = 0 := by
  have hw : L.circumdisk.radius = R.circumdisk.radius := by
    rw [← sq_eq_sq₀ L.circumdisk.radius_pos.le R.circumdisk.radius_pos.le,
      hL.radius_sq, hR.radius_sq, hξ]
  refine ⟨hw, ?_, ?_⟩
  · rw [state, state, t, t, hξ, hw, (hL.ξ_eq_iff_center_eq hR).mp hξ]
  · rw [hL.trialMu_eq hR, hξ, sub_self]

theorem value_eq_of_ξ_eq (hξ : s.ξ L = s.ξ R) (C fA fB : ℝ) :
    s.value C R fA fB = s.value C L fA fB := by
  obtain ⟨hw, hs, hμ⟩ := hL.identity_of_ξ_eq hR hξ fA fB
  rw [eq_comm, ← sub_eq_zero, hL.value_sub_value hR, hμ, hs, hw, sub_self,
    mul_zero, zero_mul, add_zero]

theorem value_eq_of_cocircular {D : Pt} (hd : D ∈ R.vertices) (ha : D ≠ s.A) (hb : D ≠ s.B)
    (hc : D ∈ L.circumdisk.circle) (C fA fB : ℝ) :
    s.value C R fA fB = s.value C L fA fB := by
  have hn := hR.normal_ne_zero_of_third hd ha hb
  exact hL.value_eq_of_ξ_eq hR ((hL.ξ_eq_iff_mem_circle hR (R.on_circle hd) hn).mpr hc) C fA fB

end

end DelaunayDirect.WordTransfer.QueryFrame.CrossedSide.Incident
