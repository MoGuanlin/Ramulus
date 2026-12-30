import DelaunayDirect.EndRegions.CutMargin

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} {P : ProfileBounds M} {s r : PhysState}

namespace Cut

lemma common_angle {x y a α β : ℝ} (h : |y - x| ≤ 2 * a)
    (hα : |α - x| ≤ a) (hβ : |β - y| ≤ a) :
    ∃ ψ ∈ uIcc α β, |ψ - x| ≤ a ∧ |ψ - y| ≤ a := by
  rw [abs_sub_comm, mem_Icc_iff_abs_le] at hα hβ
  obtain ⟨hl, hr⟩ := abs_le.mp h
  let l := max (x - a) (y - a)
  have hx : l ≤ x + a := max_le (hα.1.trans hα.2) (by linarith only [hr])
  have hy : l ≤ y + a := max_le (by linarith only [hl]) (hβ.1.trans hβ.2)
  have hu : l ≤ max α β :=
    max_le (hα.1.trans (le_max_left _ _)) (hβ.1.trans (le_max_right _ _))
  refine ⟨max l (min α β), ⟨le_max_right _ _, max_le hu min_le_max⟩, ?_, ?_⟩
  · rw [abs_sub_comm, mem_Icc_iff_abs_le]
    exact ⟨(le_max_left _ _).trans (le_max_left _ _), max_le hx ((min_le_left _ _).trans hα.2)⟩
  rw [abs_sub_comm, mem_Icc_iff_abs_le]
  exact ⟨(le_max_right _ _).trans (le_max_left _ _), max_le hy ((min_le_right _ _).trans hβ.2)⟩

lemma label_cost {α β ψ : ℝ} (h : ψ ∈ uIcc α β) :
    |ψ - α| + |ψ - β| = |β - α| := by
  rcases mem_uIcc.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonpos (sub_nonpos.mpr hr),
      abs_of_nonneg (sub_nonneg.mpr (hl.trans hr))]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr hr), abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_nonpos (sub_nonpos.mpr (hl.trans hr))]
  ring

def relabel (s : PhysState) (ψ : ℝ) : PhysState := {s with e := ψ - s.φ}

lemma relabel_alpha (s : PhysState) (ψ : ℝ) : (relabel s ψ).alpha = ψ := by
  simp [relabel, PhysState.alpha]

theorem relabel_face (hf : IsClosedFace s r) (hs : s.t = F M) (hr : r.t = T M) :
    ∃ ψ : ℝ, IsClosedFace (relabel s ψ) (relabel r ψ) ∧
      |(relabel s ψ).e - s.e| + |(relabel r ψ).e - r.e| = |r.alpha - s.alpha| := by
  have he : sin s.t = sin r.t := by rw [hs, hr, F, sin_pi_sub]
  have hw := hf.width
  rw [hs, hr, width, ← hr] at hw
  have hα : |s.alpha - s.φ| ≤ sin r.t := by
    rw [PhysState.alpha, add_sub_cancel_left, ← he]
    exact hf.src.hd
  have hβ : |r.alpha - r.φ| ≤ sin r.t := by
    rw [PhysState.alpha, add_sub_cancel_left]
    exact hf.dst.hd
  obtain ⟨ψ, hψ, hx, hy⟩ := common_angle hw hα hβ
  refine ⟨ψ, ⟨⟨hf.src.hφ, hf.src.ht, hx.trans_eq he.symm, hf.src.hh⟩,
    ⟨hf.dst.hφ, hf.dst.ht, hy, hf.dst.hh⟩, hf.height_eq, hf.width⟩, ?_⟩
  simpa only [relabel, PhysState.alpha, sub_add_eq_sub_sub] using label_cost hψ

end Cut

open Cut

theorem EndRegionBounds.Kend_face_cuts (cert : EndRegionBounds M P)
    (hf : IsClosedFace s r) (hs : s.t = F M) (hr : r.t = T M) :
    Kend P r - Kend P s ≤ |r.alpha - s.alpha| := by
  obtain ⟨ψ, hf', hcost⟩ := relabel_face hf hs hr
  have hmid := cert.Kend_cut_fixed_alpha hf' hs hr (by rw [relabel_alpha, relabel_alpha])
  have hsrc := cert.Kend_label_bound hf.src hf'.src rfl rfl rfl (.inr hs.ge)
  have hdst := cert.Kend_label_bound hf.dst hf'.dst rfl rfl rfl (.inl hr.le)
  linarith only [hmid, hcost, (abs_le.mp hsrc).2, (abs_le.mp hdst).1]

end DelaunayDirect.EndRegions
