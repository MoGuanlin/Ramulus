import DelaunayDirect.EndRegions.TableInitial
import DelaunayDirect.EndRegions.TableMatch

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds}

namespace SignedTable

abbrev bStar (M : MatchingRootBounds) := π - M.x_star - M.y_star
abbrev TStar (M : MatchingRootBounds) := T_b (bStar M)
abbrev RStar (M : MatchingRootBounds) := R_b (bStar M)

lemma TStar_sub_RStar (M : MatchingRootBounds) : TStar M - RStar M = bStar M :=
  add_sub_cancel_right _ _

theorem beta_strictAntiOn (M : MatchingRootBounds) : StrictAntiOn (beta M) domR := by
  have hd (r : ℝ) (hr : r ∈ domR) : deriv (beta M) r < 0 := (M.hbeta_deriv r hr).1
  exact strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun r hr => (differentiableAt_of_deriv_ne_zero (hd r hr).ne).continuousAt.continuousWithinAt)
    (fun r hr => hd r (interior_subset hr))

end SignedTable

open SignedTable

namespace EndRegionBounds

variable {P : ProfileBounds M} (cert : EndRegionBounds M P)
include cert

theorem return_bounds :
    M.y_star ∈ Ioo 1.17180 1.17182 ∧ TStar M ∈ Ioo 0.71224 0.71227 ∧
      RStar M ∈ Ioo 0.029354 0.029361 := by
  obtain ⟨_, _, contact, hy, hd, _⟩ := cert.closed_strip
  obtain ⟨_, ht, hy'⟩ := contact_coordinates contact.hx contact.hs
  rw [hy] at hy'
  have hr := contact_d₀_bounds contact.hs
  rw [hd] at hr
  refine ⟨?_, ?_, hr⟩
  · norm_num [mem_Ioo] at hy' ⊢
    exact hy'
  · norm_num [TStar, bStar, mem_Ioo] at ht ⊢
    exact ht

lemma bStar_bounds : bStar M ∈ Ioo 0.68287 0.68292 := by
  obtain ⟨hx, hx'⟩ := cert.x_star_bounds
  obtain ⟨hy, hy'⟩ := cert.return_bounds.1
  unfold bStar
  constructor <;> linarith only [hx, hx', hy, hy', pi_gt_d6, pi_lt_d6]

lemma return_sine_sum : sin (TStar M) + sin (RStar M) = bStar M := by
  obtain ⟨_, _, _, _, hd, _⟩ := cert.closed_strip
  have he := (returnWidth_sin (TStar M)).symm
  rw [returnWidth, show d₀ (TStar M) = RStar M from hd, TStar_sub_RStar] at he
  exact he

theorem d_ratio_bounds : d_ratio (bStar M) ∈ Ioo 0.0448 0.045 := by
  obtain ⟨hl, hu⟩ := cert.return_bounds.2.2
  have h₀ : 0 < RStar M := by linarith
  have hs : sin (RStar M) ∈ Ioo 0.02934 0.02937 := by
    have h₃ := pow_le_pow_left₀ h₀.le hu.le 3
    constructor <;> linarith [sin_gt_sub_cube h₀, sin_lt h₀]
  obtain ⟨hb, hb'⟩ := cert.bStar_bounds
  have he := cert.return_sine_sum
  have hp : 0 < sin (TStar M) := by linarith [hs.2]
  change sin (RStar M) / sin (TStar M) ∈ _
  rw [mem_Ioo, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [hb, hb', he, hs.1, hs.2]

theorem beta_box_bounds :
    (∀ x ∈ Icc (1.28688 : ℝ) 1.28690, beta M x ∈ Ioo 0.5957 0.5959) ∧
    (∀ y ∈ Icc (1.17180 : ℝ) 1.17182, beta M y ∈ Ioo 0.6882 0.6884) := by
  obtain ⟨rows, _, hrows, _, _, _, _, _, tests⟩ := cert.checks
  have hc := C_mem_boxI M
  obtain ⟨V, _, ht, hv⟩ := (hrows.test M.ha0_root).exists_profile M.ha0_root
  obtain ⟨hx, hy⟩ := tests.angles M.ha0_root hc ht
  have he (r : ℝ) (hr : r ∈ Icc (T M) (135 / 100)) :
      beta M r = odeAngle M.C_circ r (V M.C_circ r) := by
    rw [beta_eq_odeAngle hr, commonProfile_eq hc (hv _ hc).1 hr]
  constructor
  · intro x h
    rw [he x (by constructor <;> linarith [M.hr0_bounds, h.1, h.2])]
    exact hx x h
  · intro y h
    rw [he y (by constructor <;> linarith [M.hr0_bounds, h.1, h.2])]
    exact hy y h

theorem match_angles :
    beta M M.x_star ∈ Ioo 0.5957 0.5959 ∧ TStar M ∈ Ioo 0.7121 0.7124 ∧
    RStar M ∈ Ioo 0.0293 0.0295 ∧ beta M M.y_star ∈ Ioo 0.6882 0.6884 := by
  obtain ⟨hy, ht, hr⟩ := cert.return_bounds
  obtain ⟨hx', hy'⟩ := cert.beta_box_bounds
  exact ⟨hx' _ (Ioo_subset_Icc_self cert.x_star_bounds),
    Ioo_subset_Ioo (by norm_num) (by norm_num) ht,
    Ioo_subset_Ioo (by norm_num) (by norm_num) hr, hy' _ (Ioo_subset_Icc_self hy)⟩

end EndRegionBounds
end DelaunayDirect.EndRegions
