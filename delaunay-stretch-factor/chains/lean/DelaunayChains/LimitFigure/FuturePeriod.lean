import DelaunayChains.LimitFigure.ConjugateProjection

namespace DelaunayChains.LimitFigure

open Real Set
open scoped InnerProductSpace

noncomputable section

variable {fig : LimitFigureBounds} {b : ℂ × ℝ} {l : ℕ}

namespace RunTemplates

variable (p : RunTemplates fig)

def futureSites : Set (ℂ × ℝ) :=
  insert (p.τ, p.Linf) {a | ∃ m : ℕ, 0 < m ∧ ∃ c ∈ p.periodSites,
    (p.S m c.1, p.SLabel m c.2) = a}

theorem placeSite_add (l m : ℕ) (c : ℂ × ℝ) :
    p.placeSite (l + m) c = p.placeSite l (p.S m c.1, p.SLabel m c.2) := by
  simp only [placeSite, place, placeLabel, p.S_add, p.SLabel_add]

theorem mem_placeSite_futureSites_iff (l : ℕ) :
    b ∈ p.placeSite l '' p.futureSites ↔ b = (p.T, p.L) ∨ ∃ k > l, b ∈ p.levelSites k := by
  constructor
  · rintro ⟨a, (rfl | ⟨m, hm, c, hc, rfl⟩), rfl⟩
    · exact .inl (p.placeSite_tip l)
    · exact .inr ⟨l + m, Nat.lt_add_of_pos_right hm, c, hc, p.placeSite_add l m c⟩
  · rintro (rfl | ⟨k, hk, c, hc, rfl⟩)
    · exact ⟨_, .inl rfl, p.placeSite_tip l⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
      exact ⟨_, .inr ⟨m + 1, Nat.succ_pos _, c, hc, rfl⟩, (p.placeSite_add l (m + 1) c).symm⟩

theorem norm_S_sub_τ (l : ℕ) (z : ℂ) : ‖p.S l z - p.τ‖ = p.κ ^ l * ‖z - p.τ‖ := by
  rw [p.S_eq, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (pow_pos p.κ_pos _).le,
    norm_J]

theorem S_one_projection_sub (z : ℂ) :
    ⟪p.S 1 z - p.τ, unitDir p.g⟫_ℝ =
      p.κ * ((z.re - p.τ.re) * cos p.g - (z.im - p.τ.im) * sin p.g) := by
  rw [p.S_eq, add_sub_cancel_left, pow_one, J_succ 0, J_zero, ← Complex.real_smul,
    real_inner_smul_left, inner_unitDir_coords, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, neg_mul, ← sub_eq_add_neg]

theorem κ_lt : p.κ < 38 / 1000 := p.κ_upper.trans (by norm_num)

end RunTemplates

namespace PeriodEndpointChecks

variable {p : RunTemplates fig} (B : PeriodEndpointChecks p)
include B

theorem norm_S_one_gt (hb : b ∈ p.periodSites) : 1 < ‖p.S 1 b.1‖ := by
  obtain ⟨hz, hu⟩ := B.periodSites_conj_bounds hb
  have hτ : 1 < ‖p.τ‖ := lt_trans (by norm_num) B.norm_τ_bounds.1
  have ht := zero_lt_one.trans hτ
  calc
    1 < ‖p.τ‖ - (5 / 100) * p.κ / ‖p.τ‖ := by
      have h := div_le_self (mul_nonneg (show (0 : ℝ) ≤ 5 / 100 by norm_num) p.κ_pos.le) hτ.le
      linarith only [B.norm_τ_bounds.1, p.κ_lt, h]
    _ < ⟪p.S 1 b.1, p.τ⟫_ℝ / ‖p.τ‖ := by
      rw [lt_div_iff₀ ht, sub_mul, div_mul_cancel₀ _ ht.ne', ← sq, p.inner_S_one_τ]
      linarith only [mul_lt_mul_of_pos_left (sub_lt_sub hz hu) p.κ_pos]
    _ ≤ ‖p.S 1 b.1‖ := (div_le_iff₀ ht).mpr (real_inner_le_norm _ _)

theorem norm_S_sub_τ_tail (hl : 2 ≤ l) (hb : b ∈ p.periodSites) :
    ‖p.S l b.1 - p.τ‖ < (38 / 1000) ^ 2 * (13 / 10) := by
  rw [p.norm_S_sub_τ]
  have hk := (pow_le_pow_of_le_one p.κ_pos.le p.κ_lt_one.le hl).trans
    (pow_le_pow_left₀ p.κ_pos.le p.κ_lt.le 2)
  exact mul_lt_mul_of_pos_of_nonneg hk (B.periodSites_bounds hb).2.2.2
    (pow_pos p.κ_pos _) (by norm_num)

theorem norm_S_gt (hl : 0 < l) (hb : b ∈ p.periodSites) : 1 < ‖p.S l b.1‖ := by
  rcases (show 1 ≤ l from hl).eq_or_lt with rfl | h
  · exact B.norm_S_one_gt hb
  · have hd := norm_sub_norm_le p.τ (p.S l b.1)
    rw [norm_sub_rev] at hd
    linarith only [hd, B.norm_S_sub_τ_tail h hb, B.norm_τ_bounds.1]

theorem S_im_lt (hl : 0 < l) (hb : b ∈ p.periodSites) : (p.S l b.1).im < p.E.im := by
  have hi := Complex.im_le_norm (p.S l b.1 - p.τ)
  rw [Complex.sub_im, p.norm_S_sub_τ] at hi
  have hk := (pow_le_of_le_one p.κ_pos.le p.κ_lt_one.le hl.ne').trans p.κ_lt.le
  have hd := mul_lt_mul_of_pos_of_nonneg hk (B.periodSites_bounds hb).2.2.2
    (pow_pos p.κ_pos _) (by norm_num)
  linarith only [hi, hd, p.E_bounds.2.1, B.τ_im.2]

theorem S_one_projection_error (hb : b ∈ p.periodSites) :
    |⟪p.S 1 b.1 - p.τ, unitDir p.g⟫_ℝ| <
      38 / 1000 * (394 / 1000 + 1205 / 1000 * (281 / 1000)) := by
  obtain ⟨hx, hy⟩ := B.periodSites_offsets hb
  rw [p.S_one_projection_sub, abs_mul, abs_of_pos p.κ_pos]
  refine mul_lt_mul_of_nonneg_of_pos p.κ_lt ((abs_sub _ _).trans ?_) p.κ_pos.le (by norm_num)
  rw [abs_mul, abs_mul]
  have h := mul_le_mul hx.le (abs_cos_le_one p.g) (abs_nonneg _) (by norm_num)
  rw [mul_one] at h
  exact add_le_add h (mul_le_mul hy.le p.abs_sin_g_lt.le (abs_nonneg _) (by norm_num))

theorem S_projection_pos (hl : 0 < l) (hb : b ∈ p.periodSites) :
    0 < ⟪p.S l b.1 - p.E, unitDir p.g⟫_ℝ := by
  have hd : |⟪p.S l b.1 - p.τ, unitDir p.g⟫_ℝ| < 37 / 1000 := by
    rcases (show 1 ≤ l from hl).eq_or_lt with rfl | h
    · exact (B.S_one_projection_error hb).trans (by norm_num)
    · refine (abs_real_inner_le_norm _ _).trans_lt ?_
      rw [norm_unitDir, mul_one]
      exact (B.norm_S_sub_τ_tail h hb).trans (by norm_num)
  rw [← sub_add_sub_cancel (p.S l b.1) p.τ p.E, inner_add_left]
  linarith only [neg_lt_of_abs_lt hd, B.tip_projection]

theorem futureSites_bounds (hb : b ∈ p.futureSites) :
    1 < ‖b.1‖ ∧ b.1.im < p.E.im ∧ 0 < ⟪b.1 - p.E, unitDir p.g⟫_ℝ := by
  rcases hb with rfl | ⟨m, hm, c, hc, rfl⟩
  · exact ⟨lt_trans (by norm_num) B.norm_τ_bounds.1,
      B.τ_im.2.trans (lt_trans (by norm_num) p.E_bounds.2.1),
      lt_trans (by norm_num) B.tip_projection⟩
  · exact ⟨B.norm_S_gt hm hc, B.S_im_lt hm hc, B.S_projection_pos hm hc⟩

theorem fanDisk_power_futureSites (hb : b ∈ p.futureSites) :
    0 < fanDisk.power (toPt b.1) := by
  rw [Disk.power, fanDisk, dist_zero_right, toPt.norm_map, one_pow, sub_pos,
    one_lt_sq_iff₀ (norm_nonneg _)]
  exact (B.futureSites_bounds hb).1

theorem switchDisk_power_futureSites (l : ℕ)
    (hb : b ∈ p.placeSite l '' p.futureSites) :
    0 < (p.switchDisk l).power (toPt b.1) := by
  obtain ⟨c, hc, rfl⟩ := hb
  change 0 < (p.placeDisk l fanDisk).power (toPt (p.place l c.1))
  rw [p.power_placeDisk]
  exact mul_pos (pow_pos (p.scale_pos l) _) (B.fanDisk_power_futureSites hc)

end PeriodEndpointChecks

end

end DelaunayChains.LimitFigure
