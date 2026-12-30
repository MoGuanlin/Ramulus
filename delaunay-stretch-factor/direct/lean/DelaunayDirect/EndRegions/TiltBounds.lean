import DelaunayDirect.EndRegions.TiltMinimum

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z σ t θ : ℝ} {s : PhysState}

lemma b₁_le_G (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hσ : σ ∈ Ioc 0 bCap) :
    b₁ P φ z σ ≤ G P φ := by
  have hj := j_bounds hz hσ
  have hr := r_mem hφ hz hσ
  have hrφ : r φ z σ ≤ φ := by unfold r; linarith [hj.2]
  have hq : sin (j z σ) / sin σ ≤ 1 :=
    (div_le_one (sin_pos_on_cap hσ)).mpr (sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos.mpr pi_div_two_pos.le).trans hj.1.le) (hσ.2.trans bCap_lt_half_pi.le) hj.2)
  refine max_le ?_ ?_
  · exact (mul_le_of_le_one_left (G_nonneg P hr.2) hq).trans
      (G_monotone P hr ⟨hr.1.trans hrφ, hφ.2⟩ hrφ)
  · rw [← w_one_sub P φ z hσ, w_one P φ hσ]
    exact sub_le_self _ (sub_nonneg.mpr hz.2)

private lemma b₁_le_three (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hσ : σ ∈ Ioc 0 bCap) :
    b₁ P φ z σ ≤ 3 := by
  have hl : -bCap ≤ φ := (neg_nonpos.mpr (by unfold bCap; norm_num)).trans hφ.1
  refine (b₁_le_G P hφ hz hσ).trans ((G_monotone P ⟨hl, hφ.2⟩
    ⟨hl.trans hφ.2, le_rfl⟩ hφ.2).trans ?_)
  rw [G_right P (cuts M).2.2.le, cos_pi]
  linarith [(C_bounds M).2]

lemma trialReward_bounds (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (hσ : σ ∈ Ioc 0 bCap) :
    trialReward P φ z σ ∈ Icc 0 6 := by
  refine ⟨le_max_of_le_left (le_max_of_le_left (w_nonneg P hφ hz hσ)), max_le ?_ ?_⟩
  · exact (b₁_le_three P hφ hz hσ).trans (by norm_num)
  · linarith [hz.2, (C_bounds M).2, mul_le_mul_of_nonneg_left (neg_one_le_cos φ) (C_pos M).le,
      b₁_le_three P (reflect_phi hφ) (reflect_label hz) hσ]

theorem W_bounds (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) :
    W P φ z t ∈ Icc 0 6 := by
  obtain ⟨σ, hσ, he⟩ := (W_isGreatest P hφ hz ht).1
  rw [← he]
  exact trialReward_bounds P hφ hz (Icc_subset_Ioc_left ht.1 hσ)

private lemma abs_C_mul_le {x : ℝ} (hx : |x| ≤ t) : |M.C_circ * x| ≤ 2 * t := by
  rw [abs_mul, abs_of_pos (C_pos M)]
  exact mul_le_mul (by linarith [(C_bounds M).2]) hx (abs_nonneg _) (by norm_num)

theorem K₀_apex_bound (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap) :
    |K₀ P φ z t - (P_pi2 - M.C_circ * sin φ)| ≤ 14 * t := by
  have hs := sin_pos_on_cap ht
  have hw := W_bounds P hφ hz ht
  have hlo := mul_nonneg hs.le hw.1
  have hhi := mul_le_mul (sin_lt ht.1).le hw.2 hw.1 ht.1.le
  have hd := abs_le.mp ((abs_label_mul_sin hz hs.le).trans (sin_lt ht.1).le)
  have hsin := abs_sin_sub_sin_le (φ - t) φ
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos ht.1] at hsin
  have hc := abs_le.mp (abs_C_mul_le (M := M) hsin)
  unfold K₀ convertReward
  rw [abs_le]
  constructor <;> linarith

lemma IsClosedState.abs_height_sub_cos (hs : IsClosedState s) : |s.h - cos s.φ| ≤ s.t := by
  have hl := abs_cos_sub_cos_le (s.φ + s.t) s.φ
  have hr := abs_cos_sub_cos_le (s.φ - s.t) s.φ
  rw [add_sub_cancel_left, abs_of_nonneg hs.ht.1] at hl
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg hs.ht.1] at hr
  exact abs_le.mpr ⟨(abs_le.mp hl).1.trans (sub_le_sub hs.hh.1 le_rfl),
    (sub_le_sub hs.hh.2 le_rfl).trans (abs_le.mp hr).2⟩

theorem tiltObjective_apex_bound (hs : IsClosedState s) (ht : s.t ∈ Ioc 0 (T M))
    (hθ : θ ∈ tiltInterval s) :
    |tiltObjective P s θ - (P_pi2 - M.C_circ * sin s.φ * cos θ)| ≤ 16 * s.t := by
  obtain ⟨hφ, hz, ht'⟩ := hs.tilt_mem_stoppingDomain ht hθ
  have hk := K₀_apex_bound P hφ hz ht'
  have hh : |(s.h - cos s.φ) * sin θ| ≤ s.t := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)).trans hs.abs_height_sub_cos
  have hc := abs_C_mul_le (M := M) hh
  rw [tiltObjective, show P_pi2 - M.C_circ * sin s.φ * cos θ =
    P_pi2 - M.C_circ * sin (s.φ - θ) - M.C_circ * cos s.φ * sin θ by rw [sin_sub]; ring]
  rw [sub_sub_sub_comm, show M.C_circ * s.h * sin θ - M.C_circ * cos s.φ * sin θ =
    M.C_circ * ((s.h - cos s.φ) * sin θ) by ring]
  exact (abs_sub _ _).trans ((add_le_add hk hc).trans_eq (by ring))

end DelaunayDirect.EndRegions
