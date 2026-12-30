import DelaunayDirect.StripConstruction.WordHorizontal
import DelaunayDirect.StripConstruction.WordLoss

noncomputable section
namespace DelaunayDirect.StripConstruction.GroupWord

open Real Set Filter Topology DirectModel

variable {p : GroupProfile} {n k : ℕ} {a C ε : ℝ} {V : ℝ → ℝ}

theorem abs_ratio_error_le (w : GroupWord p n k) (C : ℝ) (V : ℝ → ℝ)
    (hx : 9 / 10 < x w.finish.A) (hy : 0 ≤ V p.y_star) :
    |C - w.finish.L / x w.finish.A| ≤
      (2 * d_ratio p.b ^ k * V p.y_star + |w.finish.potential C V|) / (9 / 10) := by
  have hx₀ := lt_trans (by norm_num : (0 : ℝ) < 9 / 10) hx
  have he : C * x w.finish.A - w.finish.L =
      w.finish.D * V p.y_star - w.finish.potential C V := by
    rw [ActiveEdge.potential, w.finish_r]
    ring
  have hd := (abs_of_nonneg (mul_nonneg w.finish.pos.le hy)).trans_le
    (mul_le_mul_of_nonneg_right w.finish_D_le hy)
  have h := (abs_sub (w.finish.D * V p.y_star) (w.finish.potential C V)).trans
    (add_le_add hd le_rfl)
  rw [sub_div' hx₀.ne', abs_div, abs_of_pos hx₀, he]
  exact div_le_div₀ ((abs_nonneg _).trans h) h (by norm_num) hx.le

theorem eventually_terminal_term_lt (p : GroupProfile) (v : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ 2 * d_ratio p.b ^ k * v < 9 / 10 * ε / 2 := by
  obtain ⟨hd, hd'⟩ := d_ratio_mem p.b_bounds.1 p.b_le_one
  have ht : Tendsto (fun k : ℕ => 2 * d_ratio p.b ^ k * v) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hd.le hd').const_mul 2).mul_const v
  exact (eventually_gt_atTop 0).and (ht.eventually_lt_const (by positivity))

theorem eventually_abs_ratio_error_lt (hC : C ∈ boxI) (hV : IsRegularODE a C domR V)
    (hm : p.Minimizes C V) (hε : 0 < ε)
    (hP : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ w : GroupWord p n k,
      |w.finish.L - C * x w.finish.A + w.finish.D * V p.y_star| < 9 / 10 * ε / 2) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ w : GroupWord p n k,
      |C - w.finish.L / x w.finish.A| < ε := by
  have hy := (hV.2 _ (interior_subset p.y_interior)).1
  filter_upwards [eventually_terminal_term_lt p (V p.y_star) hε] with k hk
  refine ⟨hk.1, ?_⟩
  filter_upwards [hP k] with n hn w
  refine (w.abs_ratio_error_le C V (w.finish_x_gt hC hV hm) hy.le).trans_lt ?_
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 9 / 10), ActiveEdge.potential, w.finish_r]
  exact (add_lt_add hk.2 (hn w)).trans_eq (by ring)

theorem eventually_ratio (ha : IsCosineRoot a) (hC : C ∈ boxI)
    (hV : IsRegularODE a C domR V) (hm : p.Minimizes C V)
    (hmatch : M_of C V p.x_star p.y_star = 0) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ w : GroupWord p n k,
      |C - w.finish.L / x w.finish.A| < ε := by
  refine eventually_abs_ratio_error_lt hC hV hm hε fun k => ?_
  have hδ : 0 < 9 / 10 * ε / 2 := by positivity
  filter_upwards [eventually_finish_potential k ha hV hm hmatch hδ] with n hn w
  simpa only [ActiveEdge.potential, w.finish_r] using hn w

variable (M : MatchingRootBounds)

theorem eventually_ratio_ofMatch (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      GroupSchedule (GroupProfile.ofMatch M) n ∧
      ∀ w : GroupWord (GroupProfile.ofMatch M) n k,
        9 / 10 < x w.finish.A ∧ M.C_circ - ε < w.finish.L / x w.finish.A := by
  have hm := GroupProfile.ofMatch_minimizes M
  have hr := eventually_abs_ratio_error_lt M.hmatch.1.1 M.hmatch.2.1 hm hε
    (fun k => eventually_finish_potential_ofMatch M k (by positivity))
  filter_upwards [hr] with k hk
  refine ⟨hk.1, ?_⟩
  filter_upwards [GroupSchedule.eventually_valid (GroupProfile.ofMatch M), hk.2] with n hs hn
  refine ⟨hs, fun w => ⟨w.finish_x_gt M.hmatch.1.1 M.hmatch.2.1 hm, ?_⟩⟩
  linarith only [(abs_lt.mp (hn w)).2]

theorem exists_ratio_ofMatch (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∃ w : GroupWord (GroupProfile.ofMatch M) n k,
      9 / 10 < x w.finish.A ∧ M.C_circ - ε < w.finish.L / x w.finish.A := by
  obtain ⟨k, hk, h⟩ := (eventually_ratio_ofMatch M hε).exists
  refine ⟨k, hk, ?_⟩
  filter_upwards [h] with n hn
  exact ⟨ofSize hn.1 hk, hn.2 _⟩

end DelaunayDirect.StripConstruction.GroupWord
