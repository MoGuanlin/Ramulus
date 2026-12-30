import DelaunayChains.LimitFigure.PeriodBounds

namespace DelaunayChains.LimitFigure

open ODEModel Real Set
open Complex (I)
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {fig : LimitFigureBounds} {p : RunTemplates fig} {b : ℂ × ℝ}

private theorem inner_conj_coords (z w : ℂ) :
    ⟪z, conj w⟫_ℝ = z.re * w.re - z.im * w.im := by
  rw [real_inner_comm, Complex.inner, starRingEnd_self_apply, Complex.mul_re]

theorem RunTemplates.inner_S_one_τ (p : RunTemplates fig) (z : ℂ) :
    ⟪p.S 1 z, p.τ⟫_ℝ = ‖p.τ‖ ^ 2 + p.κ * (⟪z, conj p.τ⟫_ℝ - ⟪p.τ, conj p.τ⟫_ℝ) := by
  rw [real_inner_comm, p.S_eq, pow_one, J_succ 0, J_zero, ← Complex.real_smul,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right, inner_conj_coords,
    inner_conj_coords, inner_conj_coords, Complex.sub_re, Complex.sub_im]
  ring

private theorem sq_bounds {x a c : ℝ} (ha : 0 ≤ a) (hx : x ∈ Ioo a c) :
    x ^ 2 ∈ Ioo (a ^ 2) (c ^ 2) :=
  ⟨pow_lt_pow_left₀ hx.1 ha (by decide),
    pow_lt_pow_left₀ hx.2 (ha.trans hx.1.le) (by decide)⟩

namespace PeriodEndpointChecks

variable (B : PeriodEndpointChecks p)
include B

theorem norm_τ_bounds : ‖p.τ‖ ∈ Ioo (10022 / 10000) (10025 / 10000) := by
  have hx := sq_bounds (by norm_num) B.τ_re
  have hy := sq_bounds (by norm_num) B.τ_im
  rw [mem_Ioo, Complex.norm_eq_sqrt_sq_add_sq, lt_sqrt (by norm_num), sqrt_lt' (by norm_num)]
  exact ⟨lt_trans (by norm_num) (add_lt_add hx.1 hy.1),
    (add_lt_add hx.2 hy.2).trans (by norm_num)⟩

theorem tip_projection : 37 / 1000 < ⟪p.τ - p.E, unitDir p.g⟫_ℝ := by
  have hx : 24 / 1000 < p.τ.re - p.E.re := by linarith only [B.τ_re.1, p.E_re_bounds.2]
  have hy : 509 / 10000 < p.E.im - p.τ.im := by linarith only [p.E_bounds.2.1, B.τ_im.2]
  have hn : 28 / 100 < -sin p.g := by linarith only [p.sin_g_bounds.2]
  rw [inner_unitDir_coords, Complex.sub_re, Complex.sub_im, ← neg_sub p.E.im, neg_mul, ← mul_neg]
  exact lt_trans (by norm_num) (add_lt_add (mul_lt_mul hx p.cos_g_gt.le (by norm_num) (by linarith))
    (mul_lt_mul hy hn.le (by norm_num) (by linarith)))

private theorem inner_conj_τ_lower {z : ℂ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : a < z.re) (hy : z.im < c) :
    a * (9337 / 10000) - c * (3644 / 10000) < ⟪z, conj p.τ⟫_ℝ := by
  rw [inner_conj_coords]
  exact sub_lt_sub (mul_lt_mul hx B.τ_re.1.le (by norm_num) (ha.trans hx).le)
    (mul_lt_mul hy B.τ_im.2.le (lt_trans (by norm_num) B.τ_im.1) hc.le)

theorem concaveOn_switch_inner_conj_τ :
    ConcaveOn ℝ (Icc (p.g - p.q) (p.u - p.w)) (fun θ => ⟪unitDir θ, conj p.τ⟫_ℝ) := by
  have hd (θ : ℝ) : HasDerivAt (fun x => ⟪unitDir x, conj p.τ⟫_ℝ)
      ⟪I * unitDir θ, conj p.τ⟫_ℝ θ := by
    simpa only [inner_zero_right, zero_add] using
      (hasDerivAt_unitDir θ).inner ℝ (hasDerivAt_const θ (conj p.τ))
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun θ => ⟪I * unitDir θ, conj p.τ⟫_ℝ) (f'' := fun θ => -⟪unitDir θ, conj p.τ⟫_ℝ)
    (fun θ _ => (hd θ).continuousAt.continuousWithinAt)
    (fun θ _ => (hd θ).hasDerivWithinAt) ?_ ?_
  · intro θ _
    simpa only [inner_zero_right, zero_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
      inner_neg_left] using (((hasDerivAt_unitDir θ).const_mul I).inner ℝ
        (hasDerivAt_const θ (conj p.τ))).hasDerivWithinAt
  · intro θ hθ
    have hb : (unitDir θ, p.switchLabel θ) ∈ p.periodSites :=
      .inl (.inr ⟨θ, interior_subset hθ, rfl⟩)
    obtain ⟨hx, hy, he, _⟩ := B.periodSites_bounds hb
    exact neg_nonpos.mpr (le_of_lt (lt_trans (by norm_num)
      (B.inner_conj_τ_lower (by norm_num) (by norm_num) hx.1 (hy.2.trans_lt he))))

theorem switch_inner_conj_τ {θ : ℝ} (hθ : θ ∈ Icc (p.g - p.q) (p.u - p.w)) :
    69 / 100 < ⟪unitDir θ, conj p.τ⟫_ℝ := by
  have h := p.switch_arc_order.1.le
  refine lt_of_lt_of_le (lt_min ?_ ?_) (B.concaveOn_switch_inner_conj_τ.min_le_of_mem_Icc
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) hθ)
  · change 69 / 100 < ⟪p.Bf, conj p.τ⟫_ℝ
    have hr := p.Bf_bounds.1.1
    have hi : 839 / 1000 < -p.Bf.im := by linarith only [p.Bf_im_hi]
    rw [inner_conj_coords, sub_eq_add_neg, ← neg_mul]
    exact lt_trans (by norm_num) (add_lt_add
      (mul_lt_mul hr B.τ_re.1.le (by norm_num) (by linarith only [hr]))
      (mul_lt_mul hi B.τ_im.1.le (by norm_num) (by linarith only [hi])))
  · exact lt_trans (by norm_num) (B.inner_conj_τ_lower (by norm_num) (by norm_num)
      p.Df_bounds.1.1 p.Df_bounds.2.2)

theorem periodSites_conj_bounds (hb : b ∈ p.periodSites) :
    69 / 100 < ⟪b.1, conj p.τ⟫_ℝ ∧ ⟪p.τ, conj p.τ⟫_ℝ < 74 / 100 := by
  constructor
  · obtain ⟨_, hy, he, _⟩ := B.periodSites_bounds hb
    have h (hx : 909 / 1000 < b.1.re) : 69 / 100 < ⟪b.1, conj p.τ⟫_ℝ :=
      lt_trans (by norm_num) (B.inner_conj_τ_lower (by norm_num) (by norm_num)
        hx (hy.2.trans_lt he))
    have he' := p.E_bounds.1.1
    rcases hb with (rfl | ⟨θ, hθ, rfl⟩) | hu
    · exact h he'
    · exact B.switch_inner_conj_τ hθ
    · rcases p.USites_relative_E hu with rfl | ⟨hx, _⟩
      · exact h he'
      · exact h (he'.trans hx)
  · rw [inner_conj_coords, ← sq, ← sq]
    exact (sub_lt_sub (sq_bounds (by norm_num) B.τ_re).2
      (sq_bounds (by norm_num) B.τ_im).1).trans (by norm_num)

end PeriodEndpointChecks

end

end DelaunayChains.LimitFigure
