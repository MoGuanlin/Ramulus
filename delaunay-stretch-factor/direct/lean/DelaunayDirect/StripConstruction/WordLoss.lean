import DelaunayDirect.StripConstruction.TangentRemainder
import DelaunayDirect.StripConstruction.WordPotential

noncomputable section
namespace DelaunayDirect.StripConstruction.GroupWord

open Real Filter Topology DirectModel

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)
variable {a C ε : ℝ} {V : ℝ → ℝ}

private theorem abs_fin_sum_le {m : ℕ} {f : Fin m → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ (m : ℝ) * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => |f i|) B (fun i _ => h i)

theorem abs_pairLoss_sum_le {K : ℝ}
    (hd : ∀ (s : PairSchedule p n) (j : Fin n),
      |PairControl.drop C V (s.μ j) (s.q j).v s.t| ≤ K / (n : ℝ) ^ 2) :
    |∑ i, ∑ j, (w.group i).pairLoss C V j| ≤ 2 * k * K / n := by
  calc
    _ ≤ (k : ℝ) * (n * (2 * (K / (n : ℝ) ^ 2))) := by
      refine abs_fin_sum_le fun i => abs_fin_sum_le fun j => ?_
      rw [PairSchedule.pairLoss, abs_mul, abs_of_pos ((w.group i).state j.castSucc).pos]
      exact mul_le_mul (w.pair_D_le_two i j.castSucc) (hd _ j) (abs_nonneg _) zero_le_two
    _ = _ := by
      have hn := w.schedule.sw.n_pos
      field_simp

theorem abs_pairLoss_sum_le_ofMatch (M : MatchingRootBounds)
    (u : GroupWord (GroupProfile.ofMatch M) n k) :
    let C := M.C_circ
    let V := M.V_fam C
    |∑ i, ∑ j, (u.group i).pairLoss C V j| ≤
      2 * k * (GroupProfile.ofMatch M).pairDropConst C V / n :=
  u.abs_pairLoss_sum_le (PairSchedule.drop_le_mesh_ofMatch M)

theorem eventually_pairLoss_sum_lt (k : ℕ) (hV : IsRegularODE a C domR V)
    (hm : p.Minimizes C V) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : GroupWord p n k,
      |∑ i, ∑ j, (u.group i).pairLoss C V j| < ε := by
  have ht := tendsto_natCast_atTop_atTop.const_div_atTop (2 * k * p.pairDropConst C V)
  filter_upwards [ht.eventually_lt_const hε] with n hn u
  exact (u.abs_pairLoss_sum_le fun s => s.drop_le_mesh hV hm).trans_lt hn

theorem abs_switchLoss_le (hm : M_of C V p.x_star p.y_star = 0) (i : Fin k) :
    |w.schedule.switchLoss (w.group i) C V| ≤
      2 * |G_of C V p.y_star| * |w.schedule.run.ratio (w.group i).finish - d_ratio p.b| := by
  rw [w.schedule.switchLoss_eq _ hm, abs_mul, abs_mul, abs_of_pos (w.group i).finish.pos,
    abs_sub_comm, mul_right_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (w.pair_D_le_two i (Fin.last n)) (abs_nonneg _)) (abs_nonneg _)

theorem abs_switchLoss_sum_le (hm : M_of C V p.x_star p.y_star = 0) {δ : ℝ}
    (hr : ∀ i, |w.schedule.run.ratio (w.group i).finish - d_ratio p.b| ≤ δ) :
    |∑ i, w.schedule.switchLoss (w.group i) C V| ≤ 2 * k * |G_of C V p.y_star| * δ := by
  calc
    _ ≤ (k : ℝ) * (2 * |G_of C V p.y_star| * δ) := by
      refine abs_fin_sum_le fun i => (w.abs_switchLoss_le hm i).trans ?_
      exact mul_le_mul_of_nonneg_left (hr i) (by positivity)
    _ = _ := by ring

theorem eventually_switchLoss_sum_lt (k : ℕ) (hm : M_of C V p.x_star p.y_star = 0)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : GroupWord p n k,
      |∑ i, u.schedule.switchLoss (u.group i) C V| < ε := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε (2 * k * |G_of C V p.y_star|)
  filter_upwards [SwitchSchedule.eventually_ratio_close p.b_bounds.1 p.b_le_one hδ] with n hr u
  exact (u.abs_switchLoss_sum_le hm fun i => (hr u.schedule.sw (u.group i).finish).le).trans_lt
    hsmall

theorem abs_finish_potential_le (C : ℝ) (V : ℝ → ℝ) :
    |w.finish.potential C V| ≤ |w.fan.initial.potential C V| +
      (|∑ i, ∑ j, (w.group i).pairLoss C V j| +
        |∑ i, w.schedule.switchLoss (w.group i) C V|) := by
  rw [← sub_sub_cancel (w.fan.initial.potential C V) (w.finish.potential C V), w.potential_drop]
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))

theorem eventually_finish_potential (k : ℕ) (ha : IsCosineRoot a)
    (hV : IsRegularODE a C domR V) (hm : p.Minimizes C V)
    (hmatch : M_of C V p.x_star p.y_star = 0) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : GroupWord p n k, |u.finish.potential C V| < ε := by
  have hthird : 0 < ε / 3 := by positivity
  filter_upwards [Fan.eventually_initial_potential ha hV hthird,
    eventually_pairLoss_sum_lt k hV hm hthird, eventually_switchLoss_sum_lt k hmatch hthird]
    with n hf hp hs u
  refine (u.abs_finish_potential_le C V).trans_lt ?_
  exact (add_lt_add (hf u.fan) (add_lt_add (hp u) (hs u))).trans_eq (by ring)

theorem tendsto_finish_potential (k : ℕ) (ha : IsCosineRoot a)
    (hV : IsRegularODE a C domR V) (hm : p.Minimizes C V)
    (hmatch : M_of C V p.x_star p.y_star = 0) {P : ℕ → ℝ}
    (hP : ∀ᶠ n : ℕ in atTop, ∃ u : GroupWord p n k, P n = u.finish.potential C V) :
    Tendsto P atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hP, eventually_finish_potential k ha hV hm hmatch hε] with n hn hu
  obtain ⟨u, he⟩ := hn
  rw [he, Real.dist_eq, sub_zero]
  exact hu u

variable (M : MatchingRootBounds)

theorem abs_finish_potential_le_ofMatch (u : GroupWord (GroupProfile.ofMatch M) n k) {δ : ℝ}
    (hr : ∀ i, |u.schedule.run.ratio (u.group i).finish -
      d_ratio (π - M.x_star - M.y_star)| ≤ δ) :
    let C := M.C_circ
    let V := M.V_fam C
    |u.finish.L - C * x u.finish.A + u.finish.D * V M.y_star| ≤
      |u.fan.initial.potential C V| + (2 * k * (GroupProfile.ofMatch M).pairDropConst C V / n +
        2 * k * |G_of C V M.y_star| * δ) := by
  have h := u.abs_finish_potential_le M.C_circ (M.V_fam M.C_circ)
  rw [ActiveEdge.potential, u.finish_r] at h
  exact h.trans (add_le_add le_rfl (add_le_add (u.abs_pairLoss_sum_le_ofMatch M)
    (u.abs_switchLoss_sum_le M.hmatch.2.2.1 hr)))

theorem eventually_finish_potential_ofMatch (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : GroupWord (GroupProfile.ofMatch M) n k,
      |u.finish.L - M.C_circ * x u.finish.A + u.finish.D * M.V_fam M.C_circ M.y_star| < ε := by
  filter_upwards [eventually_finish_potential k M.ha0_root M.hmatch.2.1
    (GroupProfile.ofMatch_minimizes M) M.hmatch.2.2.1 hε] with n h u
  specialize h u
  rw [ActiveEdge.potential, u.finish_r] at h
  exact h

theorem eventually_exists_ofMatch (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ u : GroupWord (GroupProfile.ofMatch M) n k,
      u.finish.D ≤ 2 * d_ratio (π - M.x_star - M.y_star) ^ k ∧
      |u.finish.L - M.C_circ * x u.finish.A + u.finish.D * M.V_fam M.C_circ M.y_star| < ε := by
  filter_upwards [GroupSchedule.eventually_valid (GroupProfile.ofMatch M),
    eventually_finish_potential_ofMatch M k hε] with n h hu
  let u := ofSize h hk
  exact ⟨u, u.finish_D_le, hu u⟩

end DelaunayDirect.StripConstruction.GroupWord
