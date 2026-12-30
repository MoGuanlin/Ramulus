module

public import DelaunayDirect.StripConstruction.SwitchRotation

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction.SwitchRun

open Real

variable {m : ℕ} (w : SwitchRun m) (e : ActiveEdge)

theorem sum_tail_sub (i : Fin (m + 1)) (f : Fin (m + 1) → ℝ) :
    ∑ j : Fin m with i < j.succ, (f j.castSucc - f j.succ) = f i - f (Fin.last m) := by
  have hs := sum_step_sub (fun j => f (max i j))
  rw [max_eq_right (Fin.le_last i), max_eq_left (Fin.zero_le i)] at hs
  rw [Finset.sum_filter, ← neg_sub (f (Fin.last m)) (f i), ← hs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_sub]
  by_cases h : i < j.succ
  · rw [ite_eq_left h, max_eq_right (Fin.le_castSucc_iff.mpr h), max_eq_right h.le]
  · have hj := le_of_not_gt h
    rw [ite_eq_right h, max_eq_left (Fin.castSucc_lt_succ.le.trans hj), max_eq_left hj, sub_self]

private def projection (v : ℝ) (i : Fin (m + 1)) : ℝ :=
  w.radius e i * cos ((w.state e i).u - v) + w.Zplus e i * sin ((w.state e i).u - v)

private theorem projection_step (v : ℝ) (j : Fin m) :
    w.projection e v j.castSucc - w.projection e v j.succ =
      w.jump e j * sin ((w.state e j.succ).u - v) := by
  have hu : (w.state e j.castSucc).u - v = (w.state e j.succ).u - v - (w.q j).δ := by
    rw [w.state_succ, SwitchState.step]
    ring
  obtain ⟨hr, hz⟩ := w.rotation e j
  rw [projection, projection, jump, hr, hz, hu,
    cos_sub ((w.state e j.succ).u - v), sin_sub ((w.state e j.succ).u - v)]
  ring

theorem radius_expansion (i : Fin (m + 1)) :
    w.radius e i = w.ratio e * cos (w.b - (w.state e i).u) +
      ∑ j : Fin m with i < j.succ, w.jump e j * sin ((w.state e j.succ).u - (w.state e i).u) := by
  have hs := sum_tail_sub i (w.projection e (w.state e i).u)
  simp only [w.projection_step] at hs
  have hu : (w.state e (Fin.last m)).u = w.b := w.finish_u e
  rw [hs, projection, projection, w.Zplus_last, w.radius_last, hu, sub_self, cos_zero, sin_zero]
  ring

theorem jump_sum :
    ∑ j : Fin m, w.jump e j * sin (w.state e j.succ).u = 1 - w.ratio e * cos w.b := by
  have hs := w.radius_expansion e 0
  simp only [w.radius_zero, state_zero, SwitchState.start, sub_zero, Fin.succ_pos,
    Finset.filter_true] at hs
  linarith

theorem knot_mem (j : Fin m) :
    0 < (w.state e j.succ).u ∧ (w.state e j.succ).u ≤ w.b :=
  ⟨(w.u_strictMono e) (Fin.succ_pos j),
    ((w.u_strictMono e).monotone (Fin.le_last j.succ)).trans_eq (w.finish_u e)⟩

theorem sin_knot_pos (j : Fin m) : 0 < sin (w.state e j.succ).u :=
  sin_pos_of_pos_of_lt_pi (w.knot_mem e j).1
    (by linarith [(w.knot_mem e j).2, w.b_mem.2, pi_gt_three])

theorem weight_denom_pos : 0 < 1 - w.ratio e * cos w.b := by
  rw [← w.jump_sum e]
  have hm : (0 : Fin (m + 1)) < Fin.last m := w.hm
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hm.ne'
  exact Finset.sum_pos' (fun i _ => mul_nonneg (w.jump_nonneg e i) (w.sin_knot_pos e i).le)
    ⟨j, Finset.mem_univ _, mul_pos (w.jump_last_pos e j hj) (w.sin_knot_pos e j)⟩

def weight (j : Fin m) : ℝ :=
  w.jump e j * sin (w.state e j.succ).u / (1 - w.ratio e * cos w.b)

theorem weight_nonneg (j : Fin m) : 0 ≤ w.weight e j :=
  div_nonneg (mul_nonneg (w.jump_nonneg e j) (w.sin_knot_pos e j).le) (w.weight_denom_pos e).le

theorem weight_sum : ∑ j : Fin m, w.weight e j = 1 := by
  unfold weight
  rw [← Finset.sum_div, w.jump_sum, div_self (w.weight_denom_pos e).ne']

end DelaunayDirect.StripConstruction.SwitchRun
