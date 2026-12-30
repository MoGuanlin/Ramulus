import DelaunayDirect.StripConstruction.GroupWord
import DelaunayDirect.StripConstruction.MidpointSlope

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

private theorem hasDerivAt_angleFactor {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    HasDerivAt (fun u => tan (u / 2) / (2 * cos u))
      (tan (t / 2) / (2 * cos t) * (1 / sin t + tan t)) t := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (half_lt_self pi_pos))
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hh : 0 < cos (t / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩
  have hd : HasDerivAt (fun u => tan (u / 2)) (tan (t / 2) / sin t) t := by
    refine ((hasDerivAt_tan hh.ne').comp t ((hasDerivAt_id' t).div_const 2)).congr_deriv ?_
    have he := sin_two_mul (t / 2)
    rw [two_mul, add_halves] at he
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith only [he]
  refine (hd.fun_div ((hasDerivAt_cos t).const_mul 2)
    (mul_ne_zero two_ne_zero hc.ne')).congr_deriv ?_
  rw [tan_eq_sin_div_cos t]
  field_simp
  ring

theorem cos_add_neg_of_min {C r w t : ℝ} (hC : C ∈ boxI) (hw : 0 < w)
    (ht : t ∈ Ioo 0 (π / 2)) (hm : IsMinOn (odeObj C r w) (Ioo 0 P_pi2) t) :
    cos (r + t) < 0 := by
  by_contra! hcos
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (half_lt_self pi_pos))
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hg := tan_pos_of_pos_of_lt_pi_div_two (half_pos ht.1) ((half_lt_self ht.1).trans ht.2)
  have hr : 2 ≤ 1 / sin t + tan t := by
    refine le_trans (b := 1 / sin t + sin t) ?_
      (add_le_add le_rfl ((sin_le ht.1.le).trans (le_tan ht.1.le ht.2)))
    rw [← sub_le_iff_le_add, le_div_iff₀ hs]
    nlinarith only [sq_nonneg (1 - sin t)]
  have hC₀ : 0 ≤ C := by linarith [hC.1]
  have hq : 1 ≤ 1 + C * cos (r + t) := le_add_of_nonneg_right (mul_nonneg hC₀ hcos)
  have hrate : C * sin (r + t) < (1 / sin t + tan t) * (1 + C * cos (r + t)) :=
    calc
      _ ≤ C := mul_le_of_le_one_right hC₀ (sin_le_one _)
      _ < 2 := by linarith [hC.2]
      _ ≤ _ := hr.trans (le_mul_of_one_le_right (zero_le_two.trans hr) hq)
  have hfirst := (hasDerivAt_const t w).fun_div (hasDerivAt_sin t) hs.ne'
  have hsecond := (hasDerivAt_angleFactor ht).fun_mul
    ((((hasDerivAt_id' t).const_add r).cos.const_mul C).const_add 1)
  have hstat := (hm.isLocalMin (isOpen_Ioo.mem_nhds ht)).hasDerivAt_eq_zero
    (hfirst.fun_sub hsecond)
  have hneg : (0 * sin t - w * cos t) / sin t ^ 2 < 0 := by
    rw [zero_mul, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hw hc)) (by positivity)
  refine (ne_of_lt (sub_neg.mpr (hneg.trans ?_))) hstat
  convert mul_pos (div_pos hg (mul_pos zero_lt_two hc)) (sub_pos.mpr hrate) using 1
  ring

variable {p : GroupProfile} {n k : ℕ} {a C : ℝ} {V : ℝ → ℝ}

theorem GroupProfile.beta_sum_mem (p : GroupProfile) (hC : C ∈ boxI)
    (hV : IsRegularODE a C domR V) (hm : p.Minimizes C V) {r : ℝ} (hr : r ∈ domR) :
    r + p.β r ∈ Ioo (π / 2) π := by
  have ht := p.beta_mem r hr
  have hc := cos_add_neg_of_min hC (hV.2 r hr).1 ht (hm r hr)
  refine ⟨lt_of_not_ge fun h => hc.not_ge (cos_nonneg_of_mem_Icc ⟨?_, h⟩), ?_⟩
  · linarith [hr.1, ht.1, pi_pos]
  · linarith [hr.2, ht.2, pi_gt_three]

theorem Fan.sin_two_mul_gt (F : Fan n) : 9 / 10 < sin (2 * F.b) := by
  refine lt_trans (b := sin (14 / 10)) ?_ (sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [pi_pos]) (by linarith [F.hb.2, pi_gt_three]) (by linarith [F.hb.1]))
  linarith only [sin_gt_sub_cube (show (0 : ℝ) < 14 / 10 by norm_num)]

theorem PairSchedule.x_strictMono (s : PairSchedule p n) (hC : C ∈ boxI)
    (hV : IsRegularODE a C domR V) (hm : p.Minimizes C V) :
    StrictMono (fun i => x (s.state i).A) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [s.state_succ, ActiveEdge.pair_x, s.state_r, sub_eq_add_neg]
  have hu := p.beta_sum_mem hC hV hm (interior_subset (s.midpoint_interior i))
  have hc := cos_neg_of_pi_div_two_lt_of_lt hu.1
    (hu.2.trans (lt_add_of_pos_right _ pi_div_two_pos))
  exact lt_add_of_pos_right _ (neg_pos.mpr (mul_neg_of_pos_of_neg
    (mul_pos (s.state i.castSucc).pos (s.q i).l_pos) hc))

theorem GroupSchedule.switch_x_gt (h : GroupSchedule p n) (s : PairSchedule p n) :
    x s.finish.A < x (h.finish s).A := by
  rw [h.finish_x]
  exact lt_add_of_pos_right _ (mul_pos (h.finish s).pos (cos_pos_of_mem_Ioo
    ⟨by linarith [p.hy.1, pi_pos], by linarith [p.hy.2, pi_gt_three]⟩))

namespace GroupWord

variable (w : GroupWord p n k)

theorem boundary_x_strictMono (hC : C ∈ boxI) (hV : IsRegularODE a C domR V)
    (hm : p.Minimizes C V) : StrictMono (fun i => x (w.boundary i).A) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [w.boundary_succ, ← w.pair_zero]
  have hp := ((w.group i).x_strictMono hC hV hm).monotone (Fin.zero_le (Fin.last n))
  exact hp.trans_lt (w.schedule.switch_x_gt _)

theorem sin_lt_finish_x (hC : C ∈ boxI) (hV : IsRegularODE a C domR V)
    (hm : p.Minimizes C V) : sin (2 * w.fan.b) < x w.finish.A := by
  rw [← w.fan.initial_data.2.2.1, ← w.boundary_zero]
  exact w.boundary_x_strictMono hC hV hm (show (0 : Fin (k + 1)) < Fin.last k from w.hk)

theorem finish_x_gt (hC : C ∈ boxI) (hV : IsRegularODE a C domR V)
    (hm : p.Minimizes C V) : 9 / 10 < x w.finish.A :=
  w.fan.sin_two_mul_gt.trans (w.sin_lt_finish_x hC hV hm)

end GroupWord
end DelaunayDirect.StripConstruction
