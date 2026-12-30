import DelaunayDirect.StripConstruction.BoundaryEntries
import DelaunayDirect.StripConstruction.NumericAux

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set Filter DirectModel

namespace GroupProfile

def SumBounds (p : GroupProfile) : Prop := ∀ r ∈ domR, ProfileSumBound r (p.β r)

structure LiftEndpoints (p : GroupProfile) (a : ℝ) : Prop where
  initial : -(238 / 1000) < r0_of a - p.β (r0_of a)
  later : 483 / 1000 < p.y_star - p.β p.y_star
  stop : p.x_star - p.β p.x_star < 692 / 1000
  switchStart : 574 / 1000 < p.x_star - T_b p.b
  switchEnd : π - p.y_star - R_b p.b < 1942 / 1000

theorem ofMatch_liftEndpoints (M : MatchingRootBounds) (h : MatchAngleBounds M) :
    (ofMatch M).LiftEndpoints M.a0 := by
  obtain ⟨_, hx, hy⟩ := M.hmatch.1
  constructor <;> dsimp only [ofMatch, b]
  · linarith only [M.hr0_bounds.1, h.beta₀.2]
  · linarith only [hy.1, h.betaY.2]
  · linarith only [hx.2, h.betaX.1]
  · linarith only [hx.1, h.T.2]
  · linarith only [pi_lt_d4, hy.1, h.R.1]

theorem sub_beta_strictMonoOn (p : GroupProfile) :
    StrictMonoOn (fun r => r - p.β r) domR :=
  fun _ hr _ hs h => sub_lt_sub h (p.beta_strictAntiOn hr hs h)

end GroupProfile

variable {p : GroupProfile} {n k : ℕ} {a : ℝ}

namespace PairSchedule

variable (s : PairSchedule p n)

theorem highEntry_range (hs : p.SumBounds) (j : Fin n) :
    (s.highEntry j).w + π ∈ Ioo (184 / 100) (192 / 100) := by
  rw [highEntry, sub_add_cancel]
  exact hs _ (interior_subset (s.midpoint_interior j))

theorem lowEntry_arg (j : Fin n) :
    (s.lowEntry j).w + π = s.μ j - p.β (s.μ j) := sub_add_cancel ..

theorem lowEntry_strictMono : StrictMono (fun j => (s.lowEntry j).w) := by
  intro i j hij
  have h := p.sub_beta_strictMonoOn (interior_subset (s.midpoint_interior i))
    (interior_subset (s.midpoint_interior j)) (s.midpoint_strictMono hij)
  simpa only [lowEntry, q, sub_lt_sub_iff_right] using h

theorem lowEntry_between (j : Fin n) :
    (s.lowEntry j).w + π ∈ Ioo (s.start.r - p.β s.start.r) (p.x_star - p.β p.x_star) := by
  rw [s.lowEntry_arg]
  have hm := interior_subset (s.midpoint_interior j)
  have hr := interior_subset (p.segment_interior s.hr (left_mem_Icc.mpr s.hr.2.le))
  exact ⟨p.sub_beta_strictMonoOn hr hm (s.midpoint_mem j).1,
    p.sub_beta_strictMonoOn hm (interior_subset p.x_interior) (s.midpoint_mem j).2⟩

end PairSchedule

namespace GroupWord

variable (w : GroupWord p n k)

theorem eventually_first_lowEntry_close (p : GroupProfile) (ha : IsCosineRoot a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (l : ℕ) (u : GroupWord p m l),
      let s := u.group ⟨0, u.hk⟩
      |(s.lowEntry s.firstIdx).w + π - (r0_of a - p.β (r0_of a))| < ε := by
  have hr : r0_of a ∈ domR := by
    rw [r0_of, P_pi2]
    constructor <;> linarith [ha.1, ha.2.1, pi_gt_d2, pi_lt_d2]
  have hc : ContinuousOn (fun r => r - p.β r) domR := continuousOn_id.sub p.beta_continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hc _ hr) ε hε
  filter_upwards [(tendsto_natCast_atTop_atTop.const_div_atTop (2 : ℝ)).eventually_lt_const hδ]
    with m hm l u
  let s := u.group ⟨0, u.hk⟩
  dsimp only
  rw [s.lowEntry_arg, ← Real.dist_eq]
  refine hd (interior_subset (s.midpoint_interior s.firstIdx)) (lt_trans ?_ hm)
  have hF : |s.start.r - r0_of a| < 1 / (m : ℝ) ^ 2 := u.fan.initial_r_error ha
  have h₁ : 1 ≤ (m : ℝ) := by exact_mod_cast s.hn
  have hs : 1 / (m : ℝ) ^ 2 ≤ 1 / m := by
    simpa only [pow_one] using one_div_pow_le_one_div_pow_of_le h₁ (by decide : 1 ≤ 2)
  rw [Real.dist_eq, s.midpoint_first, abs_lt, show (2 : ℝ) / m = 1 / m + 1 / m by ring]
  constructor <;> linarith only [abs_lt.mp (hF.trans_le hs), s.t_pos, s.t_lt_one_div]

theorem switchEntry_arg (i : Fin k) (j : Fin n) :
    (w.switchEntry i j).w + π = p.x_star - T_b p.b + (2 * j.val + 1) * (p.b / n) +
      1 / (n : ℝ) ^ 2 - j.val * SwitchSchedule.gap n := by
  rw [switchEntry, sub_add_cancel, switchState, GroupSchedule.run, SwitchSchedule.perturbed,
    SwitchSchedule.prefix_turn, SwitchSchedule.incoming, SwitchSchedule.baseAngle,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem switchEntry_step (i : Fin k) (j : Fin n) :
    (w.switchEntry i j).w + π ∈ Ioo
      (p.x_star - T_b p.b + 2 * j.val * (p.b / n))
      (p.x_star - T_b p.b + 2 * j.succ.val * (p.b / n)) := by
  have hn : 4 ≤ (n : ℝ) := by exact_mod_cast w.schedule.hn
  have hb : 1 / (n : ℝ) < p.b := by
    refine (one_div_le_one_div_of_le (by norm_num) hn).trans_lt ?_
    unfold GroupProfile.b
    linarith only [p.hx.2, p.hy.2, pi_gt_d2]
  have hd : 1 / (n : ℝ) ^ 2 < p.b / n := by
    rw [show 1 / (n : ℝ) ^ 2 = 1 / n / n by ring]
    exact div_lt_div_of_pos_right hb w.fan.n_pos
  have hg := SwitchSchedule.perturbation_mem
    (right_mem_Icc.mpr (SwitchSchedule.gap_pos w.schedule.sw.hn).le) j
  have hu := hg.2.trans (one_div_pow_le_one_div_pow_of_le
    (by linarith only [hn] : 1 ≤ (n : ℝ)) (by decide : 2 ≤ 4))
  rw [w.switchEntry_arg, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [hu, hg.1, hd, w.schedule.sw.delta_pos]

theorem switchEntry_strictMono (i : Fin k) : StrictMono (fun j => (w.switchEntry i j).w) := by
  intro j l hjl
  have h : (j.succ.val : ℝ) ≤ l.val := Nat.cast_le.mpr hjl
  apply lt_of_add_lt_add_right
  refine (w.switchEntry_step i j).2.trans_le (le_trans ?_ (w.switchEntry_step i l).1.le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h zero_le_two) w.schedule.sw.delta_pos.le)

private theorem switch_upper (p : GroupProfile) (hn : 0 < (n : ℝ)) :
    p.x_star - T_b p.b + 2 * n * (p.b / n) = π - p.y_star - R_b p.b := by
  rw [mul_assoc, mul_div_cancel₀ _ hn.ne', T_b, GroupProfile.b]
  ring

theorem switchEntry_extremes (i : Fin k) :
    (w.switchEntry i (w.group i).firstIdx).w + π ∈
      Ioo (p.x_star - T_b p.b) (p.x_star - T_b p.b + 2 * (p.b / n)) ∧
    (w.switchEntry i (w.group i).lastIdx).w + π ∈
      Ioo (π - p.y_star - R_b p.b - 2 * (p.b / n)) (π - p.y_star - R_b p.b) := by
  constructor
  · simpa only [PairSchedule.firstIdx, Fin.val_succ, Nat.zero_add, Nat.cast_zero, Nat.cast_one,
      mul_zero, zero_mul, add_zero, mul_one] using w.switchEntry_step i (w.group i).firstIdx
  · have h := w.switchEntry_step i (w.group i).lastIdx
    rw [(w.group i).lastIdx_succ, Fin.val_last, switch_upper p w.fan.n_pos] at h
    have he : ((w.group i).lastIdx.val : ℝ) + 1 = n := by
      exact_mod_cast congrArg Fin.val (w.group i).lastIdx_succ
    refine ⟨?_, h.2⟩
    rw [← switch_upper p w.fan.n_pos]
    have hj := congrArg (fun z => 2 * z * (p.b / n)) he
    linarith only [h.1, hj]

theorem switchEntry_range (he : p.LiftEndpoints a) (i : Fin k) (j : Fin n) :
    (w.switchEntry i j).w + π ∈ Ioo (57 / 100) (195 / 100) := by
  obtain ⟨hl, hu⟩ := w.switchEntry_extremes i
  have h₁ := (w.switchEntry_strictMono i).monotone
    (show (w.group i).firstIdx ≤ j from Nat.zero_le _)
  have h₂ := (w.switchEntry_strictMono i).monotone
    (show j ≤ (w.group i).lastIdx from Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
  constructor <;> linarith only [he.switchStart, he.switchEnd, hl.1, hu.2, h₁, h₂]

structure ArgumentBounds : Prop where
  high : ∀ i j, ((w.group i).highEntry j).w + π ∈ Ioo (184 / 100) (192 / 100)
  first : ∀ j, ((w.group ⟨0, w.hk⟩).lowEntry j).w + π ∈ Ioo (-(24 / 100)) (692 / 1000)
  later : ∀ i : Fin k, 0 < i.val → ∀ j,
    ((w.group i).lowEntry j).w + π ∈ Ioo (483 / 1000) (692 / 1000)
  switch : ∀ i j, (w.switchEntry i j).w + π ∈ Ioo (57 / 100) (195 / 100)

theorem eventually_argumentBounds (ha : IsCosineRoot a) (hs : p.SumBounds)
    (he : p.LiftEndpoints a) :
    ∀ᶠ m : ℕ in atTop, GroupSchedule p m ∧ ∀ (l : ℕ) (u : GroupWord p m l), u.ArgumentBounds := by
  filter_upwards [GroupSchedule.eventually_valid p,
    eventually_first_lowEntry_close p ha (show (0 : ℝ) < 2 / 1000 by norm_num)] with m h hm
  refine ⟨h, fun l u => ⟨fun i => (u.group i).highEntry_range hs, ?_, ?_, u.switchEntry_range he⟩⟩
  · intro j
    let s := u.group ⟨0, u.hk⟩
    refine ⟨?_, (s.lowEntry_between j).2.trans he.stop⟩
    have hlo := (abs_lt.mp (hm l u)).1
    have hmin := s.lowEntry_strictMono.monotone (show s.firstIdx ≤ j from Nat.zero_le _)
    linarith only [he.initial, hlo, hmin]
  · intro i hi j
    have hb := (u.group i).lowEntry_between j
    rw [u.later_start_r i hi] at hb
    exact ⟨he.later.trans hb.1, hb.2.trans he.stop⟩

theorem eventually_argumentBounds_ofMatch (M : MatchingRootBounds) (h : MatchAngleBounds M)
    (hs : (GroupProfile.ofMatch M).SumBounds) :
    ∀ᶠ m : ℕ in atTop, GroupSchedule (GroupProfile.ofMatch M) m ∧
      ∀ (l : ℕ) (u : GroupWord (GroupProfile.ofMatch M) m l), u.ArgumentBounds :=
  eventually_argumentBounds M.ha0_root hs (GroupProfile.ofMatch_liftEndpoints M h)

end GroupWord
end DelaunayDirect.StripConstruction
