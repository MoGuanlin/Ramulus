import DelaunayDirect.StripConstruction.GroupWord
import DelaunayDirect.StripConstruction.PairJoin

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set Filter Topology DirectModel
open scoped EuclideanGeometry

variable {p : GroupProfile} {n k : ℕ} {a ε : ℝ}

def GroupProfile.StrictJoins (p : GroupProfile) (a : ℝ) : Prop :=
  r0_of a < p.β (r0_of a) ∧ p.β p.x_star < T_b p.b ∧ R_b p.b < p.β p.y_star

theorem Fan.initial_r_error (F : Fan n) (ha : IsCosineRoot a) :
    |F.initial.r - r0_of a| < 1 / (n : ℝ) ^ 2 := by
  obtain ⟨h, h'⟩ := F.error ha
  change |π / 2 - F.b - (π / 2 - a)| < _
  rw [sub_sub_sub_cancel_left, abs_sub_comm, abs_of_pos h]
  exact h'.trans (div_lt_div_of_pos_right (by norm_num) (pow_pos F.n_pos 2))

namespace PairSchedule

variable (s : PairSchedule p n)

theorem midpoint_first : s.μ s.firstIdx = s.start.r + s.t := by
  rw [μ, show s.firstIdx.castSucc = 0 from rfl, s.direction_zero]

theorem midpoint_last : s.μ s.lastIdx = p.x_star - s.t := by
  have h := s.direction_succ s.lastIdx
  rw [s.lastIdx_succ, s.direction_last] at h
  rw [μ]
  linarith only [h]

def incoming : ℝ := (s.q s.firstIdx).v + (s.q s.firstIdx).j

def outgoing : ℝ := (s.q s.lastIdx).v - (s.q s.lastIdx).j

theorem incoming_eq :
    π - ∠ s.start.B (s.state s.firstIdx.succ).B s.start.A = s.incoming := by
  rw [s.state_succ, show s.firstIdx.castSucc = 0 from rfl, s.state_zero]
  exact s.start.pair_incoming_supplement _

theorem outgoing_eq :
    ∠ s.finish.A (s.state s.lastIdx.castSucc).A s.finish.B = s.outgoing := by
  rw [finish, ← s.lastIdx_succ, s.state_succ]
  exact ActiveEdge.pair_outgoing_angle ..

theorem eventually_control_close {r : ℝ} (hr : r ∈ domR) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (u : PairSchedule p m) (i : Fin m),
      |u.μ i - r| < 2 / m →
      |(u.q i).v + (u.q i).j - p.β r| < ε ∧ |(u.q i).v - (u.q i).j - p.β r| < ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (p.beta_continuousOn r hr)
    (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_natCast_atTop_atTop.const_div_atTop (2 : ℝ)).eventually_lt_const hδ,
    (tendsto_natCast_atTop_atTop.const_div_atTop p.secBound).eventually_lt_const (half_pos hε)]
    with m hm hj u i hi
  have hv : |(u.q i).v - p.β r| < ε / 2 := by
    rw [← Real.dist_eq]
    exact hd (interior_subset (u.midpoint_interior i)) (by rw [Real.dist_eq]; exact hi.trans hm)
  have hj₀ := (u.q i).ht.trans (u.q i).j_mem.1
  have hj₁ := (u.j_lt_mesh i).trans hj
  rw [abs_lt] at hv
  constructor <;> rw [abs_lt] <;> constructor <;> linarith only [hv, hj₀, hj₁]

theorem eventually_incoming_close {r : ℝ} (hr : r ∈ domR) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ u : PairSchedule p m,
      |u.start.r - r| < 1 / m → |u.incoming - p.β r| < ε := by
  filter_upwards [eventually_control_close (p := p) hr hε] with m h u hu
  refine (h u u.firstIdx ?_).1
  rw [u.midpoint_first, abs_lt, show (2 : ℝ) / m = 1 / m + 1 / m by ring]
  rw [abs_lt] at hu
  constructor <;> linarith only [hu, u.t_pos, u.t_lt_one_div]

theorem eventually_outgoing_close (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ u : PairSchedule p m, |u.outgoing - p.β p.x_star| < ε := by
  filter_upwards [eventually_control_close (p := p) (interior_subset p.x_interior) hε]
    with m h u
  refine (h u u.lastIdx ?_).2
  rw [u.midpoint_last, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos u.t_pos]
  exact u.t_lt_one_div.trans (div_lt_div_of_pos_right one_lt_two u.n_pos)

end PairSchedule

namespace SwitchSchedule

def endAngle (b : ℝ) (n : ℕ) : ℝ :=
  R_b b - 1 / (n : ℝ) ^ 2 + ((n : ℝ) - 1) * gap n

theorem endAngle_error (b : ℝ) (hn : 0 < n) :
    |endAngle b n - R_b b| ≤ 1 / (n : ℝ) ^ 2 := by
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hg := gap_pos hn
  have hu : ((n : ℝ) - 1) * gap n ≤ 1 / (n : ℝ) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * gap n := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hg.le
      _ = 1 / (n : ℝ) ^ 4 := by unfold gap; field_simp
      _ ≤ _ := one_div_pow_le_one_div_pow_of_le h₁ (by decide)
  rw [endAngle, abs_le]
  constructor <;> linarith only [hu, mul_nonneg (sub_nonneg.mpr h₁) hg.le]

end SwitchSchedule

namespace GroupWord

variable (w : GroupWord p n k)

def fanPairSum : ℝ :=
  let s := w.group ⟨0, w.hk⟩
  ∠ w.fan.initial.A (w.fan.P (n - 1)) w.fan.initial.B +
    ∠ w.fan.initial.B (s.state s.firstIdx.succ).B w.fan.initial.A

def pairSwitchSum (i : Fin k) : ℝ :=
  let s := w.group i
  ∠ s.finish.A (s.state s.lastIdx.castSucc).A s.finish.B +
    ∠ s.finish.B (w.switchState i s.firstIdx.succ).B s.finish.A

def switchPairSum (i j : Fin k) : ℝ :=
  let e := w.boundary i.succ
  let s := w.group j
  ∠ e.A (conjPt (w.switchState i (w.group i).lastIdx.castSucc).B) e.B +
    ∠ e.B (s.state s.firstIdx.succ).B e.A

theorem fanPair_gap :
    π - w.fanPairSum = (w.group ⟨0, w.hk⟩).incoming - w.fan.initial.r := by
  rw [fanPairSum, w.fan.outgoing_angle, add_comm, sub_add_eq_sub_sub]
  exact congrArg (· - w.fan.initial.r) (w.group ⟨0, w.hk⟩).incoming_eq

theorem pairSwitch_gap (i : Fin k) :
    π - w.pairSwitchSum i = T_b p.b - 1 / (n : ℝ) ^ 2 - (w.group i).outgoing := by
  dsimp only [pairSwitchSum]
  rw [(w.group i).outgoing_eq, add_comm, sub_add_eq_sub_sub]
  have h := w.schedule.run.incoming_angle (w.group i).finish
  rw [show (w.schedule.run.q ⟨0, w.schedule.run.hm⟩).θ = T_b p.b - 1 / (n : ℝ) ^ 2 from
    w.schedule.sw.first_incoming (right_mem_Icc.mpr (SwitchSchedule.gap_pos w.schedule.sw.hn).le)]
    at h
  exact congrArg (· - (w.group i).outgoing) ((congrArg (π - ·) h).trans (sub_sub_cancel ..))

theorem switch_outgoing_eq (i : Fin k) :
    ∠ (w.boundary i.succ).A (conjPt (w.switchState i (w.group i).lastIdx.castSucc).B)
      (w.boundary i.succ).B = SwitchSchedule.endAngle p.b n := by
  rw [w.boundary_succ]
  refine ((w.group i).finish.switch_outgoing_angle w.schedule.run
    (w.schedule.surplus _).le _ (w.group i).lastIdx_succ).trans ?_
  exact w.schedule.sw.last_outgoing (right_mem_Icc.mpr
    (SwitchSchedule.gap_pos w.schedule.sw.hn).le) _ (w.group i).lastIdx_succ

theorem switchPair_gap (i j : Fin k) (hij : i.succ = j.castSucc) :
    π - w.switchPairSum i j = (w.group j).incoming - SwitchSchedule.endAngle p.b n := by
  dsimp only [switchPairSum]
  rw [w.switch_outgoing_eq, add_comm, sub_add_eq_sub_sub, hij, ← w.group_start,
    PairSchedule.incoming_eq]

private theorem gap_close {x y u v : ℝ} (hx : |x - u| < ε / 2) (hy : |y - v| < ε / 2) :
    |x - y - (u - v)| < ε := by
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans_lt ((add_lt_add hx hy).trans_eq (add_halves ε))

theorem eventually_gap_errors (p : GroupProfile) (ha : IsCosineRoot a) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (l : ℕ) (u : GroupWord p m l),
      |π - u.fanPairSum - (p.β (r0_of a) - r0_of a)| < ε ∧
      (∀ i, |π - u.pairSwitchSum i - (T_b p.b - p.β p.x_star)| < ε) ∧
      ∀ i j : Fin l, i.succ = j.castSucc →
        |π - u.switchPairSum i j - (p.β p.y_star - R_b p.b)| < ε := by
  have hr : r0_of a ∈ domR := by
    rw [r0_of, P_pi2]
    constructor <;> linarith [ha.1, ha.2.1, pi_gt_d2, pi_lt_d2]
  have he := half_pos hε
  have ht : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  filter_upwards [ht.eventually_lt_const he, PairSchedule.eventually_incoming_close (p := p) hr he,
    PairSchedule.eventually_outgoing_close (p := p) he,
    PairSchedule.eventually_incoming_close (p := p) (interior_subset p.y_interior) he]
    with m hm hf hx hy l u
  refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
  · have hF := u.fan.initial_r_error ha
    have h₁ : 1 ≤ (m : ℝ) := by exact_mod_cast u.schedule.sw.hn
    have hs : 1 / (m : ℝ) ^ 2 ≤ 1 / m := by
      simpa only [pow_one] using one_div_pow_le_one_div_pow_of_le h₁ (by decide : 1 ≤ 2)
    rw [u.fanPair_gap]
    exact gap_close (hf (u.group ⟨0, u.hk⟩) (hF.trans_le hs)) (hF.trans hm)
  · rw [u.pairSwitch_gap]
    refine gap_close ?_ (hx _)
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact hm
  · rw [u.switchPair_gap i j hij]
    refine gap_close (hy (u.group j) ?_)
      ((SwitchSchedule.endAngle_error p.b u.schedule.sw.hn).trans_lt hm)
    rw [u.group_start, ← hij, u.boundary_succ, u.schedule.finish_r, sub_self, abs_zero]
    exact one_div_pos.mpr u.fan.n_pos

theorem tendsto_fanPair_gap (p : GroupProfile) (ha : IsCosineRoot a) {g : ℕ → ℝ}
    (hg : ∀ᶠ m in atTop, ∃ (l : ℕ) (u : GroupWord p m l), g m = π - u.fanPairSum) :
    Tendsto g atTop (𝓝 (p.β (r0_of a) - r0_of a)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hg, eventually_gap_errors p ha hε] with m h hm
  obtain ⟨l, u, he⟩ := h
  rw [he, Real.dist_eq]
  exact (hm l u).1

theorem tendsto_pairSwitch_gap (p : GroupProfile) (ha : IsCosineRoot a) {g : ℕ → ℝ}
    (hg : ∀ᶠ m in atTop, ∃ (l : ℕ) (u : GroupWord p m l) (i : Fin l),
      g m = π - u.pairSwitchSum i) :
    Tendsto g atTop (𝓝 (T_b p.b - p.β p.x_star)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hg, eventually_gap_errors p ha hε] with m h hm
  obtain ⟨l, u, i, he⟩ := h
  rw [he, Real.dist_eq]
  exact (hm l u).2.1 i

theorem tendsto_switchPair_gap (p : GroupProfile) (ha : IsCosineRoot a) {g : ℕ → ℝ}
    (hg : ∀ᶠ m in atTop, ∃ (l : ℕ) (u : GroupWord p m l) (i j : Fin l),
      i.succ = j.castSucc ∧ g m = π - u.switchPairSum i j) :
    Tendsto g atTop (𝓝 (p.β p.y_star - R_b p.b)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hg, eventually_gap_errors p ha hε] with m h hm
  obtain ⟨l, u, i, j, hij, he⟩ := h
  rw [he, Real.dist_eq]
  exact (hm l u).2.2 i j hij

theorem eventually_strict_joins (ha : IsCosineRoot a) (hj : p.StrictJoins a) :
    ∀ᶠ m : ℕ in atTop, ∀ (l : ℕ) (u : GroupWord p m l),
      u.fanPairSum < π ∧ (∀ i, u.pairSwitchSum i < π) ∧
      ∀ i j : Fin l, i.succ = j.castSucc → u.switchPairSum i j < π := by
  have hδ := lt_min (sub_pos.mpr hj.1) (lt_min (sub_pos.mpr hj.2.1) (sub_pos.mpr hj.2.2))
  filter_upwards [eventually_gap_errors p ha hδ] with m h l u
  obtain ⟨hf, hx, hy⟩ := h l u
  have test {s d b : ℝ} (he : |π - s - d| < b) (hb : b ≤ d) : s < π := by
    linarith only [(abs_lt.mp he).1, hb]
  exact ⟨test hf (min_le_left ..), fun i => test (hx i) ((min_le_right ..).trans (min_le_left ..)),
    fun i j hij => test (hy i j hij) ((min_le_right ..).trans (min_le_right ..))⟩

end GroupWord
end DelaunayDirect.StripConstruction
