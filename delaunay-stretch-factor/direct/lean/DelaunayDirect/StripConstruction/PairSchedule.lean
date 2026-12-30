import DelaunayDirect.NumericInterface
import DelaunayDirect.StripConstruction.BalancedFanAndPair

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

structure GroupProfile where
  x_star : ℝ
  y_star : ℝ
  β : ℝ → ℝ
  hx : x_star ∈ Icc (128688 / 10 ^ 5) (128690 / 10 ^ 5)
  hy : y_star ∈ Icc (117180 / 10 ^ 5) (117182 / 10 ^ 5)
  beta_mem : ∀ r ∈ domR, β r ∈ Ioo 0 (π / 2)
  beta_continuousOn : ContinuousOn β domR
  beta_deriv_neg : ∀ r ∈ interior domR, deriv β r < 0

namespace GroupProfile

def ofMatch (M : MatchingRootBounds) : GroupProfile where
  x_star := M.x_star
  y_star := M.y_star
  β := M.beta_fam M.C_circ
  hx := M.hmatch.1.2.1
  hy := M.hmatch.1.2.2
  beta_mem := M.hbeta_mem M.C_circ M.hmatch.1.1
  beta_continuousOn r hr :=
    (differentiableAt_of_deriv_ne_zero (M.hbeta_deriv r hr).1.ne).continuousAt.continuousWithinAt
  beta_deriv_neg r hr := (M.hbeta_deriv r (interior_subset hr)).1

variable (p : GroupProfile)

def b : ℝ := π - p.x_star - p.y_star

theorem b_bounds : 0 < p.b ∧ p.b < 684 / 1000 := by
  unfold b
  constructor
  · linarith [p.hx.2, p.hy.2, pi_gt_three]
  · linarith [p.hx.1, p.hy.1, pi_lt_d4]

theorem b_le_one : p.b ≤ 1 := by linarith [p.b_bounds.2]

def starts : Set ℝ := Ioo (82 / 100) p.x_star

theorem fan_start {n : ℕ} (F : Fan n) : F.initial.r ∈ p.starts := by
  refine ⟨F.initial_data.2.2.2.1, ?_⟩
  change π / 2 - F.b < _
  linarith [pi_lt_d2, F.hb.1, p.hx.1]

theorem y_start : p.y_star ∈ p.starts :=
  ⟨by linarith [p.hy.1], by linarith [p.hy.2, p.hx.1]⟩

theorem segment_interior {r : ℝ} (hr : r ∈ p.starts) :
    Icc r p.x_star ⊆ interior domR := by
  rw [domR, interior_Icc]
  exact Icc_subset_Ioo hr.1 (by linarith [p.hx.2])

theorem x_interior : p.x_star ∈ interior domR :=
  p.segment_interior p.y_start (right_mem_Icc.mpr p.y_start.2.le)

theorem y_interior : p.y_star ∈ interior domR :=
  p.segment_interior p.y_start (left_mem_Icc.mpr p.y_start.2.le)

theorem beta_strictAntiOn : StrictAntiOn p.β domR :=
  strictAntiOn_of_deriv_neg (convex_Icc ..) p.beta_continuousOn p.beta_deriv_neg

theorem beta_x_pos : 0 < p.β p.x_star :=
  (p.beta_mem _ (interior_subset p.x_interior)).1

theorem control_range : Icc (p.β p.x_star) (p.β (82 / 100)) ⊆ Ioo 0 (π / 2) :=
  Icc_subset_Ioo p.beta_x_pos (p.beta_mem _ (left_mem_Icc.mpr (by norm_num))).2

end GroupProfile

structure PairSchedule (p : GroupProfile) (n : ℕ) where
  start : ActiveEdge
  hr : start.r ∈ p.starts
  hn : 0 < n
  small : 1 / (n : ℝ) < p.β p.x_star

namespace PairSchedule

variable {p : GroupProfile} {n : ℕ} (s : PairSchedule p n)

def firstIdx : Fin n := ⟨0, s.hn⟩

def lastIdx : Fin n :=
  (Fin.last n).pred (Fin.ne_of_gt (show (0 : Fin (n + 1)) < Fin.last n from s.hn))

theorem lastIdx_succ : s.lastIdx.succ = Fin.last n := Fin.succ_pred ..

def t : ℝ := (p.x_star - s.start.r) / (2 * n)

include s in
theorem n_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr s.hn

theorem t_pos : 0 < s.t := div_pos (sub_pos.mpr s.hr.2) (mul_pos (by norm_num) s.n_pos)

theorem t_lt_one_div : s.t < 1 / (n : ℝ) := by
  have hn := s.n_pos
  unfold t
  field_simp
  linarith [p.hx.2, s.hr.1]

def direction (i : Fin (n + 1)) : ℝ := s.start.r + 2 * i.val * s.t

theorem direction_zero : s.direction 0 = s.start.r := by simp [direction]

theorem direction_last : s.direction (Fin.last n) = p.x_star := by
  have hn := s.n_pos
  rw [direction, Fin.val_last, t, mul_div_cancel₀ _ (by positivity), add_sub_cancel]

theorem direction_succ (i : Fin n) :
    s.direction i.succ = s.direction i.castSucc + 2 * s.t := by
  simp only [direction, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

theorem direction_strictMono : StrictMono s.direction := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [s.direction_succ]
  exact lt_add_of_pos_right _ (mul_pos (by norm_num) s.t_pos)

theorem direction_mem (i : Fin (n + 1)) : s.direction i ∈ Icc s.start.r p.x_star := by
  rw [← s.direction_zero, ← s.direction_last]
  exact ⟨s.direction_strictMono.monotone (Fin.zero_le i),
    s.direction_strictMono.monotone (Fin.le_last i)⟩

def μ (i : Fin n) : ℝ := s.direction i.castSucc + s.t

theorem midpoint_eq (i : Fin n) :
    s.μ i = s.start.r + (2 * i.val + 1) * s.t := by
  rw [μ, direction, Fin.val_castSucc]
  ring

theorem midpoint_strictMono : StrictMono s.μ := fun _ _ hij =>
  add_lt_add_left (s.direction_strictMono (Fin.strictMono_castSucc hij)) s.t

theorem midpoint_step (i j : Fin n) (hij : i.succ = j.castSucc) :
    s.μ j = s.μ i + 2 * s.t := by
  rw [μ, μ, ← hij, s.direction_succ]
  ring

theorem midpoint_between (i : Fin n) :
    s.direction i.castSucc < s.μ i ∧ s.μ i < s.direction i.succ := by
  rw [μ, s.direction_succ]
  constructor <;> linarith only [s.t_pos]

theorem midpoint_mem (i : Fin n) : s.μ i ∈ Ioo s.start.r p.x_star :=
  ⟨(s.direction_mem i.castSucc).1.trans_lt (s.midpoint_between i).1,
   (s.midpoint_between i).2.trans_le (s.direction_mem i.succ).2⟩

theorem midpoint_interior (i : Fin n) : s.μ i ∈ interior domR :=
  p.segment_interior s.hr (Ioo_subset_Icc_self (s.midpoint_mem i))

theorem beta_bounds (i : Fin n) : p.β (s.μ i) ∈ Ioo (p.β p.x_star) (p.β (82 / 100)) := by
  have hm := interior_subset (s.midpoint_interior i)
  exact ⟨p.beta_strictAntiOn hm (interior_subset p.x_interior) (s.midpoint_mem i).2,
    p.beta_strictAntiOn (left_mem_Icc.mpr (by norm_num)) hm (s.hr.1.trans (s.midpoint_mem i).1)⟩

def q (i : Fin n) : PairControl where
  t := s.t
  v := p.β (s.μ i)
  ht := s.t_pos
  htv := s.t_lt_one_div.trans (s.small.trans (s.beta_bounds i).1)
  hv := (p.control_range (Ioo_subset_Icc_self (s.beta_bounds i))).2

theorem hasDerivAt_midpoint (M : MatchingRootBounds) (a : PairSchedule (GroupProfile.ofMatch M) n)
    (i : Fin n) : HasDerivAt (M.V_fam M.C_circ)
      (odeObj M.C_circ (a.μ i) (M.V_fam M.C_circ (a.μ i)) (a.q i).v) (a.μ i) := by
  have hm := a.midpoint_interior i
  have hj := interior_subset hm
  have hd := (M.hmatch.2.1.2 _ hj).2.hasDerivAt (mem_interior_iff_mem_nhds.mp hm)
  refine hd.congr_deriv ?_
  unfold odeRHS
  refine IsLeast.csInf_eq ⟨⟨(a.q i).v, M.hbeta_mem _ M.hmatch.1.1 _ hj, rfl⟩, ?_⟩
  rintro _ ⟨j, hj', rfl⟩
  exact M.hbeta_min _ M.hmatch.1.1 _ hj j hj'

def state : Fin (n + 1) → ActiveEdge :=
  Fin.induction s.start (fun i e => e.pair (s.q i))

theorem state_zero : s.state 0 = s.start := rfl

theorem state_succ (i : Fin n) :
    s.state i.succ = (s.state i.castSucc).pair (s.q i) := by
  unfold state
  rw [Fin.induction_succ]

theorem state_r (i : Fin (n + 1)) : (s.state i).r = s.direction i := by
  induction i using Fin.induction with
  | zero => exact s.direction_zero.symm
  | succ i ih =>
    rw [s.state_succ, s.direction_succ]
    exact congrArg (fun r => r + 2 * s.t) ih

theorem state_interior (i : Fin (n + 1)) : (s.state i).r ∈ interior domR := by
  rw [s.state_r]
  exact p.segment_interior s.hr (s.direction_mem i)

theorem control_at_midpoint (i : Fin n) :
    (s.q i).t = s.t ∧ (s.q i).v = p.β ((s.state i.castSucc).r + s.t) := by
  rw [s.state_r]
  exact ⟨rfl, rfl⟩

theorem D_strictAnti : StrictAnti (fun i => (s.state i).D) := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  rw [s.state_succ]
  exact mul_lt_of_lt_one_right (s.state i.castSucc).pos (s.q i).d_mem.2

def finish : ActiveEdge := s.state (Fin.last n)

theorem finish_r : s.finish.r = p.x_star := (s.state_r _).trans s.direction_last

theorem finish_D_lt : s.finish.D < s.start.D :=
  s.D_strictAnti (show (0 : Fin (n + 1)) < Fin.last n from s.hn)

end PairSchedule
end DelaunayDirect.StripConstruction
