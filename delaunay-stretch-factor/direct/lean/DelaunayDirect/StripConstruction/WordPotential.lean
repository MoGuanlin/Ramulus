import DelaunayDirect.StripConstruction.GroupWord
import DelaunayDirect.StripConstruction.MidpointPotential

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set DirectModel

variable {p : GroupProfile} {n k : ℕ}

theorem sum_potential_drop {m : ℕ} (a : Fin (m + 1) → ActiveEdge) (C : ℝ) (V : ℝ → ℝ) :
    (a 0).potential C V - (a (Fin.last m)).potential C V =
      ∑ i : Fin m, ((a i.castSucc).potential C V - (a i.succ).potential C V) := by
  simpa only [neg_sub_neg] using (SwitchRun.sum_step_sub (fun i => -(a i).potential C V)).symm

namespace PairSchedule

variable (s : PairSchedule p n) (C : ℝ) (V : ℝ → ℝ)

def pairLoss (i : Fin n) : ℝ :=
  (s.state i.castSucc).D * PairControl.drop C V (s.μ i) (s.q i).v s.t

theorem step_potential (i : Fin n) :
    (s.state i.castSucc).potential C V - (s.state i.succ).potential C V = s.pairLoss C V i := by
  rw [s.state_succ, ActiveEdge.pair_potential, s.state_r]
  rfl

theorem potential_drop :
    (s.state 0).potential C V - s.finish.potential C V = ∑ i, s.pairLoss C V i := by
  rw [finish, sum_potential_drop]
  exact Finset.sum_congr rfl fun i _ => s.step_potential C V i

end PairSchedule

namespace GroupSchedule

variable (h : GroupSchedule p n) (s : PairSchedule p n)

def switchLoss (C : ℝ) (V : ℝ → ℝ) : ℝ :=
  s.finish.D * (V p.x_star - h.run.ratio s.finish * G_of C V p.y_star)

theorem switch_potential (C : ℝ) (V : ℝ → ℝ) :
    s.finish.potential C V - (h.finish s).potential C V = h.switchLoss s C V := by
  have hx : x (h.finish s).A = x s.finish.A + (h.finish s).D * cos (h.finish s).r := by
    rw [h.finish_r, h.finish_x]
  rw [s.finish.exchange_potential C V _ (h.finish_labels s).2 hx, s.finish_r, h.finish_r]
  rfl

theorem switchLoss_eq {C : ℝ} {V : ℝ → ℝ} (hm : M_of C V p.x_star p.y_star = 0) :
    h.switchLoss s C V =
      s.finish.D * (d_ratio p.b - h.run.ratio s.finish) * G_of C V p.y_star := by
  rw [switchLoss, sub_eq_zero.mp hm, GroupProfile.b, ← sub_mul, mul_assoc]

theorem switchLoss_pos {C : ℝ} {V : ℝ → ℝ} (hm : 0 ≤ M_of C V p.x_star p.y_star)
    (hv : 0 < V p.x_star) : 0 < h.switchLoss s C V := by
  rw [← h.switch_potential]
  apply s.finish.switch_potential_pos C V h.run (h.surplus _).le
  · rwa [s.finish_r]
  · rw [show π - s.finish.r - h.run.b = p.y_star from h.finish_r s, s.finish_r]
    exact hm

end GroupSchedule

namespace GroupWord

variable (w : GroupWord p n k) (C : ℝ) (V : ℝ → ℝ)

theorem group_potential_drop (i : Fin k) :
    (w.boundary i.castSucc).potential C V - (w.boundary i.succ).potential C V =
      (∑ j, (w.group i).pairLoss C V j) + w.schedule.switchLoss (w.group i) C V := by
  rw [← (w.group i).potential_drop, w.pair_zero, ← w.schedule.switch_potential,
    w.boundary_succ, sub_add_sub_cancel]

theorem potential_drop :
    w.fan.initial.potential C V - w.finish.potential C V =
      (∑ i, ∑ j, (w.group i).pairLoss C V j) +
        ∑ i, w.schedule.switchLoss (w.group i) C V := by
  rw [← w.boundary_zero, finish, sum_potential_drop, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => w.group_potential_drop C V i

variable (M : MatchingRootBounds) (a : GroupWord (GroupProfile.ofMatch M) n k)

theorem switchLoss_pos (i : Fin k) :
    0 < a.schedule.switchLoss (a.group i) M.C_circ (M.V_fam M.C_circ) :=
  a.schedule.switchLoss_pos _ M.hmatch.2.2.1.ge
    (M.hmatch.2.1.2 _ (interior_subset (GroupProfile.ofMatch M).x_interior)).1

theorem finish_potential_ofMatch :
    let C := M.C_circ
    let V := M.V_fam C
    a.finish.L - C * x a.finish.A + a.finish.D * V M.y_star =
      a.fan.initial.potential C V - ((∑ i, ∑ j, (a.group i).pairLoss C V j) +
        ∑ i, (a.group i).finish.D *
          (d_ratio (π - M.x_star - M.y_star) - a.schedule.run.ratio (a.group i).finish) *
            G_of C V M.y_star) := by
  have h := (sub_sub_cancel (a.fan.initial.potential M.C_circ (M.V_fam M.C_circ))
    (a.finish.potential M.C_circ (M.V_fam M.C_circ))).symm
  rw [a.potential_drop, ActiveEdge.potential, a.finish_r] at h
  simp_rw [a.schedule.switchLoss_eq _ M.hmatch.2.2.1] at h
  exact h

end GroupWord
end DelaunayDirect.StripConstruction
