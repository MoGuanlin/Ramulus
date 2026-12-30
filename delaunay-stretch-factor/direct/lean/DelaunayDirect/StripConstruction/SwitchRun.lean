module

public import DelaunayDirect.StripConstruction.SwitchAngles

@[expose] public noncomputable section
namespace DelaunayDirect.StripConstruction

open Real
open scoped EuclideanGeometry

structure SwitchRun (m : ℕ) where
  hm : 0 < m
  q : Fin m → SwitchControl
  fold : ∀ i j : Fin m, i.succ = j.castSucc → (q i).θ - (q i).δ ≤ (q j).θ
  turn_le : (∑ i, (q i).δ) ≤ 1

namespace SwitchRun

variable {m : ℕ} (w : SwitchRun m) (e : ActiveEdge)

def b : ℝ := ∑ i, (w.q i).δ

theorem b_mem : 0 < w.b ∧ w.b ≤ 1 :=
  ⟨Finset.sum_pos (fun i _ => (w.q i).hδ) ⟨⟨0, w.hm⟩, Finset.mem_univ _⟩, w.turn_le⟩

def state : Fin (m + 1) → SwitchState e :=
  Fin.induction (SwitchState.start e) (fun i z => z.step (w.q i))

theorem state_zero : w.state e 0 = SwitchState.start e := rfl

theorem state_succ (i : Fin m) :
    w.state e i.succ = (w.state e i.castSucc).step (w.q i) := by
  unfold state
  rw [Fin.induction_succ]

theorem u_strictMono : StrictMono (fun i => (w.state e i).u) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [w.state_succ]
  exact lt_add_of_pos_right _ (w.q i).hδ

theorem D_strictAnti : StrictAnti (fun i => (w.state e i).D) := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  rw [w.state_succ]
  exact (w.state e i.castSucc).radius_lt _

theorem S_strictMono : StrictMono (fun i => (w.state e i).S) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [w.state_succ]
  exact lt_add_of_pos_right _ ((w.state e i.castSucc).side_pos _)

theorem opposite_sum (i j : Fin m) (h : i.succ = j.castSucc) :
    ∠ (w.state e i.succ).B (w.state e i.castSucc).B e.A +
      ∠ (w.state e i.succ).B (w.state e j.succ).B e.A ≤ π := by
  rw [w.state_succ e j, ← h, w.state_succ e i, SwitchState.fold_iff]
  exact w.fold i j h

def finish : SwitchState e := w.state e (Fin.last m)

def length : ℝ := ∑ i : Fin m, (w.state e i.castSucc).D * (w.q i).s

theorem length_eq_dist_sum :
    w.length e = ∑ i : Fin m, dist (w.state e i.succ).B (w.state e i.castSucc).B := by
  simp only [length, state_succ, SwitchState.moving_length]

theorem sum_step_sub (f : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]

theorem finish_u : (w.finish e).u = w.b := by
  simpa only [finish, b, state_succ, SwitchState.step, add_sub_cancel_left, state_zero,
    SwitchState.start, sub_zero] using (sum_step_sub (fun i => (w.state e i).u)).symm

theorem finish_S : (w.finish e).S = w.length e := by
  simpa only [finish, length, state_succ, SwitchState.step, add_sub_cancel_left, state_zero,
    SwitchState.start, sub_zero] using (sum_step_sub (fun i => (w.state e i).S)).symm

theorem label_eq (i : Fin (m + 1)) :
    (w.state e i).f = min (e.low + (w.state e i).S) (e.L + (w.state e i).D) := by
  induction i using Fin.induction with
  | zero =>
    simp only [state_zero, SwitchState.start, add_zero, ActiveEdge.low]
    exact (min_eq_left (by linarith [e.pos])).symm
  | succ i ih =>
    rw [w.state_succ, SwitchState.step_clip _ _ ih, add_assoc]
    rfl

theorem saturated_iff (i : Fin (m + 1)) :
    (w.state e i).f = e.L + (w.state e i).D ↔ e.D + (w.state e i).D ≤ (w.state e i).S := by
  rw [w.label_eq, min_eq_right_iff, ActiveEdge.low]
  constructor <;> intro h <;> linarith

theorem stays_saturated {i j : Fin (m + 1)} (hij : i ≤ j)
    (hi : (w.state e i).f = e.L + (w.state e i).D) :
    (w.state e j).f = e.L + (w.state e j).D := by
  rw [w.saturated_iff] at hi ⊢
  exact (add_le_add_right ((w.D_strictAnti e).antitone hij) _).trans
    (hi.trans ((w.S_strictMono e).monotone hij))

theorem finish_saturated_iff :
    (w.finish e).f = e.L + (w.finish e).D ↔ e.D + (w.finish e).D ≤ w.length e := by
  rw [← w.finish_S]
  exact w.saturated_iff e (Fin.last m)

end SwitchRun

def conjPt (p : Pt) : Pt := !₂[x p, -y p]

theorem conjPt_x (p : Pt) : x (conjPt p) = x p := rfl

theorem conjPt_dist (p q : Pt) : dist (conjPt p) (conjPt q) = dist p q := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_coordinates, dist_sq_coordinates]
  simp [conjPt, x, y]
  ring

theorem conjPt_reverse_ray {A B : Pt} {D α : ℝ} (h : A - B = ray D α) :
    conjPt B - conjPt A = ray D (π - α) := by
  have hx := congrArg x h
  have hy := congrArg y h
  ext i
  fin_cases i <;> simp [conjPt, x, y, ray, cos_pi_sub, sin_pi_sub] at hx hy ⊢ <;> linarith

namespace ActiveEdge

variable {m : ℕ} (e : ActiveEdge) (w : SwitchRun m)

def switch (_h : e.D + (w.finish e).D ≤ w.length e) : ActiveEdge where
  A := conjPt (w.finish e).B
  B := conjPt e.A
  D := (w.finish e).D
  r := π - e.r - w.b
  L := e.L + (w.finish e).D
  pos := (w.finish e).pos
  cross := by
    rw [sub_sub, ← w.finish_u e]
    exact conjPt_reverse_ray (w.finish e).radius

theorem switch_labels (h : e.D + (w.finish e).D ≤ w.length e) :
    (e.switch w h).L = (w.finish e).f ∧ (e.switch w h).low = e.L :=
  ⟨((w.finish_saturated_iff e).mpr h).symm, add_sub_cancel_right _ _⟩

theorem switch_x (h : e.D + (w.finish e).D ≤ w.length e) :
    x (e.switch w h).A = x e.A + (w.finish e).D * cos (π - e.r - w.b) := by
  have hx := congrArg x (e.switch w h).cross
  change x (e.switch w h).A - x (conjPt e.A) = (w.finish e).D * cos (π - e.r - w.b) at hx
  rw [conjPt_x] at hx
  exact sub_eq_iff_eq_add'.mp hx

end ActiveEdge
end DelaunayDirect.StripConstruction
