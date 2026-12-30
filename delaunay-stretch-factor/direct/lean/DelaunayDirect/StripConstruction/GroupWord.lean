import DelaunayDirect.StripConstruction.GroupSchedule

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set Filter DirectModel

theorem Fan.spoke_le_two {n : ℕ} (F : Fan n) {j : ℕ} (hj : j ≤ n) :
    dist (F.P j) Fan.base ≤ 2 := by
  rw [F.spoke_length hj]
  exact mul_le_of_le_one_right (by norm_num) (cos_le_one _)

theorem Fan.initial_D_le_two {n : ℕ} (F : Fan n) : F.initial.D ≤ 2 :=
  mul_le_of_le_one_right (by norm_num) (cos_le_one F.b)

structure GroupWord (p : GroupProfile) (n k : ℕ) where
  schedule : GroupSchedule p n
  fan : Fan n
  hk : 0 < k

namespace GroupWord

variable {p : GroupProfile} {n k : ℕ}

def ofSize (h : GroupSchedule p n) (hk : 0 < k) : GroupWord p n k :=
  ⟨h, Fan.ofSize h.hn, hk⟩

variable (w : GroupWord p n k)

def group (i : Fin k) : PairSchedule p n :=
  (fun s => w.schedule.later (w.schedule.finish s) (w.schedule.finish_r s))^[i.val]
    (w.schedule.first w.fan)

theorem group_first : w.group ⟨0, w.hk⟩ = w.schedule.first w.fan := rfl

theorem group_next (i j : Fin k) (hij : i.succ = j.castSucc) :
    w.group j = w.schedule.later (w.schedule.finish (w.group i))
      (w.schedule.finish_r (w.group i)) := by
  have hv : i.val + 1 = j.val := congrArg Fin.val hij
  unfold group
  rw [← hv, Function.iterate_succ_apply']

def boundary : Fin (k + 1) → ActiveEdge :=
  Fin.cases w.fan.initial (fun i => w.schedule.finish (w.group i))

def firstPoint (j : Fin (k + 1)) : Pt :=
  if Even j.val then (w.boundary j).A else conjPt (w.boundary j).B

def secondPoint (j : Fin (k + 1)) : Pt :=
  if Even j.val then (w.boundary j).B else conjPt (w.boundary j).A

theorem boundary_zero : w.boundary 0 = w.fan.initial := rfl

theorem boundary_succ (i : Fin k) :
    w.boundary i.succ = w.schedule.finish (w.group i) := Fin.cases_succ i

theorem group_start (i : Fin k) : (w.group i).start = w.boundary i.castSucc := by
  cases he : i.castSucc using Fin.cases with
  | zero =>
    have h0 : i = ⟨0, w.hk⟩ := Fin.castSucc_injective _ he
    rw [h0, w.group_first, w.boundary_zero]
    rfl
  | succ j =>
    rw [w.group_next j i he.symm, w.boundary_succ]
    rfl

theorem boundary_r (j : Fin (k + 1)) (hj : j ≠ 0) : (w.boundary j).r = p.y_star := by
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
  rw [w.boundary_succ, w.schedule.finish_r]

theorem later_start_r (i : Fin k) (hi : 0 < i.val) : (w.group i).start.r = p.y_star := by
  rw [w.group_start]
  exact w.boundary_r _ (Fin.ne_of_gt hi)

theorem boundary_interior (j : Fin (k + 1)) : (w.boundary j).r ∈ interior domR := by
  by_cases hj : j = 0
  · rw [hj, w.boundary_zero]
    exact (w.schedule.first w.fan).state_interior 0
  rw [w.boundary_r j hj]
  exact p.y_interior

theorem pair_zero (i : Fin k) : (w.group i).state 0 = w.boundary i.castSucc :=
  ((w.group i).state_zero).trans (w.group_start i)

theorem pair_last_r (i : Fin k) : ((w.group i).state (Fin.last n)).r = p.x_star :=
  (w.group i).finish_r

def switchState (i : Fin k) : Fin (n + 1) → SwitchState (w.group i).finish :=
  w.schedule.run.state (w.group i).finish

theorem switch_zero (i : Fin k) :
    w.switchState i 0 = SwitchState.start (w.group i).finish := rfl

theorem switch_succ (i : Fin k) (j : Fin n) :
    w.switchState i j.succ = (w.switchState i j.castSucc).step (w.schedule.run.q j) :=
  w.schedule.run.state_succ _ j

theorem exchange (i : Fin k) :
    let a := (w.group i).finish
    let z := w.switchState i (Fin.last n)
    let e := w.boundary i.succ
    e.A = conjPt z.B ∧ e.B = conjPt a.A ∧ e.D = z.D ∧ e.L = z.f ∧ e.low = a.L := by
  rw [w.boundary_succ]
  exact ⟨rfl, rfl, rfl, w.schedule.finish_labels _⟩

def lastGroup : Fin k :=
  (Fin.last k).pred (Fin.ne_of_gt (show (0 : Fin (k + 1)) < Fin.last k from w.hk))

theorem lastGroup_succ : w.lastGroup.succ = Fin.last k := Fin.succ_pred ..

def finish : ActiveEdge := w.boundary (Fin.last k)

theorem finish_eq : w.finish = w.schedule.finish (w.group w.lastGroup) := by
  rw [finish, ← w.lastGroup_succ, w.boundary_succ]

theorem finish_r : w.finish.r = p.y_star := by rw [w.finish_eq, w.schedule.finish_r]

theorem faces_pos :
    (∀ j : ℕ, j + 1 ≤ n → PositiveFace (w.fan.P j) Fan.base (w.fan.P (j + 1))) ∧
    (∀ (i : Fin k) (j : Fin n),
      let e := (w.group i).state j.castSucc
      let f := (w.group i).state j.succ
      PositiveFace e.A e.B f.B ∧ PositiveFace e.A f.B f.A) ∧
    ∀ (i : Fin k) (j : Fin n),
      PositiveFace (w.group i).finish.A (w.switchState i j.castSucc).B
        (w.switchState i j.succ).B := by
  refine ⟨fun _ hj => w.fan.face_pos hj, fun i j => ?_, fun i j => ?_⟩
  · rw [PairSchedule.state_succ]
    exact ActiveEdge.pair_pos ..
  · rw [w.switch_succ]
    exact SwitchState.face_pos ..

theorem boundary_D_lt (i : Fin k) :
    (w.boundary i.succ).D < d_ratio p.b * (w.boundary i.castSucc).D := by
  rw [w.boundary_succ, ← w.group_start]
  exact w.schedule.finish_D_lt _

theorem boundary_D_strictAnti : StrictAnti (fun j => (w.boundary j).D) := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => (w.boundary_D_lt i).trans ?_
  exact mul_lt_of_lt_one_left (w.boundary i.castSucc).pos (d_ratio_mem p.b_bounds.1 p.b_le_one).2

theorem boundary_D_le_two (j : Fin (k + 1)) : (w.boundary j).D ≤ 2 :=
  (w.boundary_D_strictAnti.antitone (Fin.zero_le j)).trans w.fan.initial_D_le_two

theorem pair_D_le (i : Fin k) (j : Fin (n + 1)) :
    ((w.group i).state j).D ≤ (w.boundary i.castSucc).D := by
  rw [← w.pair_zero]
  exact (w.group i).D_strictAnti.antitone (Fin.zero_le j)

theorem switch_D_le (i : Fin k) (j : Fin (n + 1)) :
    (w.switchState i j).D ≤ (w.group i).finish.D :=
  (w.schedule.run.D_strictAnti (w.group i).finish).antitone (Fin.zero_le j)

theorem pair_D_le_two (i : Fin k) (j : Fin (n + 1)) : ((w.group i).state j).D ≤ 2 :=
  (w.pair_D_le i j).trans (w.boundary_D_le_two _)

theorem switch_D_le_two (i : Fin k) (j : Fin (n + 1)) : (w.switchState i j).D ≤ 2 :=
  (w.switch_D_le i j).trans (w.pair_D_le_two i (Fin.last n))

theorem boundary_D_le_pow (j : Fin (k + 1)) :
    (w.boundary j).D ≤ 2 * d_ratio p.b ^ j.val := by
  induction j using Fin.induction with
  | zero =>
    rw [Fin.val_zero, pow_zero, mul_one]
    exact w.fan.initial_D_le_two
  | succ i ih =>
    have hd := (d_ratio_mem p.b_bounds.1 p.b_le_one).1
    calc
      _ ≤ d_ratio p.b * (w.boundary i.castSucc).D := (w.boundary_D_lt i).le
      _ ≤ d_ratio p.b * (2 * d_ratio p.b ^ i.castSucc.val) := mul_le_mul_of_nonneg_left ih hd.le
      _ = _ := by rw [Fin.val_castSucc, Fin.val_succ, pow_succ', mul_left_comm]

theorem finish_D_le : w.finish.D ≤ 2 * d_ratio p.b ^ k :=
  w.boundary_D_le_pow (Fin.last k)

theorem eventually_ofMatch (M : MatchingRootBounds) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k →
      ∃ w : GroupWord (GroupProfile.ofMatch M) n k,
        w.finish.r = M.y_star ∧
        w.finish.D ≤ 2 * d_ratio (π - M.x_star - M.y_star) ^ k ∧
        ∀ (i : Fin k) (j : Fin (n + 1)),
          ((w.group i).state j).D ≤ 2 ∧ (w.switchState i j).D ≤ 2 := by
  filter_upwards [GroupSchedule.eventually_valid (GroupProfile.ofMatch M)] with n h
  intro k hk
  let a := ofSize h hk
  exact ⟨a, a.finish_r, a.finish_D_le, fun i j => ⟨a.pair_D_le_two i j, a.switch_D_le_two i j⟩⟩

end GroupWord
end DelaunayDirect.StripConstruction
