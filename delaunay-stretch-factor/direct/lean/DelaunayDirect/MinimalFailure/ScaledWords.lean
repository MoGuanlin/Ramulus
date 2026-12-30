import DelaunayDirect.MinimalFailure.ScaledMoves
import DelaunayDirect.MinimalFailure.PhysicalWords

namespace DelaunayDirect.MinimalFailure
open DirectModel Real
noncomputable section

def ScaledRuns : Endpoint → List MoveStep → Endpoint → Prop
  | a, [], c => a = c
  | a, m :: l, c => a = src m ∧ ScaledMove m ∧ ScaledRuns (dst m) l c

structure ScaledWord (a : Endpoint) (l : List MoveStep) (c : Endpoint) : Prop where
  path : ScaledRuns a l c
  entry : a.2.t = π
  exit : c.2.t = 0

variable {a c : Endpoint} {l p q : List MoveStep} {m : MoveStep}
  {s r : PhysState} {w V : ℝ}

theorem Runs.scaled (h : Runs a l c) : ScaledRuns a l c := by
  induction l generalizing a with
  | nil => exact h
  | cons m l ih => exact ⟨h.1, h.2.1.scaled, ih h.2.2⟩

theorem scaledRuns_append :
    ScaledRuns a (p ++ q) c ↔ ∃ d, ScaledRuns a p d ∧ ScaledRuns d q c := by
  induction p generalizing a with
  | nil => simp [ScaledRuns]
  | cons m p ih => simp [ScaledRuns, ih, and_assoc, ← exists_and_left]

theorem ScaledRuns.move (h : ScaledRuns a l c) (hm : m ∈ l) : ScaledMove m := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, _, _, hv, _⟩ := scaledRuns_append.mp h
  exact hv

def ScaledEndpoint (a : Endpoint) := 0 ≤ a.1 ∧ ClosedState a.2

theorem ScaledMove.ends (h : ScaledMove m) : ScaledEndpoint (src m) ∧ ScaledEndpoint (dst m) := by
  cases m with
  | face w s r =>
    obtain ⟨hw, hs, hr, _⟩ := h
    exact ⟨⟨hw, hs⟩, hw, hr⟩
  | trial w v s r =>
    change ScaledTrial w v s r at h
    exact ⟨⟨h.src_nonneg, h.left⟩, h.dst_nonneg, h.right⟩

theorem ScaledRuns.ends (h : ScaledRuns a l c) (hne : l ≠ []) :
    ScaledEndpoint a ∧ ScaledEndpoint c := by
  induction l generalizing a with
  | nil => contradiction
  | cons m l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    refine ⟨hm.ends.1, ?_⟩
    by_cases e : l = []
    · subst l
      rw [← show dst m = c from ht]
      exact hm.ends.2
    exact (ih ht e).2

theorem ScaledWord.nonempty (h : ScaledWord a l c) : l ≠ [] := by
  rintro rfl
  have e : a = c := h.path
  exact pi_ne_zero (h.entry.symm.trans (e.symm ▸ h.exit : a.2.t = 0))

theorem ScaledWord.ends (h : ScaledWord a l c) : ScaledEndpoint a ∧ ScaledEndpoint c :=
  h.path.ends h.nonempty

namespace Scaled

def trialDirections : List MoveStep → List (ℝ × ℝ)
  | [] => []
  | .face .. :: l => trialDirections l
  | .trial w v s r :: l => (trialMu w v s r, s.φ) :: trialDirections l

def directions (a : Endpoint) (l : List MoveStep) (c : Endpoint) : List (ℝ × ℝ) :=
  (a.1, a.2.φ) :: (trialDirections l ++ [(c.1, c.2.φ)])

def moment (f : ℝ → ℝ) (ds : List (ℝ × ℝ)) : ℝ :=
  (ds.map fun t => t.1 * f t.2).sum

def trialSum (f : ℝ → ℝ) (l : List MoveStep) : ℝ := moment f (trialDirections l)

def S (a : Endpoint) (l : List MoveStep) (c : Endpoint) : ℝ :=
  moment (fun _ => 1) (directions a l c)

def X (a : Endpoint) (l : List MoveStep) (c : Endpoint) : ℝ :=
  moment sin (directions a l c)

def E (V : ℝ) (a : Endpoint) (l : List MoveStep) (c : Endpoint) : ℝ :=
  totalFaceGain l - V * X a l c

theorem mem_trialDirections {t : ℝ × ℝ} : t ∈ trialDirections l ↔
    ∃ w v s r, MoveStep.trial w v s r ∈ l ∧ t = (trialMu w v s r, s.φ) := by
  induction l with
  | nil => simp [trialDirections]
  | cons m l ih =>
    cases m <;> simp [trialDirections, ih, or_and_right, exists_or, and_assoc]

theorem directions_length (a : Endpoint) (l : List MoveStep) (c : Endpoint) :
    (directions a l c).length + faceCount l = l.length + 2 := by
  have ht : (trialDirections l).length + faceCount l = l.length := by
    induction l with
    | nil => rfl
    | cons m l ih =>
      cases m <;> simp [trialDirections, faceCount, MoveStep.isFace] <;> omega
  simp only [directions, List.length_cons, List.length_append, List.length_nil]
  omega

theorem moment_directions (f : ℝ → ℝ) (a : Endpoint) (l : List MoveStep) (c : Endpoint) :
    moment f (directions a l c) = a.1 * f a.2.φ + trialSum f l + c.1 * f c.2.φ := by
  simp [directions, trialSum, moment, add_assoc]

theorem trialSum_cons (f : ℝ → ℝ) (m : MoveStep) (l : List MoveStep) :
    trialSum f (m :: l) = jump m * f m.src.φ + trialSum f l := by
  cases m <;> simp [trialSum, trialDirections, moment, jump, MoveStep.src]

theorem S_eq (a : Endpoint) (l : List MoveStep) (c : Endpoint) :
    S a l c = a.1 + (l.map jump).sum + c.1 := by
  have hs : trialSum (fun _ => 1) l = (l.map jump).sum := by
    induction l with
    | nil => rfl
    | cons m l ih => simp [trialSum_cons, ih]
  simp [S, moment_directions, hs]

theorem X_eq (a : Endpoint) (l : List MoveStep) (c : Endpoint) :
    X a l c = a.1 * sin a.2.φ + totalTrialX l + c.1 * sin c.2.φ := by
  have hx : trialSum sin l = totalTrialX l := by
    induction l with
    | nil => rfl
    | cons m l ih => rw [trialSum_cons, totalTrialX, trialXContrib_eq, ih]
  rw [X, moment_directions, hx]

end Scaled

open Scaled

theorem ClosedState.apex_height (hs : ClosedState s) (hz : sin s.t = 0) :
    s.h = cos s.φ * cos s.t := by
  have lo := hs.lower
  have hi := hs.upper
  simp only [cos_add, cos_sub, hz, mul_zero, add_zero, sub_zero] at lo hi
  exact hi.antisymm lo

theorem ClosedState.apex_price (hs : ClosedState s) (hz : sin s.t = 0) (V : ℝ) :
    markPrice V s = -V * cos s.t * sin s.φ := by
  by_cases hor : Horizontal s
  · rw [markPrice, ite_eq_left hor]
    rcases hor with e | e <;> simp [e]
  have he := hs.label
  rw [hz, abs_nonpos_iff] at he
  rw [(hs.wall_prices hor V).1 (by simp [cos_sub, hz, hs.apex_height hz]), sin_sub, hz, he]
  ring

theorem ScaledWord.heights (h : ScaledWord a l c) :
    a.2.h = -cos a.2.φ ∧ c.2.h = cos c.2.φ := by
  rw [h.ends.1.2.apex_height (by rw [h.entry, sin_pi]),
    h.ends.2.2.apex_height (by rw [h.exit, sin_zero])]
  simp [h.entry, h.exit]

theorem ScaledRuns.excess_eq (h : ScaledRuns a l c) (V : ℝ) :
    excess V l = totalFaceGain l - V * totalTrialX l +
      c.1 * markPrice V c.2 - a.1 * markPrice V a.2 := by
  induction l generalizing a with
  | nil => simp [excess, totalFaceGain, totalTrialX, show a = c from h]
  | cons m l ih =>
    obtain ⟨rfl, _, ht⟩ := h
    change charge V m + excess V l = _
    rw [ih ht, totalFaceGain, totalTrialX]
    simp only [src, dst, charge]
    ring

theorem ScaledWord.excess_eq (h : ScaledWord a l c) (V : ℝ) : excess V l = E V a l c := by
  rw [h.path.excess_eq, h.ends.1.2.apex_price (by rw [h.entry, sin_pi]),
    h.ends.2.2.apex_price (by rw [h.exit, sin_zero]), h.entry, h.exit, cos_pi, cos_zero, E, X_eq]
  ring

theorem ScaledRuns.balance (h : ScaledRuns a l c) : b a = trialSum cos l + b c := by
  induction l generalizing a with
  | nil => simp [trialSum, trialDirections, moment, show a = c from h]
  | cons m l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    rw [trialSum_cons, add_assoc, ← ih ht, hm.balance]
    ring

theorem ScaledWord.balance (h : ScaledWord a l c) : moment cos (directions a l c) = 0 := by
  have hb := h.path.balance
  rw [b, b, h.heights.1, h.heights.2] at hb
  rw [moment_directions]
  linear_combination -hb

theorem ScaledWord.face_balance (h : ScaledWord a (p ++ .face w s r :: q) c) :
    w * s.h = trialSum cos q + c.1 * cos c.2.φ := by
  obtain ⟨_, _, rfl, hm, ht⟩ := scaledRuns_append.mp h.path
  obtain ⟨_, _, _, hh, _⟩ := hm
  have hb : w * r.h = trialSum cos q + c.1 * c.2.h := ht.balance
  rw [hh, hb, h.heights.2]

theorem ScaledRuns.sums_nonneg (h : ScaledRuns a l c) :
    0 ≤ (l.map jump).sum ∧ 0 ≤ totalTrialX l := by
  induction l generalizing a with
  | nil => simp [totalTrialX]
  | cons m l ih =>
    obtain ⟨_, hm, ht⟩ := h
    obtain ⟨hs, hx⟩ := ih ht
    have cs : ClosedState m.src := hm.ends.1.2
    rw [List.map_cons, List.sum_cons, totalTrialX, trialXContrib_eq]
    exact ⟨add_nonneg hm.jump_nonneg hs, add_nonneg (mul_nonneg hm.jump_nonneg
      (sin_nonneg_of_nonneg_of_le_pi cs.φ₀ cs.φπ)) hx⟩

theorem ScaledRuns.weight_le (h : ScaledRuns a l c) : c.1 ≤ a.1 + (l.map jump).sum := by
  induction l generalizing a with
  | nil => simp [show a = c from h]
  | cons m l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact (ih ht).trans (add_le_add hm.weight_le le_rfl)

theorem ScaledWord.endpoint_bounds (h : ScaledWord a l c) :
    a.1 ≤ S a l c ∧ c.1 ≤ S a l c := by
  rw [S_eq]
  have hj := h.path.sums_nonneg.1
  exact ⟨(le_add_of_nonneg_right hj).trans (le_add_of_nonneg_right h.ends.2.1),
    le_add_of_nonneg_left (add_nonneg h.ends.1.1 hj)⟩

theorem ScaledWord.move_bounds (h : ScaledWord a l c) (hm : m ∈ l) :
    m.srcWeight ∈ Set.Icc 0 (S a l c) ∧ m.dstWeight ∈ Set.Icc 0 (S a l c) ∧
    jump m ∈ Set.Icc 0 (S a l c) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, hp, rfl, hv, hq⟩ := scaledRuns_append.mp h.path
  have hw : m.srcWeight ≤ a.1 + (p.map jump).sum := hp.weight_le
  have hs : 0 ≤ m.srcWeight := hv.ends.1.1
  have bound : m.srcWeight + jump m ≤ S a (p ++ m :: q) c := by
    rw [S_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    linarith only [hw, hq.sums_nonneg.1, h.ends.2.1]
  exact ⟨⟨hs, (le_add_of_nonneg_right hv.jump_nonneg).trans bound⟩,
    ⟨hv.ends.2.1, hv.weight_le.trans bound⟩,
    ⟨hv.jump_nonneg, (le_add_of_nonneg_left hs).trans bound⟩⟩

theorem ScaledWord.normalized_face (h : ScaledWord a l c) (hs : S a l c = 1)
    (hm : MoveStep.face w s r ∈ l) : w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← hs]
  exact (h.move_bounds hm).1

theorem ScaledWord.direction_bounds (h : ScaledWord a l c) {t : ℝ × ℝ}
    (ht : t ∈ directions a l c) : t.1 ∈ Set.Icc 0 (S a l c) ∧ t.2 ∈ Set.Icc 0 π := by
  rw [directions, List.mem_cons, List.mem_append, List.mem_singleton] at ht
  rcases ht with rfl | ht | rfl
  · obtain ⟨hw, hs⟩ := h.ends.1
    exact ⟨⟨hw, h.endpoint_bounds.1⟩, hs.φ₀, hs.φπ⟩
  · obtain ⟨w, v, s, r, hm, rfl⟩ := mem_trialDirections.mp ht
    have hs : ClosedState s := (h.path.move hm).ends.1.2
    exact ⟨(h.move_bounds hm).2.2, hs.φ₀, hs.φπ⟩
  · obtain ⟨hw, hs⟩ := h.ends.2
    exact ⟨⟨hw, h.endpoint_bounds.2⟩, hs.φ₀, hs.φπ⟩

theorem Runs.apex_sums (h : Runs a l c) (he : a.2.IsEntry) (hx : c.2.IsExit) :
    ScaledWord a l c ∧ 0 < S a l c ∧ 0 < X a l c := by
  have hw : ScaledWord a l c := ⟨h.scaled, he.2.2.1, hx.2.2.1⟩
  have ha : 0 < a.1 := by
    cases l with
    | nil => exact (hw.nonempty rfl).elim
    | cons m l =>
      obtain ⟨rfl, hm, _⟩ := h
      cases m <;> exact hm.1
  refine ⟨hw, ha.trans_le hw.endpoint_bounds.1, ?_⟩
  rw [X_eq]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos ha (sin_pos_of_pos_of_lt_pi he.1 he.2.1)) hw.path.sums_nonneg.2)
    (mul_nonneg hw.ends.2.1 (sin_pos_of_pos_of_lt_pi hx.1 hx.2.1).le)

theorem physical_scaled (A : PhysWord) :
    ∃ a c, ScaledWord a A.moves c ∧ 0 < S a A.moves c ∧
      0 < X a A.moves c ∧ X a A.moves c = A.X_denom := by
  obtain ⟨m, hm, he⟩ := A.hhead
  obtain ⟨n, hn, hx⟩ := A.hlast
  obtain ⟨hw, hs, hX⟩ := (runs_of_composable A.hcomp hm hn).apex_sums he hx
  refine ⟨_, _, hw, hs, hX, ?_⟩
  simp [X_eq, src, dst, PhysWord.X_denom, PhysWord.w_in, PhysWord.w_out,
    PhysWord.φ_in, PhysWord.φ_out, hm, hn]

theorem Shortest.scaled (h : Shortest V a l c) (he : a.2.IsEntry) (hx : c.2.IsExit) :
    ScaledWord a l c ∧ 0 < S a l c ∧ 0 < E V a l c := by
  obtain ⟨hw, hs, _⟩ := h.path.apex_sums he hx
  exact ⟨hw, hs, h.pos.trans_eq (hw.excess_eq V)⟩

end
end DelaunayDirect.MinimalFailure
