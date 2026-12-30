import DelaunayDirect.MinimalFailure.ApexReduction
import DelaunayDirect.MinimalFailure.ScaledWords

namespace DelaunayDirect.MinimalFailure
open DirectModel Real
noncomputable section

namespace Scaled

def scaleWeight {α : Type*} (k : ℝ) (p : ℝ × α) : ℝ × α := (k * p.1, p.2)

def scaleMove (k : ℝ) : MoveStep → MoveStep
  | .face w s r => .face (k * w) s r
  | .trial w v s r => .trial (k * w) (k * v) s r

theorem src_scaleMove (k : ℝ) (m : MoveStep) :
    src (scaleMove k m) = scaleWeight k (src m) := by
  cases m <;> rfl

theorem dst_scaleMove (k : ℝ) (m : MoveStep) :
    dst (scaleMove k m) = scaleWeight k (dst m) := by
  cases m <;> rfl

theorem isFace_scaleMove (k : ℝ) (m : MoveStep) :
    (scaleMove k m).isFace = m.isFace := by
  cases m <;> rfl

theorem pattern_rescale (k : ℝ) (l : List MoveStep) :
    (l.map (scaleMove k)).map MoveStep.isFace = l.map MoveStep.isFace := by
  simp [List.map_map, Function.comp_def, isFace_scaleMove]

theorem faceCount_rescale (k : ℝ) (l : List MoveStep) :
    faceCount (l.map (scaleMove k)) = faceCount l := by
  induction l <;> simp [faceCount, isFace_scaleMove, *]

theorem trialMu_rescale (k w v : ℝ) (s r : PhysState) :
    trialMu (k * w) (k * v) s r = k * trialMu w v s r := by
  simp only [trialMu, mul_sub, mul_assoc]

theorem jump_rescale (k : ℝ) (m : MoveStep) : jump (scaleMove k m) = k * jump m := by
  cases m <;> simp [scaleMove, jump, trialMu_rescale]

theorem trialDirections_rescale (k : ℝ) (l : List MoveStep) :
    trialDirections (l.map (scaleMove k)) = (trialDirections l).map (scaleWeight k) := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    cases m <;> simp [scaleMove, trialDirections, trialMu_rescale, scaleWeight, ih]

theorem directions_rescale (k : ℝ) (a : Endpoint) (l : List MoveStep) (c : Endpoint) :
    directions (scaleWeight k a) (l.map (scaleMove k)) (scaleWeight k c) =
      (directions a l c).map (scaleWeight k) := by
  simp [directions, trialDirections_rescale, scaleWeight]

theorem moment_rescale (k : ℝ) (f : ℝ → ℝ) (ds : List (ℝ × ℝ)) :
    moment f (ds.map (scaleWeight k)) = k * moment f ds := by
  simp only [moment, List.map_map, Function.comp_def, scaleWeight, mul_assoc]
  exact List.sum_map_mul_left ds (fun t => t.1 * f t.2) k

theorem S_rescale (k : ℝ) (a : Endpoint) (l : List MoveStep) (c : Endpoint) :
    S (scaleWeight k a) (l.map (scaleMove k)) (scaleWeight k c) = k * S a l c := by
  rw [S, directions_rescale, moment_rescale, S]

theorem X_rescale (k : ℝ) (a : Endpoint) (l : List MoveStep) (c : Endpoint) :
    X (scaleWeight k a) (l.map (scaleMove k)) (scaleWeight k c) = k * X a l c := by
  rw [X, directions_rescale, moment_rescale, X]

theorem totalFaceGain_rescale (k : ℝ) (l : List MoveStep) :
    totalFaceGain (l.map (scaleMove k)) = k * totalFaceGain l := by
  induction l with
  | nil => simp [totalFaceGain]
  | cons m l ih =>
    cases m <;> simp [totalFaceGain, scaleMove, MoveStep.faceContrib, ih, mul_add, mul_assoc]

theorem E_rescale (k V : ℝ) (a : Endpoint) (l : List MoveStep) (c : Endpoint) :
    E V (scaleWeight k a) (l.map (scaleMove k)) (scaleWeight k c) = k * E V a l c := by
  rw [E, totalFaceGain_rescale, X_rescale, E, mul_sub, mul_left_comm k V]

end Scaled

open Scaled

variable {k w v V : ℝ} {s r : PhysState} {m : MoveStep} {a c : Endpoint} {l : List MoveStep}

theorem TrialEquations.rescale (h : TrialEquations w v s r) (k : ℝ) :
    TrialEquations (k * w) (k * v) s r := by
  constructor
  · simpa only [x, mul_assoc] using congrArg (k * ·) h.width
  · simpa only [b, trialMu_rescale, mul_sub, mul_assoc] using congrArg (k * ·) h.height
  · simpa only [D, mul_assoc] using congrArg (k * ·) h.label

theorem ScaledTrial.rescale (h : ScaledTrial w v s r) (hk : 0 ≤ k) :
    ScaledTrial (k * w) (k * v) s r := by
  refine ⟨h.toTrialEquations.rescale k, mul_nonneg hk h.src_nonneg, mul_nonneg hk h.dst_nonneg,
    h.left, h.right, h.orient, h.order, ?_⟩
  rw [trialMu_rescale]
  exact mul_nonneg hk h.mu_nonneg

theorem ScaledMove.rescale (h : ScaledMove m) (hk : 0 ≤ k) : ScaledMove (scaleMove k m) := by
  cases m with
  | face => exact ⟨mul_nonneg hk h.1, h.2⟩
  | trial => exact ScaledTrial.rescale h hk

theorem ScaledRuns.rescale (h : ScaledRuns a l c) (hk : 0 ≤ k) :
    ScaledRuns (scaleWeight k a) (l.map (scaleMove k)) (scaleWeight k c) := by
  induction l generalizing a with
  | nil => exact congrArg (scaleWeight k) (show a = c from h)
  | cons m l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    rw [List.map_cons, ScaledRuns, src_scaleMove, dst_scaleMove]
    exact ⟨rfl, hm.rescale hk, ih ht⟩

theorem ScaledWord.rescale (h : ScaledWord a l c) (hk : 0 ≤ k) :
    ScaledWord (scaleWeight k a) (l.map (scaleMove k)) (scaleWeight k c) :=
  ⟨h.path.rescale hk, h.entry, h.exit⟩

theorem ClosedTrial.rescale (h : ClosedTrial w v s r) (hk : 0 < k) :
    ClosedTrial (k * w) (k * v) s r := by
  apply (h.scaled.rescale hk.le).closed
  obtain ⟨hw, _, _, _, ps, _⟩ := h
  exact mul_pos (mul_pos hk hw) ps

theorem ClosedMove.rescale (h : ClosedMove m) (hk : 0 < k) : ClosedMove (scaleMove k m) := by
  cases m with
  | face => exact ⟨mul_pos hk h.1, h.2⟩
  | trial => exact ClosedTrial.rescale h hk

theorem Runs.rescale (h : Runs a l c) (hk : 0 < k) :
    Runs (scaleWeight k a) (l.map (scaleMove k)) (scaleWeight k c) := by
  induction l generalizing a with
  | nil => exact congrArg (scaleWeight k) (show a = c from h)
  | cons m l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    rw [List.map_cons, Runs, src_scaleMove, dst_scaleMove]
    exact ⟨rfl, hm.rescale hk, ih ht⟩

structure NormalizedWord (p : List Bool) (a : Endpoint) (l : List MoveStep) (c : Endpoint) : Prop
    extends ScaledWord a l c where
  pattern : l.map MoveStep.isFace = p
  unit : S a l c = 1

theorem ScaledWord.E_zero_of_S_zero (h : ScaledWord a l c) (hs : S a l c = 0) (V : ℝ) :
    E V a l c = 0 := by
  have zero {u : ℝ} (hu : u ∈ Set.Icc 0 (S a l c)) : u = 0 :=
    (hu.2.trans_eq hs).antisymm hu.1
  rw [← h.excess_eq, excess]
  apply List.sum_eq_zero
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hw, hv, hj⟩ := h.move_bounds hm
  have hg : m.faceContrib = 0 := by
    cases m with
    | face => exact mul_eq_zero_of_left (zero hw) _
    | trial => rfl
  simp [charge, hg, trialXContrib_eq, zero hw, zero hv, zero hj]

theorem ScaledWord.S_pos_of_E_pos (h : ScaledWord a l c) (hp : 0 < E V a l c) :
    0 < S a l c :=
  (h.ends.1.1.trans h.endpoint_bounds.1).lt_of_ne fun hs =>
    hp.ne' (h.E_zero_of_S_zero hs.symm V)

theorem ScaledWord.normalize (h : ScaledWord a l c) (hs : 0 < S a l c) (V : ℝ) :
    let k := 1 / S a l c
    NormalizedWord (l.map MoveStep.isFace) (scaleWeight k a) (l.map (scaleMove k))
      (scaleWeight k c) ∧
    E V (scaleWeight k a) (l.map (scaleMove k)) (scaleWeight k c) = E V a l c / S a l c := by
  dsimp only
  refine ⟨⟨h.rescale (one_div_pos.mpr hs).le, pattern_rescale _ _, ?_⟩, ?_⟩
  · rw [S_rescale, one_div_mul_cancel hs.ne']
  · rw [E_rescale, one_div_mul_eq_div]

theorem Shortest.normalized (h : Shortest V a l c) (he : a.2.IsEntry) (hx : c.2.IsExit) :
    let k := 1 / S a l c
    let a' := scaleWeight k a
    let l' := l.map (scaleMove k)
    let c' := scaleWeight k c
    NormalizedWord (l.map MoveStep.isFace) a' l' c' ∧ Shortest V a' l' c' ∧
      a'.2.IsEntry ∧ c'.2.IsExit ∧ 0 < E V a' l' c' := by
  intro k a' l' c'
  obtain ⟨hw, hs, hp⟩ := h.scaled he hx
  obtain ⟨hn, eq⟩ := hw.normalize hs V
  have pos : 0 < E V a' l' c' := (div_pos hp hs).trans_eq eq.symm
  refine ⟨hn, h.of_same_length ?_ (List.length_map ..), he, hx, pos⟩
  exact ⟨h.path.rescale (one_div_pos.mpr hs), h.first, h.last,
    pos.trans_eq (hn.toScaledWord.excess_eq V).symm⟩

theorem normalized_failure (hV : 159 / 100 ≤ V) (A : PhysWord) (hf : ¬ A.PassesAt V) :
    ∃ (D : PhysWord) (a c : Endpoint), faceCount D.moves ≤ faceCount A.moves ∧
      IsAlternating D.moves ∧ ¬ D.PassesAt V ∧ Shortest V a D.moves c ∧
      a.2.IsEntry ∧ c.2.IsExit ∧ S a D.moves c = 1 ∧ 0 < E V a D.moves c := by
  obtain ⟨B, a, c, bound, _, _, _, h, he, hx⟩ := minimum_failure hV A hf
  obtain ⟨hn, hk, hi, ho, hp⟩ := h.normalized he hx
  obtain ⟨D, hd, fail⟩ := hk.physical hi ho
  let k := 1 / S a B.moves c
  refine ⟨D, scaleWeight k a, scaleWeight k c, ?_, ?_, fail, ?_⟩
  · rw [hd, faceCount_rescale]
    exact bound
  · rw [hd]
    exact hk.alternating
  · rw [hd]
    exact ⟨hk, hi, ho, hn.unit, hp⟩

end
end DelaunayDirect.MinimalFailure
