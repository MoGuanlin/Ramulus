import DelaunayDirect.MinimalFailure.FixedWidth
import DelaunayDirect.MinimalFailure.ZeroWidth

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled
noncomputable section

variable {w v V : ℝ} {s r : PhysState} {a c u z : Endpoint} {m : MoveStep}
  {l k : List MoveStep} {pat : List Bool}

namespace Scaled

def centeredAngle (a : Endpoint) : ℝ := a.1 * (a.2.t - π / 2)

def faceDecrease : MoveStep → ℝ
  | .face w s r => w * (s.t - r.t)
  | .trial .. => 0

theorem centeredAngle_eq (hw : 0 < w) (hs : ClosedState s) (ps : 0 < sin s.t) :
    centeredAngle (w, s) = FixedWidth.centered (x (w, s)) (y (w, s)) := by
  have ht : s.t ∈ Set.Ioo 0 π :=
    ⟨hs.t₀.lt_of_ne (fun e => by simp [← e] at ps), hs.tπ.lt_of_ne (fun e => by simp [e] at ps)⟩
  exact (FixedWidth.centered_eq hw ht).symm

theorem centeredAngle_face (w : ℝ) (s r : PhysState) :
    centeredAngle (w, s) - centeredAngle (w, r) = w * (s.t - r.t) := by
  simp only [centeredAngle]
  ring

end Scaled

theorem ClosedTrial.centered_change (h : ClosedTrial w v s r) :
    |centeredAngle (v, r) - centeredAngle (w, s)| ≤ π / 2 * trialMu w v s r := by
  have width := h.equations.width
  have order : y (v, r) ≤ y (w, s) := sub_nonneg.mp h.mu_nonneg
  obtain ⟨hw, hv, hs, hr, ps, pr, _⟩ := h
  have hx : 0 < x (w, s) := mul_pos hw ps
  rw [abs_sub_comm, centeredAngle_eq hw hs ps, centeredAngle_eq hv hr pr, ← width]
  exact FixedWidth.centered_sub_le hx order

theorem ClosedMove.faceDecrease_le (h : ClosedMove m) :
    faceDecrease m ≤ centeredAngle (src m) - centeredAngle (dst m) + π / 2 * jump m := by
  cases m with
  | face w s r =>
    rw [jump, mul_zero, add_zero]
    exact (centeredAngle_face w s r).ge
  | trial w v s r =>
    change 0 ≤ centeredAngle (w, s) - centeredAngle (v, r) + π / 2 * trialMu w v s r
    linarith only [(le_abs_self _).trans (ClosedTrial.centered_change h)]

theorem Runs.faceDecrease_le (h : Runs a l c) :
    (l.map faceDecrease).sum ≤ centeredAngle a - centeredAngle c + π / 2 * (l.map jump).sum := by
  induction l generalizing a with
  | nil => simp [show a = c from h]
  | cons m l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    linarith only [hm.faceDecrease_le, ih ht]

theorem Runs.apex_faceDecrease_le (h : Runs a l c) (he : a.2.t = π) (hx : c.2.t = 0) :
    (l.map faceDecrease).sum ≤ π / 2 * S a l c := by
  refine h.faceDecrease_le.trans_eq ?_
  rw [centeredAngle, centeredAngle, he, hx, S_eq]
  ring

theorem ScaledRuns.faceGain_le (h : ScaledRuns a l c) :
    totalFaceGain l ≤ (l.map faceDecrease).sum := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons m l ih =>
    obtain ⟨_, hm, ht⟩ := h
    rw [totalFaceGain, List.map_cons, List.sum_cons]
    refine add_le_add ?_ (ih ht)
    cases m with
    | face => exact mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _)) hm.1
    | trial => exact le_rfl

theorem Runs.apex_E_le (h : Runs a l c) (he : a.2.IsEntry) (hx : c.2.IsExit) (hV : 0 ≤ V) :
    E V a l c ≤ π / 2 * S a l c := by
  have hX := (h.apex_sums he hx).2.2
  exact (sub_le_self _ (mul_nonneg hV hX.le)).trans
    (h.scaled.faceGain_le.trans (h.apex_faceDecrease_le he.2.2.1 hx.2.2.1))

def Scaled.normalizedExcess (V : ℝ) (a : Endpoint) (l : List MoveStep) (c : Endpoint) : ℝ :=
  E V a l c / S a l c

def Scaled.freeObjective (V δ : ℝ) (a : Endpoint) (l : List MoveStep) (c : Endpoint) : ℝ :=
  E V a l c - δ * S a l c

theorem NormalizedWord.normalizedExcess_eq (h : NormalizedWord pat a l c) (V : ℝ) :
    normalizedExcess V a l c = E V a l c := by
  rw [normalizedExcess, h.unit, div_one]

theorem GenuineMaximum.delta_mem (h : GenuineMaximum V pat a l c) (hV : 159 / 100 ≤ V) :
    normalizedExcess V a l c ∈ Set.Ioc 0 (π / 2) := by
  have bound := h.shortest.path.apex_E_le h.isEntry h.isExit (show 0 ≤ V by linarith)
  rw [h.unit, mul_one] at bound
  rw [h.normalizedExcess_eq]
  exact ⟨h.pos, bound⟩

theorem NormalizedWord.freeObjective_eq_zero (h : NormalizedWord pat a l c) (V : ℝ) :
    freeObjective V (normalizedExcess V a l c) a l c = 0 := by
  rw [freeObjective, h.normalizedExcess_eq, h.unit, mul_one, sub_self]

theorem JointMaximum.freeObjective_le_zero (h : JointMaximum V pat a l c)
    (hw : ScaledWord u k z) (hp : k.map MoveStep.isFace = pat) :
    freeObjective V (normalizedExcess V a l c) u k z ≤ 0 := by
  rcases (hw.ends.1.1.trans hw.endpoint_bounds.1).eq_or_lt with hz | hs
  · rw [freeObjective, hw.E_zero_of_S_zero hz.symm V, ← hz, mul_zero, sub_zero]
  obtain ⟨hn, eq⟩ := hw.normalize hs V
  rw [hp] at hn
  have bound := h.maximal hn
  rw [eq, div_le_iff₀ hs] at bound
  rw [freeObjective, h.normalizedExcess_eq]
  exact sub_nonpos.mpr bound

theorem GenuineMaximum.free_scale (h : GenuineMaximum V pat a l c) (hV : 159 / 100 ≤ V) :
    let δ := normalizedExcess V a l c
    0 < δ ∧ δ ≤ π / 2 ∧ freeObjective V δ a l c = 0 ∧
      ∀ ⦃u k z⦄, ScaledWord u k z → k.map MoveStep.isFace = pat → freeObjective V δ u k z ≤ 0 := by
  obtain ⟨lo, hi⟩ := h.delta_mem hV
  exact ⟨lo, hi, h.freeObjective_eq_zero V, fun _ _ _ hw hp => h.freeObjective_le_zero hw hp⟩

end
end DelaunayDirect.MinimalFailure
