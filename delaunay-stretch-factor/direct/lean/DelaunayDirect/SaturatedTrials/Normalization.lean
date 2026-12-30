import DelaunayDirect.SaturatedTrials.Denominator

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real

noncomputable section

def ratio (W : PhysWord) : ℝ := totalFaceGain W.moves / W.X_denom

def IsCandidate (W : PhysWord) : Prop :=
  IsAlternating W.moves ∧ ∀ m ∈ W.moves, match m with
    | .face _ s s' => s'.t < s.t ∧ s'.alpha = s.alpha
    | .trial _ _ s s' => s.t < s'.t

theorem IsCandidate.zero {W : PhysWord} (h : IsCandidate W) : ∀ m ∈ W.moves, ZeroResidual m := by
  intro m hm
  have H := h.2 m hm
  cases m
  · exact H.2
  · trivial

private def scale (r : ℝ) : MoveStep → MoveStep
  | .face w s s' => .face (r * w) s s'
  | .trial w w' s s' => .trial (r * w) (r * w') s s'

private theorem scale_valid {r : ℝ} (hr : 0 < r) {m : MoveStep} (hm : m.IsValid) :
    (scale r m).IsValid := by
  cases m with
  | face => exact ⟨mul_pos hr hm.1, hm.2⟩
  | trial =>
    obtain ⟨hw, hw', hs, hs', hφ, ht, hx, he, hh⟩ := hm
    exact ⟨mul_pos hr hw, mul_pos hr hw', hs, hs', hφ, ht,
      by simp only [mul_assoc, hx], by simp only [mul_assoc, he], by simp only [mul_assoc, hh]⟩

private theorem scale_list {r : ℝ} (hr : 0 < r) {ms : List MoveStep} (hc : IsComposable ms)
    (ha : IsAlternating ms) :
    IsComposable (ms.map (scale r)) ∧ IsAlternating (ms.map (scale r)) := by
  induction ms using IsComposable.induct with
  | case1 => exact False.elim hc
  | case2 m => exact ⟨scale_valid (m := m) hr hc, trivial⟩
  | case3 m n ms ih =>
    obtain ⟨hm, hs, hw, ht⟩ := hc
    obtain ⟨hn, ha'⟩ := ha
    obtain ⟨hc', halt⟩ := ih ht ha'
    exact ⟨⟨scale_valid hr hm, by cases m <;> cases n <;> exact hs,
      by cases m <;> cases n <;> exact congrArg (r * ·) hw, hc'⟩,
      by cases m <;> cases n <;> exact hn, halt⟩

theorem IsCandidate.normalize {W : PhysWord} (h : IsCandidate W) :
    ∃ U : PhysWord, IsCandidate U ∧ mass U = 1 ∧ faceCount U.moves = faceCount W.moves ∧
      ratio U = ratio W := by
  have hm := (word_bounds W).1.1.trans_le (word_bounds W).1.2
  let r := (mass W)⁻¹
  have hr : 0 < r := inv_pos.mpr hm
  obtain ⟨a, ha, he⟩ := W.hhead
  obtain ⟨b, hb, hx⟩ := W.hlast
  obtain ⟨hc, halt⟩ := scale_list hr W.hcomp h.1
  let U : PhysWord := ⟨_, hc,
    ⟨scale r a, by simp [ha], by cases a <;> exact he⟩,
    ⟨scale r b, by simp [hb], by cases b <;> exact hx⟩⟩
  have sums (l : List MoveStep) :
      faceCount (l.map (scale r)) = faceCount l ∧ jumps (l.map (scale r)) = r * jumps l ∧
      totalTrialX (l.map (scale r)) = r * totalTrialX l ∧
      totalFaceGain (l.map (scale r)) = r * totalFaceGain l := by
    induction l with
    | nil => simp [jumps, totalTrialX, totalFaceGain]
    | cons m l ih =>
      cases m <;> simp [scale, faceCount, jumps, totalTrialX, totalFaceGain, jump, trialMu,
        MoveStep.trialXContrib, MoveStep.faceContrib, MoveStep.isFace, ih, mul_add, mul_sub, mul_assoc]
      ring
  obtain ⟨hk, hs, ht, hg⟩ := sums W.moves
  have H : mass U = r * mass W ∧ U.X_denom = r * W.X_denom := by
    simp only [U, mass, PhysWord.X_denom, PhysWord.w_in, PhysWord.w_out, PhysWord.φ_in,
      PhysWord.φ_out, List.head?_map, List.getLast?_map, ha, hb, Option.map_some, hs, ht]
    cases a <;> cases b <;> simp [scale, MoveStep.srcWeight, MoveStep.dstWeight,
      MoveStep.src, MoveStep.dst, mul_add, mul_assoc]
  refine ⟨U, ⟨halt, ?_⟩, H.1.trans (inv_mul_cancel₀ hm.ne'), hk, ?_⟩
  · intro m hmem
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hmem
    cases n <;> exact h.2 _ hn
  · unfold ratio
    rw [H.2, show totalFaceGain U.moves = _ from hg, mul_div_mul_left _ _ hr.ne']

end

end DelaunayDirect.SaturatedTrials
