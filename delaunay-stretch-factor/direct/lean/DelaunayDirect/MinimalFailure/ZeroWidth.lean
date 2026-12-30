import DelaunayDirect.MinimalFailure.CompactWords

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled
noncomputable section

variable {a b c u z : Endpoint} {l k p q : List MoveStep} {s r : PhysState} {w v V : ℝ}

def Scaled.cutPrice (V : ℝ) (a : Endpoint) : ℝ := -V * y a * sin a.2.φ

theorem ScaledEndpoint.price_of_zero_width (ha : ScaledEndpoint a) (hz : x a = 0) (V : ℝ) :
    a.1 * markPrice V a.2 = cutPrice V a := by
  rcases mul_eq_zero.mp hz with hw | ht
  · simp [cutPrice, y, hw]
  rw [ha.2.apex_price ht, cutPrice, y]
  ring

theorem ScaledEndpoint.apex_of_zero_width (ha : ScaledEndpoint a) (hz : x a = 0)
    (hw : 0 < a.1) : a.2.t = π ∨ a.2.t = 0 := by
  rcases ha.2.tπ.eq_or_lt with h | h
  · exact .inl h
  rcases ha.2.t₀.eq_or_lt with e | e
  · exact .inr e.symm
  exact ((mul_pos hw (sin_pos_of_pos_of_lt_pi e h)).ne' hz).elim

theorem ScaledWord.zero_ends (h : ScaledWord a l c) : x a = 0 ∧ x c = 0 := by
  simp [x, h.entry, h.exit]

theorem ScaledTrial.charge_of_zero_width (h : ScaledTrial w v s r) (hz : x (w, s) = 0)
    (V : ℝ) : charge V (.trial w v s r) = 0 := by
  have left : ScaledEndpoint (w, s) := ⟨h.src_nonneg, h.left⟩
  have right : ScaledEndpoint (v, r) := ⟨h.dst_nonneg, h.right⟩
  change 0 - V * (trialMu w v s r * sin s.φ) + v * markPrice V r - w * markPrice V s = 0
  rw [left.price_of_zero_width hz, right.price_of_zero_width (h.width.symm.trans hz)]
  simp only [cutPrice, trial_ordinate w v s r, h.orient]
  ring

theorem ScaledRuns.cut (h : ScaledRuns a (p ++ .trial w v s r :: q) c)
    (hz : x (w, s) = 0) (V : ℝ) :
    ScaledRuns a p (w, s) ∧ ScaledRuns (v, r) q c ∧ x (v, r) = 0 ∧
    excess V (p ++ .trial w v s r :: q) = excess V p + excess V q := by
  obtain ⟨_, hp, rfl, ht, hq⟩ := scaledRuns_append.mp h
  change ScaledTrial w v s r at ht
  exact ⟨hp, hq, ht.width.symm.trans hz, by simp [excess, ht.charge_of_zero_width hz]⟩

def NoZeroWidthTrials (l : List MoveStep) : Prop :=
  ∀ ⦃w v : ℝ⦄ ⦃s r : PhysState⦄, MoveStep.trial w v s r ∈ l → x (w, s) ≠ 0

theorem ScaledRuns.piece (h : ScaledRuns a l c) (keep : NoZeroWidthTrials l) (ha : 0 ≤ a.1)
    (V : ℝ) :
    (0 < a.1 ∧ Runs a l c ∧ 0 < c.1) ∨
    (a.1 = 0 ∧ c.1 = 0 ∧ (∀ m ∈ l, m.isFace = true ∧ m.srcWeight = 0) ∧ excess V l = 0) := by
  induction l generalizing a with
  | nil =>
    change a = c at h
    subst c
    rcases ha.eq_or_lt with e | hw
    · exact .inr ⟨e.symm, e.symm, by simp, rfl⟩
    · exact .inl ⟨hw, rfl, hw⟩
  | cons m l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    have tail := ih ht (fun _ _ _ _ mem => keep (List.mem_cons_of_mem _ mem)) hm.ends.2.1
    cases m with
    | face w s r =>
      rcases tail with ⟨hw, path, hc⟩ | ⟨hw, hc, faces, zero⟩
      · exact .inl ⟨hw, ⟨rfl, ⟨hw, hm.2⟩, path⟩, hc⟩
      refine .inr ⟨hw, hc, ?_, ?_⟩
      · intro m mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨rfl, hw⟩
        exact faces m mem
      · change w = 0 at hw
        change charge V (.face w s r) + excess V l = 0
        simp [charge, MoveStep.faceContrib, MoveStep.trialXContrib,
          MoveStep.srcWeight, MoveStep.dstWeight, hw, zero]
    | trial w v s r =>
      have trial := (ScaledTrial.closed_iff hm).mpr (keep (List.mem_cons_self ..))
      rcases tail with ⟨_, path, hc⟩ | ⟨hv, _⟩
      · exact .inl ⟨trial.1, ⟨rfl, trial, path⟩, hc⟩
      exact (trial.2.1.ne' hv).elim

theorem ScaledRuns.violation_of_piece (h : ScaledRuns a l c) (ha : x a = 0) (hc : x c = 0)
    (keep : NoZeroWidthTrials l) (hp : 0 < excess V l) : Violation V a l c := by
  have ne : l ≠ [] := by rintro rfl; simp [excess] at hp
  obtain ⟨left, right⟩ := h.ends ne
  rcases h.piece keep left.1 V with ⟨hw, path, hv⟩ | ⟨_, _, _, zero⟩
  · exact ⟨path, left.2.marked_of_apex (left.apex_of_zero_width ha hw),
      right.2.marked_of_apex (right.apex_of_zero_width hc hv), hp⟩
  exact (hp.ne' zero).elim

theorem Shortest.passes_of_shorter_scaled (h : Shortest V u k z) (path : ScaledRuns a l c)
    (ha : x a = 0) (hc : x c = 0) (len : l.length < k.length) : excess V l ≤ 0 := by
  induction e : l.length using Nat.strong_induction_on generalizing a l c with
  | ind n ih =>
    by_cases keep : NoZeroWidthTrials l
    · apply le_of_not_gt
      intro hp
      have piece := path.violation_of_piece ha hc keep hp
      exact (h.passes_of_shorter piece.path piece.first piece.last len).not_gt hp
    unfold NoZeroWidthTrials at keep
    push Not at keep
    obtain ⟨w, v, s, r, mem, hz⟩ := keep
    obtain ⟨p, q, rfl⟩ := List.append_of_mem mem
    obtain ⟨left, right, hz', eq⟩ := path.cut hz V
    rw [eq]
    simp only [List.length_append, List.length_cons] at e len
    exact add_nonpos (ih p.length (by omega) left ha hz (by omega) rfl)
      (ih q.length (by omega) right hz' hc (by omega) rfl)

theorem Shortest.no_zero_width_trials (h : Shortest V u k z) (hw : ScaledWord a l c)
    (hp : 0 < E V a l c) (len : l.length ≤ k.length) : NoZeroWidthTrials l := by
  intro w v s r mem hz
  obtain ⟨p, q, rfl⟩ := List.append_of_mem mem
  obtain ⟨left, right, hz', eq⟩ := hw.path.cut hz V
  rw [← hw.excess_eq, eq] at hp
  simp only [List.length_append, List.length_cons] at len
  exact hp.not_ge (add_nonpos
    (h.passes_of_shorter_scaled left hw.zero_ends.1 hz (by omega))
    (h.passes_of_shorter_scaled right hz' hw.zero_ends.2 (by omega)))

theorem Shortest.of_scaled (h : Shortest V u k z) (hw : ScaledWord a l c)
    (hp : 0 < E V a l c) (pat : l.map MoveStep.isFace = k.map MoveStep.isFace) :
    Shortest V a l c := by
  have len : l.length = k.length := by simpa using congrArg List.length pat
  have keep := h.no_zero_width_trials hw hp len.le
  exact h.of_same_length (hw.path.violation_of_piece hw.zero_ends.1 hw.zero_ends.2 keep
    (hp.trans_eq (hw.excess_eq V).symm)) len

theorem Runs.positive_weights (h : Runs a l c) (hne : l ≠ []) : 0 < a.1 ∧ 0 < c.1 := by
  induction l generalizing a with
  | nil => contradiction
  | cons m l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    have weights : 0 < (src m).1 ∧ 0 < (dst m).1 := by
      cases m with
      | face => exact ⟨hm.1, hm.1⟩
      | trial => exact ⟨hm.1, hm.2.1⟩
    refine ⟨weights.1, ?_⟩
    by_cases e : l = []
    · subst l
      rw [← show dst m = c from ht]
      exact weights.2
    exact (ih ht e).2

theorem Shortest.interior (h : Shortest V a (p ++ q) c) (hp : p ≠ []) (hq : q ≠ [])
    (left : Runs a p b) (right : Runs b q c) : 0 < b.1 ∧ b.2.IsInterior :=
  ⟨(right.positive_weights hq).1,
    (right.scaled.ends hq).1.2.interior (h.unmarked hp hq left right)⟩

structure GenuineMaximum (V : ℝ) (pat : List Bool) (a : Endpoint) (l : List MoveStep)
    (c : Endpoint) : Prop extends JointMaximum V pat a l c where
  shortest : Shortest V a l c
  isEntry : a.2.IsEntry
  isExit : c.2.IsExit
  slack : SlackEnds l

theorem JointMaximum.genuine (hm : JointMaximum V (k.map MoveStep.isFace) a l c)
    (h : Shortest V u k z) (hV : 159 / 100 ≤ V) (hp : 0 < E V a l c) :
    GenuineMaximum V (k.map MoveStep.isFace) a l c := by
  have hs := h.of_scaled hm.toScaledWord hp hm.pattern
  obtain ⟨he, hx, slack⟩ := hs.apex_ends hV hm.entry hm.exit
  exact ⟨hm, hs, he, hx, slack⟩

theorem Shortest.genuine_maximum (h : Shortest V a l c) (hV : 159 / 100 ≤ V)
    (he : a.2.IsEntry) (hx : c.2.IsExit) :
    ∃ u k z, GenuineMaximum V (l.map MoveStep.isFace) u k z := by
  obtain ⟨u, k, z, hm, hp⟩ := h.positive_maximum he hx
  exact ⟨u, k, z, hm.genuine h hV hp⟩

variable {pat : List Bool}

theorem GenuineMaximum.pos (h : GenuineMaximum V pat a l c) : 0 < E V a l c :=
  h.shortest.pos.trans_eq (h.toScaledWord.excess_eq V)

theorem GenuineMaximum.interior (h : GenuineMaximum V pat a l c)
    (hl : l = p ++ q) (hp : p ≠ []) (hq : q ≠ []) :
    ∃ b, Runs a p b ∧ Runs b q c ∧ 0 < b.1 ∧ b.2.IsInterior := by
  subst l
  obtain ⟨b, left, right⟩ := runs_append.mp h.shortest.path
  exact ⟨b, left, right, h.shortest.interior hp hq left right⟩

theorem GenuineMaximum.trial (h : GenuineMaximum V pat a l c)
    (hm : MoveStep.trial w v s r ∈ l) :
    IsTrialStep w v s r ∧ s.t < r.t ∧ 0 < x (w, s) ∧ 0 < trialMu w v s r := by
  have tr : ClosedTrial w v s r := (h.shortest.move hm).1
  have lt := h.shortest.trial_strict hm
  have hj := tr.mu_pos lt
  obtain ⟨hw, _, _, _, ps, _⟩ := tr
  exact ⟨h.shortest.valid h.isEntry h.isExit hm, lt, mul_pos hw ps, hj⟩

theorem GenuineMaximum.direction_pos (h : GenuineMaximum V pat a l c) {t : ℝ × ℝ}
    (ht : t ∈ directions a l c) : 0 < t.1 ∧ t.2 ∈ Set.Ioo 0 π := by
  obtain ⟨ha, hc⟩ := h.shortest.path.positive_weights h.nonempty
  rw [directions, List.mem_cons, List.mem_append, List.mem_singleton] at ht
  rcases ht with rfl | ht | rfl
  · exact ⟨ha, h.isEntry.1, h.isEntry.2.1⟩
  · obtain ⟨w, v, s, r, hm, rfl⟩ := mem_trialDirections.mp ht
    obtain ⟨⟨_, _, hi, _⟩, _, _, hj⟩ := h.trial hm
    exact ⟨hj, hi.1, hi.2.1⟩
  · exact ⟨hc, h.isExit.1, h.isExit.2.1⟩

theorem maximizing_failure (hV : 159 / 100 ≤ V) (A : PhysWord) (hf : ¬ A.PassesAt V) :
    ∃ (D : PhysWord) (a c : Endpoint), faceCount D.moves ≤ faceCount A.moves ∧
      IsAlternating D.moves ∧ ¬ D.PassesAt V ∧
      GenuineMaximum V (D.moves.map MoveStep.isFace) a D.moves c := by
  obtain ⟨B, _, _, _, _, _, _, h, he, hx⟩ := minimum_failure hV A hf
  obtain ⟨a, k, c, hg⟩ := h.genuine_maximum hV he hx
  obtain ⟨D, rfl, fail⟩ := hg.shortest.physical hg.isEntry hg.isExit
  refine ⟨D, a, c, hg.shortest.min_faces hV A hf, hg.shortest.alternating, fail, ?_⟩
  rw [hg.pattern]
  exact hg

end
end DelaunayDirect.MinimalFailure
