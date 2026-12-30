import DelaunayDirect.MinimalFailure.ZeroWidth
import DelaunayDirect.MinimalFailure.ProjectionMoves

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Projection
noncomputable section

variable {V w v : ℝ} {s r t u : PhysState} {a c : Endpoint}
  {p q l k : List MoveStep} {pat : List Bool}

def Projected (l : List MoveStep) : Prop :=
  ∀ ⦃w : ℝ⦄ ⦃s r : PhysState⦄, MoveStep.face w s r ∈ l → r.e = label s r

structure ProjectedMaximum (V : ℝ) (pat : List Bool) (a : Endpoint) (l : List MoveStep)
    (c : Endpoint) : Prop extends GenuineMaximum V pat a l c where
  projected : Projected l

namespace Projection

def eraseLabels : MoveStep → MoveStep
  | .face w s r => .face w (relabel s 0) (relabel r 0)
  | .trial w v s r => .trial w v (relabel s 0) (relabel r 0)

theorem pattern_erase (l : List MoveStep) :
    (l.map eraseLabels).map MoveStep.isFace = l.map MoveStep.isFace := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [List.map_cons, ih]
    cases m <;> rfl

theorem directions_erase (l : List MoveStep) :
    trialDirections (l.map eraseLabels) = trialDirections l := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    cases m <;> simp only [List.map_cons, eraseLabels, trialDirections, ih]
    rfl

end Projection

theorem totalFaceGain_append (p q : List MoveStep) :
    totalFaceGain (p ++ q) = totalFaceGain p + totalFaceGain q := by
  induction p <;> simp_all [totalFaceGain, add_assoc]

theorem GenuineMaximum.of_relabel (h : GenuineMaximum V pat a l c) (hV : 159 / 100 ≤ V)
    (path : Runs a k c) (same : k.map eraseLabels = l.map eraseLabels)
    (gain : totalFaceGain l ≤ totalFaceGain k) : GenuineMaximum V pat a k c := by
  have hp : k.map MoveStep.isFace = pat := by
    rw [← pattern_erase k, same, pattern_erase, h.pattern]
  have hd : trialDirections k = trialDirections l := by
    rw [← directions_erase k, same, directions_erase]
  have hn : NormalizedWord pat a k c := ⟨⟨path.scaled, h.entry, h.exit⟩, hp, by
    simpa only [S, directions, hd] using h.unit⟩
  have eq : E V a k c = E V a l c := by
    refine (h.maximal hn).antisymm ?_
    simp only [E, X, directions, hd]
    exact sub_le_sub gain le_rfl
  have hj : JointMaximum V pat a k c := by
    refine ⟨hn, fun hw => (h.maximal hw).trans_eq eq.symm, ?_⟩
    intro x m y hw he
    rw [xiSq_eq a k, hd, ← xiSq_eq]
    exact h.secondary hw (he.trans eq)
  rw [← h.pattern] at hj ⊢
  exact hj.genuine h.shortest hV (h.pos.trans_eq eq.symm)

theorem GenuineMaximum.project_step (h : GenuineMaximum V pat a
    (p ++ .face w s r :: .trial w v r t :: .face v t u :: q) c) (hV : 159 / 100 ≤ V) :
    let r' := destination s r
    let t' := carry w v r' t
    GenuineMaximum V pat a (p ++ .face w s r' :: .trial w v r' t' :: .face v t' u :: q) c := by
  intro r' t'
  obtain ⟨_, left, rfl, hf, _, ht, _, hn, right⟩ := runs_append.mp h.shortest.path
  change ClosedTrial w v r t at ht
  have ht' : ClosedTrial w v r' t' := Projection.trial ht (label_bound ht.2.2.1 s)
  have hn' : ClosedMove (.face v t' u) := ⟨hn.1, ht'.2.2.2.1, hn.2.2⟩
  apply h.of_relabel hV
  · exact runs_append.mpr ⟨_, left, rfl, face hf, rfl, ht', rfl, hn', right⟩
  · simp only [List.map_append, List.map_cons]
    rfl
  · rw [totalFaceGain_append, totalFaceGain_append]
    apply add_le_add le_rfl
    simp only [totalFaceGain, MoveStep.faceContrib, zero_add, ← add_assoc]
    exact add_le_add (pair_gain ht s u) le_rfl

private theorem alternating_suffix (h : IsAlternating (p ++ q)) : IsAlternating q := by
  have tail {m : MoveStep} {l : List MoveStep} (alt : IsAlternating (m :: l)) :
      IsAlternating l := by
    cases l with
    | nil => trivial
    | cons => exact alt.2
  induction p with
  | nil => exact h
  | cons m p ih => exact ih (tail h)

theorem GenuineMaximum.after_face
    (h : GenuineMaximum V pat a (p ++ .face w s r :: q) c) :
    q = [] ∨ ∃ v t u l, q = .trial w v r t :: .face v t u :: l := by
  have alt := alternating_suffix h.shortest.alternating
  cases q with
  | nil => exact .inl rfl
  | cons m q =>
    right
    cases m with
    | face => exact (alt.1 rfl).elim
    | trial b v x t =>
      obtain ⟨_, _, _, _, link, ht, path⟩ := runs_append.mp h.shortest.path
      change (w, r) = (b, x) at link
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj link
      cases q with
      | nil =>
        change (v, t) = c at path
        subst c
        have pos : 0 < sin t.t := ht.2.2.2.2.2.1
        rw [show t.t = 0 from h.exit, sin_zero] at pos
        exact (lt_irrefl _ pos).elim
      | cons n l =>
        cases n with
        | trial => exact (alt.2.1 rfl).elim
        | face d y u =>
          have eq : (v, t) = (d, y) := path.1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
          exact ⟨_, _, _, _, rfl⟩

private theorem sweep_from (hV : 159 / 100 ≤ V)
    (h : GenuineMaximum V pat a (p ++ .face w s r :: q) c) (hp : Projected p) :
    ∃ k, ProjectedMaximum V pat a k c ∧
      k.map eraseLabels = (p ++ .face w s r :: q).map eraseLabels := by
  induction len : q.length using Nat.strong_induction_on generalizing p w s r q with
  | ind n ih =>
    rcases h.after_face with rfl | ⟨v, t, u, l, rfl⟩
    · obtain ⟨_, _, _, hf, last⟩ := runs_append.mp h.shortest.path
      change (w, r) = c at last
      subst c
      refine ⟨_, ⟨h, ?_⟩, rfl⟩
      intro b x y mem
      rcases List.mem_append.mp mem with hm | hm
      · exact hp hm
      cases List.mem_singleton.mp hm
      exact exit_label hf.2.2.1 h.exit _
    let r' := destination s r
    let t' := carry w v r' t
    let p' := p ++ [.face w s r', .trial w v r' t']
    have done : Projected p' := by
      intro b x y mem
      rcases List.mem_append.mp mem with hm | hm
      · exact hp hm
      rcases List.mem_cons.mp hm with eq | hm
      · cases eq
        rfl
      cases List.mem_singleton.mp hm
    have step : GenuineMaximum V pat a (p' ++ .face v t' u :: l) c := by
      simp only [p', List.append_assoc, List.cons_append, List.nil_append]
      exact h.project_step hV
    have shorter : l.length < n := by simp only [List.length_cons] at len; omega
    obtain ⟨k, hk, same⟩ := ih l.length shorter step done rfl
    refine ⟨k, hk, same.trans ?_⟩
    simp only [p', List.append_assoc, List.cons_append, List.nil_append, List.map_append,
      List.map_cons]
    rfl

theorem GenuineMaximum.project (h : GenuineMaximum V pat a l c) (hV : 159 / 100 ≤ V) :
    ∃ k, ProjectedMaximum V pat a k c ∧ k.map eraseLabels = l.map eraseLabels ∧
      E V a k c = E V a l c ∧ xiSq a k = xiSq a l := by
  obtain ⟨w, s, r, q, v, t, u, rfl, _⟩ := h.slack
  obtain ⟨k, hk, same⟩ := sweep_from (p := []) (w := w) (s := s) (r := r)
    (q := q ++ [.face v t u]) hV h (by simp [Projected])
  have eq := (h.maximal hk.toNormalizedWord).antisymm (hk.maximal h.toNormalizedWord)
  exact ⟨k, hk, same, eq, (h.secondary hk.toNormalizedWord eq).antisymm
    (hk.secondary h.toNormalizedWord eq.symm)⟩

theorem ProjectedMaximum.label_change (h : ProjectedMaximum V pat a l c)
    (hm : MoveStep.face w s r ∈ l) : |r.e - s.e| ≤ s.t - r.t := by
  obtain ⟨_, hs, _, _, guard⟩ := (h.shortest.move hm).1
  rw [h.projected hm]
  exact change_le hs guard

theorem ProjectedMaximum.face_strict (h : ProjectedMaximum V pat a l c)
    (hm : MoveStep.face w s r ∈ l) : r.t < s.t := by
  obtain ⟨⟨_, _, _, hh, guard⟩, ne⟩ := h.shortest.move hm
  refine (sub_nonneg.mp ((abs_nonneg _).trans guard)).lt_of_ne fun ht => ne ?_
  have he := h.label_change hm
  rw [ht, sub_self, abs_nonpos_iff, sub_eq_zero] at guard he
  have eq : s = r := by
    cases s
    cases r
    rw [PhysState.mk.injEq]
    exact ⟨guard.symm, ht.symm, he.symm, hh⟩
  exact congrArg (fun x => (w, x)) eq

theorem ProjectedMaximum.tight_sign (h : ProjectedMaximum V pat a l c)
    (hm : MoveStep.face w s r ∈ l) {ε : ℝ} (sign : ε = 1 ∨ ε = -1)
    (tight : r.φ - s.φ = ε * (s.t - r.t)) (hne : r.alpha ≠ s.alpha) :
    0 < ε * (r.alpha - s.alpha) := by
  obtain ⟨lo, hi⟩ := abs_le.mp (h.label_change hm)
  rcases sign with rfl | rfl
  · rw [one_mul] at tight ⊢
    refine lt_of_le_of_ne ?_ (sub_ne_zero.mpr hne).symm
    unfold PhysState.alpha
    linarith only [lo, tight]
  · rw [neg_one_mul] at tight ⊢
    refine neg_pos.mpr (lt_of_le_of_ne ?_ (sub_ne_zero.mpr hne))
    unfold PhysState.alpha
    linarith only [hi, tight]

theorem projected_failure (hV : 159 / 100 ≤ V) (A : PhysWord) (hf : ¬ A.PassesAt V) :
    ∃ (B : PhysWord) (a c : Endpoint), faceCount B.moves ≤ faceCount A.moves ∧
      IsAlternating B.moves ∧ ¬ B.PassesAt V ∧
      ProjectedMaximum V (B.moves.map MoveStep.isFace) a B.moves c := by
  obtain ⟨_, a, c, _, _, _, h⟩ := maximizing_failure hV A hf
  obtain ⟨k, hk, _⟩ := h.project hV
  obtain ⟨B, rfl, fail⟩ := hk.shortest.physical hk.isEntry hk.isExit
  refine ⟨B, a, c, hk.shortest.min_faces hV A hf, hk.shortest.alternating, fail, ?_⟩
  rw [hk.pattern]
  exact hk

end
end DelaunayDirect.MinimalFailure
