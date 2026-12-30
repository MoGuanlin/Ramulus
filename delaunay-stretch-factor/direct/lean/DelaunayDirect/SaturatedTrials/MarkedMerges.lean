import DelaunayDirect.SaturatedTrials.Attainment
import DelaunayDirect.SaturatedTrials.MarkedWords

namespace DelaunayDirect.SaturatedTrials.Wall

open DirectModel Real

variable {s t u : PhysState} {w v r : ℝ}

theorem Face.merge (f : Face s t) (g : Face t u) :
    Face s u ∧ faceGain s t + faceGain t u ≤ faceGain s u := by
  refine ⟨⟨f.start, g.finish, f.height.trans g.height, ?_⟩, ?_⟩
  · linarith only [f.guard, g.guard, abs_sub_le u.φ t.φ s.φ]
  · unfold faceGain
    linarith only [abs_sub_le u.alpha t.alpha s.alpha]

theorem Trial.merge (f : Trial w v s t) (g : Trial v r t u) :
    Trial w r s u ∧ trialMu w v s t * sin s.φ + trialMu v r t u * sin t.φ =
      trialMu w r s u * sin s.φ := by
  refine ⟨⟨f.weight, g.weight', f.start, g.finish, f.direction.trans g.direction,
    f.order.trans g.order, f.positive, f.width.trans g.width, f.label.trans g.label,
    f.height.trans g.height⟩, ?_⟩
  rw [← f.direction, ← add_mul]
  simp [trialMu]

variable {a b : Node} {l : List MoveStep} {V : ℝ}

private theorem merge_pair (V : ℝ) {m n : MoveStep} (h : Path a [m, n] b)
    (he : m.isFace = n.isFace) :
    ∃ z, Path a [z] b ∧ gain V [m, n] ≤ gain V [z] ∧ faceCount [z] ≤ faceCount [m, n] := by
  obtain ⟨rfl, hm, e, hn, rfl⟩ := h
  cases m <;> cases n <;> try contradiction
  · rename_i w s t v x u
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (w, t) = (v, x) from e)
    obtain ⟨hf, hg⟩ := Face.merge hm.2 hn.2
    refine ⟨.face w s u, ⟨rfl, ⟨hm.1, hf⟩, rfl⟩, ?_, by simp [faceCount, MoveStep.isFace]⟩
    simpa [gain, totalFaceGain, totalTrialX, MoveStep.faceContrib, MoveStep.trialXContrib,
      mul_add] using mul_le_mul_of_nonneg_left hg hm.1.le
  · rename_i w v s t v' r x u
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (v, t) = (v', x) from e)
    obtain ⟨ht, hg⟩ := Trial.merge hm hn
    refine ⟨.trial w r s u, ⟨rfl, ht, rfl⟩, ?_, by simp [faceCount, MoveStep.isFace]⟩
    simp [gain, totalFaceGain, totalTrialX, MoveStep.faceContrib, MoveStep.trialXContrib, hg]

theorem Path.shorten (h : Path a l b) (V : ℝ) (ha : ¬IsAlternating l) :
    ∃ p, Path a p b ∧ gain V l ≤ gain V p ∧ faceCount p ≤ faceCount l ∧ p.length < l.length := by
  induction l using IsAlternating.induct generalizing a with
  | case1 | case2 => exact (ha trivial).elim
  | case3 m n l ih =>
    obtain ⟨rfl, hm, ht⟩ := h
    by_cases he : m.isFace = n.isFace
    · have pair : Path (start m) [m, n] (finish n) := ⟨rfl, hm, ht.1, ht.2.1, rfl⟩
      obtain ⟨z, hz, hg, hf⟩ := merge_pair V pair he
      refine ⟨z :: l, hz.append ht.2.2, ?_, ?_, by simp⟩
      · change gain V ([m, n] ++ l) ≤ gain V ([z] ++ l)
        rw [gain_append, gain_append]
        exact add_le_add_left hg _
      · simp only [faceCount, add_zero] at hf ⊢
        omega
    · obtain ⟨p, hp, hg, hf, hl⟩ := ih ht (fun e => ha ⟨he, e⟩)
      refine ⟨m :: p, ⟨rfl, hm, hp⟩, ?_, Nat.add_le_add_left hf _, Nat.succ_lt_succ hl⟩
      rw [gain_cons, gain_cons V m p]
      exact add_le_add_right hg _

theorem Violation.shorten (h : Violation V a l b) (ha : ¬IsAlternating l) :
    ∃ p, Violation V a p b ∧ faceCount p ≤ faceCount l ∧ p.length < l.length := by
  obtain ⟨p, hp, hg, hf, hl⟩ := h.path.shorten V ha
  refine ⟨p, ⟨hp, h.left, h.right, h.pos.trans_le ?_⟩, hf, hl⟩
  unfold excess
  gcongr

theorem Shortest.alternating (h : Shortest V a l b) : IsAlternating l := by
  by_contra ha
  obtain ⟨_, hp, _, hl⟩ := h.shorten ha
  exact hl.not_ge (h.minimal hp)

theorem Violation.alternating {l : List MoveStep} (h : Violation V a l b) :
    ∃ p, Violation V a p b ∧ IsAlternating p ∧ faceCount p ≤ faceCount l := by
  by_cases ha : IsAlternating l
  · exact ⟨l, h, ha, le_rfl⟩
  obtain ⟨q, hq, hf, hl⟩ := h.shorten ha
  obtain ⟨p, hp, halt, hk⟩ := Violation.alternating hq
  exact ⟨p, hp, halt, hk.trans hf⟩
termination_by l.length

private theorem count_alternating {m n : MoveStep} (h : IsAlternating l)
    (hm : l.head? = some m) (hn : l.getLast? = some n) :
    2 * faceCount l + 1 = l.length + (if m.isFace then 1 else 0) + (if n.isFace then 1 else 0) := by
  induction l using IsAlternating.induct generalizing m with
  | case1 => simp at hm
  | case2 x =>
    simp at hm hn
    subst m n
    cases x <;> rfl
  | case3 x y l ih =>
    simp at hm
    subst m
    rw [List.getLast?_cons_cons] at hn
    have e := ih h.2 (m := y) rfl hn
    have ne := h.1
    rw [faceCount, List.length_cons]
    cases hx : x.isFace <;> cases hy : y.isFace <;> simp [hx, hy] at ne e ⊢ <;> omega

theorem Shortest.count (h : Shortest V a l b) (lo : 159 / 100 ≤ V) :
    2 ≤ faceCount l ∧ l.length + 1 = 2 * faceCount l := by
  obtain ⟨m, p, n, rfl, hm, hn, _, _⟩ := h.outer_faces lo
  have e := count_alternating h.alternating (m := m) rfl
    (List.getLast?_eq_some_iff.mpr ⟨m :: p, rfl⟩)
  simp only [hm, hn, ite_true, List.length_cons, List.length_append] at e ⊢
  omega

private theorem apex_face {m : MoveStep} (h : Valid m) (ht : m.src.t = π ∨ m.dst.t = 0) :
    m.isFace := by
  cases m with
  | face => rfl
  | trial w v s t =>
    change Trial w v s t at h
    change s.t = π ∨ t.t = 0 at ht
    have hx := h.positive
    rcases ht with e | e
    · simp [e] at hx
    · rw [h.width] at hx
      simp [e] at hx

theorem physical_bound {W : PhysWord} (hf : ¬W.PassesAt V) :
    ∃ a l b, Violation V a l b ∧ l.length ≤ 2 * faceCount W.moves - 1 := by
  obtain ⟨u, hu, he⟩ := W.hhead
  obtain ⟨z, hz, hx⟩ := W.hlast
  obtain ⟨p, hp, ha, hk⟩ := ((violation_iff hu he hz hx).mpr hf).alternating
  obtain ⟨m, n, hm, hn, em, en, vm, vn⟩ := hp.path.endpoints hp.ne_nil
  have first := apex_face vm (.inl ((congrArg (fun x : Node => x.2.t) em.symm).trans he.2.2.1))
  have last := apex_face vn (.inr ((congrArg (fun x : Node => x.2.t) en).trans hx.2.2.1))
  have e := count_alternating ha hm hn
  rw [ite_eq_left first, ite_eq_left last] at e
  exact ⟨_, p, _, hp, by omega⟩

theorem shortest_of_first_failure {k : ℕ} (h : FirstFailure V k v) :
    ∃ a l b, Shortest V a l b ∧ l.length ≤ 2 * k - 1 := by
  obtain ⟨W, hw, hf⟩ := h.minimal.1
  obtain ⟨_, _, _, hp, hl⟩ := physical_bound hf
  obtain ⟨a, l, b, hs⟩ := hp.shortest
  rw [hw] at hl
  exact ⟨a, l, b, hs, (hs.minimal hp).trans hl⟩

end DelaunayDirect.SaturatedTrials.Wall
