import DelaunayDirect.SaturatedTrials.MarkedMerges

namespace DelaunayDirect.SaturatedTrials.Wall

open DirectModel Real

noncomputable section

variable {s t : PhysState}

def entryAt (h : ℝ) : PhysState := ⟨π - arccos h, π, 0, h⟩
def exitAt (h : ℝ) : PhysState := ⟨arccos h, 0, 0, h⟩

theorem entry_attachment (V : ℝ) (hs : ClosedState s) (hi : Incoming s)
    (hn : ¬Horizontal s) (ho : arccos s.h ∈ Set.Ioo 0 π) :
    (entryAt s.h).IsEntry ∧ Face (entryAt s.h) s ∧
      faceGain (entryAt s.h) s + price V s = price V (entryAt s.h) := by
  have he : (entryAt s.h).IsEntry :=
    ⟨sub_pos.mpr ho.2, sub_lt_self _ ho.1, rfl, rfl, by simp [entryAt, cos_pi_sub, cos_section hs]⟩
  have hc := closed_of_physical (s := entryAt s.h) (.inl he)
  refine ⟨he, ⟨hc, hs, rfl, (apex_guards hs).1⟩, ?_⟩
  rw [price_eq_W V hs hn hi, (apex V hc (.inr rfl)).2]
  simp only [faceGain, W, entryAt, PhysState.alpha, add_zero, cos_pi, sin_pi_sub]
  rw [show s.φ + s.e - (π - arccos s.h) = s.φ + s.e + arccos s.h - π by ring]
  ring

theorem exit_attachment (V : ℝ) (hs : ClosedState s) (ho : Outgoing s)
    (hn : ¬Horizontal s) (hx : arccos s.h ∈ Set.Ioo 0 π) :
    (exitAt s.h).IsExit ∧ Face s (exitAt s.h) ∧
      faceGain s (exitAt s.h) + price V (exitAt s.h) = price V s := by
  have he : (exitAt s.h).IsExit := ⟨hx.1, hx.2, rfl, rfl, (cos_section hs).symm⟩
  have hc := closed_of_physical (s := exitAt s.h) (.inr (.inl he))
  refine ⟨he, ⟨hs, hc, rfl, (apex_guards hs).2⟩, ?_⟩
  rw [price_eq_L V hs hn ho, (apex V hc (.inl rfl)).2]
  simp only [faceGain, L, exitAt, PhysState.alpha, add_zero, cos_zero]
  rw [abs_sub_comm (arccos s.h)]
  ring

theorem strict_apex_guards (hs : ClosedState s) (hu : ¬Marked s) :
    |s.φ - (π - arccos s.h)| < π - s.t ∧ |arccos s.h - s.φ| < s.t - 0 := by
  obtain ⟨hi, ho⟩ := not_or.mp (mt (marked_iff hs).mpr hu)
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := rectangle hs
  have i₁ := h₁.lt_of_ne (fun e => hi (.inl e.symm))
  have i₂ := h₄.lt_of_ne (fun e => hi (.inr e))
  have o₁ := h₂.lt_of_ne (fun e => ho (.inl e))
  have o₂ := h₃.lt_of_ne (fun e => ho (.inr e.symm))
  constructor <;> rw [abs_lt] <;> constructor <;> linarith only [i₁, i₂, o₁, o₂]

theorem Face.entry_slack (f : Face s t) (he : s.t = π) (hu : ¬Marked t) :
    |t.φ - s.φ| < s.t - t.t := by
  have eq := (apex_guards f.start).1
  rw [he, sub_self, abs_nonpos_iff, sub_eq_zero, f.height] at eq
  rw [he, eq]
  exact (strict_apex_guards f.finish hu).1

theorem Face.exit_slack (f : Face s t) (hx : t.t = 0) (hu : ¬Marked s) :
    |t.φ - s.φ| < s.t - t.t := by
  have eq := (apex_guards f.finish).2
  rw [hx, sub_self, abs_nonpos_iff, sub_eq_zero, ← f.height] at eq
  rw [hx, ← eq]
  exact (strict_apex_guards f.start hu).2

variable {a b : Node} {l : List MoveStep} {V v : ℝ} {k : ℕ}

theorem Shortest.outer_slack (h : Shortest V a l b) (lo : 159 / 100 ≤ V)
    (he : a.2.t = π) (hx : b.2.t = 0) : SlackEnds l := by
  obtain ⟨m, p, n, rfl, hm, hn, hu, hv⟩ := h.outer_faces lo
  intro i j ei ej
  have last : (m :: (p ++ [n])).getLast? = some n :=
    List.getLast?_eq_some_iff.mpr ⟨m :: p, rfl⟩
  obtain rfl := Option.some.inj (show some m = some i from ei)
  obtain rfl := Option.some.inj (last.symm.trans ej)
  obtain ⟨rfl, fm, ht⟩ := h.path
  obtain ⟨_, _, rfl, fn, rfl⟩ := path_append.mp ht
  have f : Face m.src m.dst := by cases m <;> [exact fm.2; contradiction]
  have g : Face n.src n.dst := by cases n <;> [exact fn.2; contradiction]
  exact ⟨f.entry_slack he hu, g.exit_slack hx hv⟩

private theorem outer_excess (V w z : ℝ) (s x y t : PhysState) (p : List MoveStep) :
    excess V (w, s) (.face w s x :: (p ++ [.face z y t])) (z, t) =
      w * (faceGain s x - price V s) + gain V p + z * (faceGain y t + price V t) := by
  have nil : gain V [] = 0 := by simp [gain, totalFaceGain, totalTrialX]
  simp only [excess, gain_cons, gain_append, nil, MoveStep.faceContrib, MoveStep.trialXContrib]
  ring

theorem faceCount_append (p q : List MoveStep) :
    faceCount (p ++ q) = faceCount p + faceCount q := by
  induction p with
  | nil => simp [faceCount]
  | cons m p ih => rw [List.cons_append, faceCount, ih, faceCount, Nat.add_assoc]

theorem Shortest.attach (h : Shortest V a l b) (lo : 159 / 100 ≤ V) :
    ∃ W : PhysWord, ¬W.PassesAt V ∧ W.moves.length = l.length ∧
      faceCount W.moves = faceCount l ∧ SlackEnds W.moves ∧
      Shortest V (a.1, entryAt a.2.h) W.moves (b.1, exitAt b.2.h) ∧
      excess V a l b ≤ excess V (a.1, entryAt a.2.h) W.moves (b.1, exitAt b.2.h) := by
  obtain ⟨⟨hi, _, ha, hη⟩, ho, _, hb, hξ⟩ := h.sides lo
  obtain ⟨m, p, n, e, hm, hn, -, -⟩ := h.outer_faces lo
  cases m <;> cases n <;> try contradiction
  rename_i w s x z y t
  have path := h.path
  rw [e] at path
  obtain ⟨rfl, ⟨hw, f⟩, ht⟩ := path
  obtain ⟨_, mid, rfl, ⟨hz, g⟩, rfl⟩ := path_append.mp ht
  obtain ⟨he, fe, pe⟩ := entry_attachment V f.start hi ha hη
  obtain ⟨hx, fx, px⟩ := exit_attachment V g.finish ho hb hξ
  obtain ⟨f', ge⟩ := fe.merge f
  obtain ⟨g', gx⟩ := g.merge fx
  let q := MoveStep.face w (entryAt s.h) x :: (p ++ [.face z y (exitAt t.h)])
  have hq : Path (w, entryAt s.h) q (z, exitAt t.h) :=
    ⟨rfl, ⟨hw, f'⟩, mid.append ⟨rfl, ⟨hz, g'⟩, rfl⟩⟩
  have le : excess V (w, s) l (z, t) ≤ excess V (w, entryAt s.h) q (z, exitAt t.h) := by
    unfold q
    rw [e, outer_excess, outer_excess]
    gcongr w * ?_ + _ + z * ?_
    · linarith only [ge, pe]
    · linarith only [gx, px]
  have len : q.length = l.length := by simp [q, e]
  have count : faceCount q = faceCount l := by
    simp [q, e, faceCount, faceCount_append, MoveStep.isFace]
  have hs : Shortest V (w, entryAt s.h) q (z, exitAt t.h) :=
    ⟨⟨hq, (apex V f'.start (.inr rfl)).1, (apex V g'.finish (.inl rfl)).1, h.pos.trans_le le⟩,
      fun {_ _ _} hv => len.trans_le (h.minimal hv)⟩
  obtain ⟨W, eq, hf⟩ := hs.physical he hx
  refine ⟨W, hf, ?_⟩
  rw [eq]
  exact ⟨len, count, hs.outer_slack lo rfl rfl, hs, le⟩

theorem Shortest.exact_count (h : Shortest V a l b) (lo : 159 / 100 ≤ V)
    (first : FirstFailure V k v) : faceCount l = k ∧ l.length = 2 * k - 1 := by
  obtain ⟨W, hf, _, hc, _⟩ := h.attach lo
  have lower : k ≤ faceCount W.moves := first.minimal.2 ⟨W, rfl, hf⟩
  obtain ⟨_, _, _, hs, bound⟩ := shortest_of_first_failure first
  have upper := (h.minimal hs.toViolation).trans bound
  obtain ⟨_, eq⟩ := h.count lo
  omega

theorem least_violation_length (lo : 159 / 100 ≤ V) (first : FirstFailure V k v) :
    IsLeast {n | ∃ a l b, Violation V a l b ∧ l.length = n} (2 * k - 1) := by
  obtain ⟨a, l, b, hs, _⟩ := shortest_of_first_failure first
  have len := (hs.exact_count lo first).2
  refine ⟨⟨a, l, b, hs.toViolation, len⟩, ?_⟩
  rintro _ ⟨x, p, y, hp, rfl⟩
  exact len.symm.trans_le (hs.minimal hp)

theorem Violation.length_lower_bound (h : Violation V a l b) (lo : 159 / 100 ≤ V)
    (first : FirstFailure V k v) : 2 * k - 1 ≤ l.length :=
  (least_violation_length lo first).2 ⟨a, l, b, h, rfl⟩

theorem Violation.shortest_iff_length (h : Violation V a l b) (lo : 159 / 100 ≤ V)
    (first : FirstFailure V k v) : Shortest V a l b ↔ l.length = 2 * k - 1 :=
  ⟨fun hs => (hs.exact_count lo first).2,
    fun eq => ⟨h, fun {_ _ _} hv => eq.trans_le (hv.length_lower_bound lo first)⟩⟩

end

end DelaunayDirect.SaturatedTrials.Wall
