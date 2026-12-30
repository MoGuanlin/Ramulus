import DelaunayDirect.SaturatedTrials.Compactness
import DelaunayDirect.SaturatedTrials.ApexAttachment

namespace DelaunayDirect.SaturatedTrials

open DirectModel Interfaces Real FaceData

noncomputable section

namespace Wall

variable {a b x y : Node} {V : ℝ}

def width (a : Node) := a.1 * sin a.2.t

def cutValue (V : ℝ) (a : Node) := -V * (a.1 * cos a.2.t) * sin a.2.φ

theorem cutValue_zero (V : ℝ) (hw : a.1 = 0) : cutValue V a = 0 := by
  simp [cutValue, hw]

theorem cutValue_apex (V : ℝ) (ha : ClosedState a.2) (hw : 0 < a.1) (hx : width a = 0) :
    (a.2.t = 0 ∨ a.2.t = π) ∧ Marked a.2 ∧ cutValue V a = a.1 * price V a.2 := by
  have ht : a.2.t = 0 ∨ a.2.t = π := by
    by_contra! h
    have hs := sin_pos_of_pos_of_lt_pi (ha.angle.1.lt_of_ne h.1.symm) (ha.angle.2.lt_of_ne h.2)
    exact (mul_pos hw hs).ne' hx
  obtain ⟨hm, he⟩ := apex V ha ht
  refine ⟨ht, hm, ?_⟩
  rw [cutValue, he]
  ring

theorem cut_cancel (V : ℝ) (hd : x.2.φ = y.2.φ) :
    -V * trialMu x.1 y.1 x.2 y.2 * sin x.2.φ + cutValue V y - cutValue V x = 0 := by
  rw [trialMu, cutValue, cutValue, ← hd]
  ring

def cutExcess (V : ℝ) (a : Node) (l : List MoveStep) (b : Node) :=
  gain V l + cutValue V b - cutValue V a

theorem cutExcess_split (V : ℝ) (a b : Node) (p q : List MoveStep) (hd : x.2.φ = y.2.φ) :
    cutExcess V a (p ++ .trial x.1 y.1 x.2 y.2 :: q) b =
      cutExcess V a p x + cutExcess V y q b := by
  simp only [cutExcess, gain_append, gain_cons, MoveStep.faceContrib, MoveStep.trialXContrib]
  linear_combination cut_cancel V hd

structure Piece where
  src : Node
  moves : List MoveStep
  dst : Node
  left : ClosedState src.2
  right : ClosedState dst.2
  kind : (0 < src.1 ∧ 0 < dst.1 ∧ Path src moves dst) ∨
    (src.1 = 0 ∧ dst.1 = 0 ∧ moves = [.face 0 src.2 dst.2])

namespace Piece

variable {F : FaceData}

def ofFace (hf : F.ClosedFace) : Piece where
  src := (F.w, F.src)
  moves := [F.face]
  dst := (F.w, F.dst)
  left := hf.start
  right := hf.finish
  kind := by
    rcases hf.weight.eq_or_lt with hw | hw
    · exact .inr ⟨hw.symm, hw.symm, by simp only [face, hw]⟩
    · exact .inl ⟨hw, hw, rfl, ⟨hw, hf.start, hf.finish, hf.height, hf.guard⟩, rfl⟩

def prepend (p : Piece) (hf : F.ClosedFace) (ht : Trial F.w p.src.1 F.dst p.src.2) : Piece where
  src := (F.w, F.src)
  moves := F.face :: .trial F.w p.src.1 F.dst p.src.2 :: p.moves
  dst := p.dst
  left := hf.start
  right := p.right
  kind := by
    obtain ⟨_, hw, hp⟩ := p.kind.resolve_right (fun h => ht.weight'.ne' h.1)
    exact .inl ⟨ht.weight, hw, rfl, ⟨ht.weight, hf.start, hf.finish, hf.height, hf.guard⟩,
      rfl, ht, hp⟩

def value (V : ℝ) (p : Piece) := cutExcess V p.src p.moves p.dst

theorem violation (p : Piece) (ha : width p.src = 0) (hb : width p.dst = 0)
    (hp : 0 < p.value V) : Violation V p.src p.moves p.dst := by
  rcases p.kind with ⟨hw, hw', path⟩ | ⟨hw, hw', he⟩
  · obtain ⟨_, ma, ea⟩ := cutValue_apex V p.left hw ha
    obtain ⟨_, mb, eb⟩ := cutValue_apex V p.right hw' hb
    rw [value, cutExcess, ea, eb] at hp
    exact ⟨path, ma, mb, hp⟩
  · simp [value, cutExcess, cutValue_zero V hw, cutValue_zero V hw', he, gain,
      totalFaceGain, totalTrialX, MoveStep.faceContrib, MoveStep.trialXContrib] at hp

end Piece

inductive Cuts : Node → List MoveStep → Node → List Piece → Prop
  | last (p : Piece) : Cuts p.src p.moves p.dst [p]
  | cut (p : Piece) {y b : Node} {q : List MoveStep} {ps : List Piece}
      (hx : width p.dst = 0) (hy : width y = 0) (hd : p.dst.2.φ = y.2.φ)
      (tail : Cuts y q b ps) :
      Cuts p.src (p.moves ++ .trial p.dst.1 y.1 p.dst.2 y.2 :: q) b (p :: ps)

namespace Cuts

variable {l : List MoveStep} {ps : List Piece}

theorem prepend (h : Cuts a l b ps) {F : FaceData} (hf : F.ClosedFace)
    (ht : Trial F.w a.1 F.dst a.2) :
    ∃ qs, Cuts (F.w, F.src) (F.face :: .trial F.w a.1 F.dst a.2 :: l) b qs := by
  cases h with
  | last p => exact ⟨_, .last (p.prepend hf ht)⟩
  | cut p hx hy hd tail => exact ⟨_, .cut (p.prepend hf ht) hx hy hd tail⟩

theorem sum (h : Cuts a l b ps) (V : ℝ) :
    (ps.map (Piece.value V)).sum = cutExcess V a l b := by
  induction h with
  | last p => simp [Piece.value]
  | cut p _ _ hd _ ih =>
    rw [List.map_cons, List.sum_cons, ih, cutExcess_split V _ _ _ _ hd]
    rfl

theorem positive_piece (h : Cuts a l b ps) (ha : width a = 0) (hb : width b = 0)
    (hpos : 0 < cutExcess V a l b) :
    ∃ p ∈ ps, Violation V p.src p.moves p.dst ∧
      ((p.src = a ∧ p.moves = l ∧ p.dst = b) ∨ p.moves.length < l.length) := by
  rw [← h.sum V] at hpos
  induction h with
  | last p =>
    exact ⟨p, by simp, p.violation ha hb (by simpa using hpos), .inl ⟨rfl, rfl, rfl⟩⟩
  | @cut p y b q ps hx hy _ _ ih =>
    rw [List.map_cons, List.sum_cons] at hpos
    by_cases hp : 0 < p.value V
    · exact ⟨p, by simp, p.violation ha hx hp, .inr (by simp)⟩
    have hq : 0 < (ps.map (Piece.value V)).sum := by linarith only [hpos, hp]
    obtain ⟨r, hr, hv, hl⟩ := ih hy hb hq
    refine ⟨r, List.mem_cons_of_mem _ hr, hv, .inr ?_⟩
    have le : r.moves.length ≤ q.length :=
      hl.elim (fun e => (congrArg List.length e.2.1).le) le_of_lt
    simp only [List.length_append, List.length_cons]
    omega

end Cuts

end Wall

open Wall

namespace Pattern

variable {m k : ℕ} {V v : ℝ}

def initial (P : Pattern m) : Node := ((P 0).w, (P 0).src)
def terminal (P : Pattern m) : Node := ((P (Fin.last m)).w, (P (Fin.last m)).dst)

theorem cuts (P : Pattern m) (hf : ∀ i, (P i).ClosedFace)
    (ht : ∀ j : Fin m, (P j.castSucc).ClosedTrial (P j.succ)) :
    ∃ ps, Cuts P.initial P.moves P.terminal ps := by
  induction m with
  | zero => exact ⟨_, .last (Piece.ofFace (hf 0))⟩
  | succ n ih =>
    let Q : Pattern n := fun i => P i.succ
    obtain ⟨_, rest⟩ := ih Q (fun i => hf i.succ) (fun j => ht j.succ)
    have t : (P 0).ClosedTrial (Q 0) := ht 0
    have hx := mul_nonneg (hf 0).weight (sin_nonneg_of_mem_Icc (hf 0).finish.angle)
    rcases hx.eq_or_lt with h | h
    · have hy : width Q.initial = 0 := t.width.symm.trans h.symm
      exact ⟨_, .cut (Piece.ofFace (hf 0)) h.symm hy t.direction rest⟩
    · have hg : (Q 0).ClosedFace := hf (Fin.succ 0)
      exact rest.prepend (hf 0) (Trial.of_positive_width (hf 0).finish hg.start t h)

theorem Feasible.cutExcess_eq {P : Pattern m} (h : P.Feasible) (V : ℝ) :
    cutExcess V P.initial P.moves P.terminal = totalFaceGain P.moves - V * P.X := by
  rw [cutExcess, gain, (P.sums h.faces).2.2.1]
  simp only [cutValue, initial, terminal, h.entry.1, h.exit.1, cos_pi, cos_zero, X]
  ring

theorem Feasible.shortest {P : Pattern (k - 1)} (h : P.Feasible) (lo : 159 / 100 ≤ V)
    (first : FirstFailure V k v) (pos : 0 < totalFaceGain P.moves - V * P.X) :
    Shortest V P.initial P.moves P.terminal := by
  have len : P.moves.length = 2 * k - 1 := by
    rw [P.shape.1]
    have := first.two_le
    omega
  obtain ⟨_, split⟩ := P.cuts h.faces h.trials
  have ha : width P.initial = 0 := by simp [width, initial, h.entry.1]
  have hb : width P.terminal = 0 := by simp [width, terminal, h.exit.1]
  obtain ⟨p, _, hv, hfull | hlt⟩ := split.positive_piece ha hb ((h.cutExcess_eq V).symm ▸ pos)
  · rw [hfull.1, hfull.2.1, hfull.2.2] at hv
    exact (hv.shortest_iff_length lo first).mpr len
  · exact (hlt.not_ge (len.trans_le (hv.length_lower_bound lo first))).elim

theorem face_mem (P : Pattern m) (i : Fin (m + 1)) : (P i).face ∈ P.moves := by
  induction m with
  | zero => rw [Fin.eq_zero i]; exact .head _
  | succ n ih =>
    rw [moves]
    cases i using Fin.cases with
    | zero => exact .head _
    | succ i => exact .tail _ (.tail _ (ih (fun j => P j.succ) i))

theorem trial_mem (P : Pattern m) (j : Fin m) :
    (P j.castSucc).trial (P j.succ) ∈ P.moves := by
  induction m with
  | zero => exact j.elim0
  | succ n ih =>
    rw [moves]
    cases j using Fin.cases with
    | zero => exact .tail _ (.head _)
    | succ j => exact .tail _ (.tail _ (ih (fun i => P i.succ) j))

theorem positive_of_path (P : Pattern m) {a b : Node} (h : Path a P.moves b) :
    (∀ i, 0 < (P i).w) ∧ ∀ j : Fin m, 0 < (P j.castSucc).w * sin (P j.castSucc).dst.t :=
  ⟨fun i => (h.valid (P.face_mem i)).1, fun j => Trial.positive (h.valid (P.trial_mem j))⟩

end Pattern

theorem FirstFailure.shortest_limit {V v : ℝ} {k : ℕ} (h : FirstFailure V k v)
    (C : MinimalFailureContract) (lo : 159 / 100 ≤ V) :
    ∃ P : Pattern (k - 1), P.Feasible ∧ P.S = 1 ∧ 1 - 2 / π ≤ P.X ∧ P.D = v * P.X ∧
      faceCount P.moves = k ∧ Shortest V P.initial P.moves P.terminal := by
  obtain ⟨P, hp, hs, hx, hd, hc, pos⟩ := h.closed_limit C lo
  exact ⟨P, hp, hs, hx, hd, hc, hp.shortest lo h pos⟩

end

end DelaunayDirect.SaturatedTrials
