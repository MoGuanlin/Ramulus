import DelaunayDirect.SaturatedTrials.MarkedComparison

namespace DelaunayDirect.SaturatedTrials.Wall

open DirectModel Real

noncomputable section

abbrev Node := ℝ × PhysState

def start (m : MoveStep) : Node := (m.srcWeight, m.src)
def finish (m : MoveStep) : Node := (m.dstWeight, m.dst)

def Path : Node → List MoveStep → Node → Prop
  | a, [], b => a = b
  | a, m :: l, b => a = start m ∧ Valid m ∧ Path (finish m) l b

def excess (V : ℝ) (a : Node) (l : List MoveStep) (b : Node) :=
  gain V l + b.1 * price V b.2 - a.1 * price V a.2

structure Violation (V : ℝ) (a : Node) (l : List MoveStep) (b : Node) : Prop where
  path : Path a l b
  left : Marked a.2
  right : Marked b.2
  pos : 0 < excess V a l b

structure Shortest (V : ℝ) (a : Node) (l : List MoveStep) (b : Node) : Prop
    extends Violation V a l b where
  minimal : ∀ {x p y}, Violation V x p y → l.length ≤ p.length

variable {a b x : Node} {l p q : List MoveStep} {V : ℝ}

theorem path_append : Path a (p ++ q) b ↔ ∃ x, Path a p x ∧ Path x q b := by
  induction p generalizing a with
  | nil => simp [Path]
  | cons m p ih => simp [Path, ih, and_assoc, exists_and_left]

theorem Path.append (hp : Path a p x) (hq : Path x q b) : Path a (p ++ q) b :=
  path_append.mpr ⟨x, hp, hq⟩

theorem Path.valid (h : Path a l b) {m : MoveStep} (hm : m ∈ l) : Valid m := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, _, hq⟩ := path_append.mp h
  exact hq.2.1

theorem Path.endpoints (h : Path a l b) (ne : l ≠ []) :
    ∃ m n, l.head? = some m ∧ l.getLast? = some n ∧ a = start m ∧ finish n = b ∧
      Valid m ∧ Valid n := by
  induction l using IsComposable.induct generalizing a with
  | case1 => exact (ne rfl).elim
  | case2 m => exact ⟨m, m, rfl, rfl, h.1, h.2.2, h.2.1, h.2.1⟩
  | case3 m n l ih =>
    obtain ⟨_, z, _, hz, _, he, _, hv⟩ := ih h.2.2 (by simp)
    exact ⟨m, z, rfl, by rw [List.getLast?_cons_cons, hz], h.1, he, h.2.1, hv⟩

theorem Path.composable (h : Path a l b) (ne : l ≠ []) (hv : ∀ m ∈ l, m.IsValid) :
    IsComposable l := by
  induction l using IsComposable.induct generalizing a with
  | case1 => exact (ne rfl).elim
  | case2 m => exact hv m (by simp)
  | case3 m n l ih =>
    have e : finish m = start n := h.2.2.1
    exact ⟨hv m (by simp), congrArg Prod.snd e, congrArg Prod.fst e,
      ih h.2.2 (by simp) (fun u hu => hv u (List.mem_cons_of_mem _ hu))⟩

theorem gain_append (V : ℝ) (p q : List MoveStep) : gain V (p ++ q) = gain V p + gain V q := by
  induction p with
  | nil => simp [gain, totalFaceGain, totalTrialX]
  | cons m p ih => rw [List.cons_append, gain_cons, ih, gain_cons, add_assoc]

theorem excess_append (V : ℝ) (a x b : Node) (p q : List MoveStep) :
    excess V a (p ++ q) b = excess V a p x + excess V x q b := by
  unfold excess
  rw [gain_append]
  ring

theorem Path.of_physical {m n : MoveStep} (hc : IsComposable l)
    (hm : l.head? = some m) (hn : l.getLast? = some n) : Path (start m) l (finish n) := by
  induction l using IsComposable.induct generalizing m with
  | case1 => simp at hm
  | case2 u =>
    simp at hm hn
    subst m n
    exact ⟨rfl, Valid.of_physical hc, rfl⟩
  | case3 u v l ih =>
    simp at hm
    subst m
    rw [List.getLast?_cons_cons] at hn
    have e : finish u = start v := Prod.ext hc.2.2.1 hc.2.1
    exact ⟨rfl, Valid.of_physical hc.1, e.symm ▸ ih hc.2.2.2 (m := v) rfl hn⟩

theorem violation_iff {W : PhysWord} {m n : MoveStep}
    (hm : W.moves.head? = some m) (he : m.src.IsEntry)
    (hn : W.moves.getLast? = some n) (hx : n.dst.IsExit) :
    Violation V (start m) W.moves (finish n) ↔ ¬W.PassesAt V := by
  obtain ⟨ma, ea⟩ := apex V (closed_of_physical (.inl he)) (.inr he.2.2.1)
  obtain ⟨mb, eb⟩ := apex V (closed_of_physical (.inr (.inl hx))) (.inl hx.2.2.1)
  have e : excess V (start m) W.moves (finish n) = totalFaceGain W.moves - V * W.X_denom := by
    simp only [excess, gain, start, finish, ea, eb, he.2.2.1, hx.2.2.1, cos_pi, cos_zero,
      PhysWord.X_denom, PhysWord.w_in, PhysWord.w_out, PhysWord.φ_in, PhysWord.φ_out, hm, hn]
    ring
  rw [PhysWord.PassesAt, not_le, ← sub_pos, ← e]
  exact ⟨Violation.pos, fun h => ⟨Path.of_physical W.hcomp hm hn, ma, mb, h⟩⟩

theorem Violation.ne_nil (h : Violation V a l b) : l ≠ [] := by
  rintro rfl
  have e : a = b := h.path
  simpa [e, excess, gain, totalFaceGain, totalTrialX] using h.pos

theorem Violation.shortest (h : Violation V a l b) : ∃ x p y, Shortest V x p y := by
  classical
  have ex : ∃ n, ∃ x p y, Violation V x p y ∧ p.length = n := ⟨_, a, l, b, h, rfl⟩
  obtain ⟨x, p, y, hp, e⟩ := Nat.find_spec ex
  exact ⟨x, p, y, hp, fun {u q v} hq => e.trans_le (Nat.find_min' ex ⟨u, q, v, hq, rfl⟩)⟩

theorem Shortest.unmarked (h : Shortest V a (p ++ q) b) (hp : Path a p x) (hq : Path x q b)
    (np : p ≠ []) (nq : q ≠ []) : ¬Marked x.2 := by
  intro hx
  have hs := h.pos
  rw [excess_append V a x] at hs
  have lp := List.length_pos_iff.mpr np
  have lq := List.length_pos_iff.mpr nq
  by_cases ht : 0 < excess V a p x
  · have lt := h.minimal ⟨hp, h.left, hx, ht⟩
    rw [List.length_append] at lt
    omega
  · have lt := h.minimal ⟨hq, hx, h.right, by linarith⟩
    rw [List.length_append] at lt
    omega

theorem Shortest.only_ends (h : Shortest V a l b) {m : MoveStep} (hm : m ∈ l) :
    (Marked m.src → start m = a) ∧ (Marked m.dst → finish m = b) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, hp, rfl, hv, hq⟩ := path_append.mp h.path
  constructor
  · intro hu
    rcases eq_or_ne p [] with rfl | ne
    · exact Eq.symm hp
    exact (h.unmarked hp ⟨rfl, hv, hq⟩ ne (by simp) hu).elim
  · intro hu
    rcases eq_or_ne q [] with rfl | ne
    · exact hq
    have h' : Shortest V a ((p ++ [m]) ++ q) b := by simpa using h
    have step : Path (start m) [m] (finish m) := ⟨rfl, hv, rfl⟩
    exact (h'.unmarked (hp.append step) hq (by simp) ne hu).elim

theorem Shortest.physical (h : Shortest V a l b) (ha : a.2.IsEntry) (hb : b.2.IsExit) :
    ∃ W : PhysWord, W.moves = l ∧ ¬W.PassesAt V := by
  have comp : IsComposable l := by
    apply h.path.composable h.ne_nil
    intro m hm
    have hv := h.path.valid hm
    obtain ⟨hs, ht⟩ := h.only_ends hm
    cases m with
    | face w s t =>
      refine ⟨hv.1, ?_, ?_, hv.2.height, hv.2.guard⟩
      · by_cases hu : Marked s
        · exact .inl ((show s = a.2 from congrArg Prod.snd (hs hu)).symm ▸ ha)
        · exact .inr (.inr (interior_of_unmarked hv.2.start hu))
      · by_cases hu : Marked t
        · exact .inr (.inl ((show t = b.2 from congrArg Prod.snd (ht hu)).symm ▸ hb))
        · exact .inr (.inr (interior_of_unmarked hv.2.finish hu))
    | trial w v s t =>
      apply Trial.physical hv
      intro hu
      have e : s.t = π := (congrArg (fun x : Node => x.2.t) (hs hu)).trans ha.2.2.1
      have hx := Trial.positive hv
      simp [e] at hx
  obtain ⟨m, n, hm, hn, rfl, rfl, _, _⟩ := h.path.endpoints h.ne_nil
  let W : PhysWord := ⟨l, comp, ⟨m, hm, ha⟩, ⟨n, hn, hb⟩⟩
  exact ⟨W, rfl, (violation_iff (W := W) hm ha hn hb).mp h.toViolation⟩

theorem Violation.not_singleton {m : MoveStep} (h : Violation V a [m] b)
    (lo : 159 / 100 ≤ V) : False := by
  obtain ⟨rfl, hv, rfl⟩ := h.path
  have pass := hv.passes lo h.left h.right
  apply h.pos.not_ge
  simpa [excess, start, finish, gain, totalFaceGain, totalTrialX, sub_nonpos] using pass

theorem Shortest.nonidentity (h : Shortest V a l b) {m : MoveStep} (hm : m ∈ l) :
    start m ≠ finish m := by
  intro e
  have zero : m.faceContrib - V * m.trialXContrib = 0 := by
    cases m with
    | face w s t =>
      have he : s = t := congrArg Prod.snd e
      simp [he, MoveStep.faceContrib, MoveStep.trialXContrib, faceGain]
    | trial w v s t =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (w, s) = (v, t) from e)
      simp [MoveStep.faceContrib, MoveStep.trialXContrib, trialMu]
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, hp, rfl, _, hq⟩ := path_append.mp h.path
  rw [← e] at hq
  have pos := h.pos
  rw [excess, gain_append, gain_cons, zero, zero_add, ← gain_append] at pos
  have le := h.minimal ⟨hp.append hq, h.left, h.right, pos⟩
  simp at le

private theorem state_eq {s t : PhysState} (hp : s.φ = t.φ) (ht : s.t = t.t)
    (he : s.e = t.e) (hh : s.h = t.h) : s = t := by
  change PhysState.mk s.φ s.t s.e s.h = PhysState.mk t.φ t.t t.e t.h
  rw [hp, ht, he, hh]

theorem Shortest.strict_trial (h : Shortest V a l b) {w v : ℝ} {s t : PhysState}
    (hm : .trial w v s t ∈ l) : s.t < t.t := by
  have f : Trial w v s t := h.path.valid hm
  refine f.order.lt_of_ne fun ht => h.nonidentity hm ?_
  have hx := f.width
  rw [← ht] at hx
  have hw := mul_right_cancel₀ (right_ne_zero_of_mul f.positive.ne') hx
  subst v
  have hh := mul_left_cancel₀ f.weight.ne' f.height
  rw [ht, f.direction, sub_left_inj] at hh
  exact Prod.ext rfl (state_eq f.direction ht (mul_left_cancel₀ f.weight.ne' f.label) hh)

theorem Shortest.decrease (h : Shortest V a l b) {w : ℝ} {s t : PhysState}
    (hm : .face w s t ∈ l) (hz : t.alpha = s.alpha) : t.t < s.t := by
  have f : Face s t := (h.path.valid hm).2
  refine (sub_nonneg.mp ((abs_nonneg _).trans f.guard)).lt_of_ne fun ht => h.nonidentity hm ?_
  have hp := sub_eq_zero.mp (abs_nonpos_iff.mp (f.guard.trans_eq (sub_eq_zero.mpr ht.symm)))
  rw [PhysState.alpha, PhysState.alpha, hp, add_right_inj] at hz
  exact Prod.ext rfl (state_eq hp.symm ht.symm hz.symm f.height)

theorem Shortest.outer_faces (h : Shortest V a l b) (lo : 159 / 100 ≤ V) :
    ∃ m p n, l = m :: (p ++ [n]) ∧ m.isFace ∧ n.isFace ∧ ¬Marked m.dst ∧ ¬Marked n.src := by
  cases l with
  | nil => exact (h.ne_nil rfl).elim
  | cons m l =>
    induction l using List.reverseRecOn with
    | nil => exact (h.not_singleton lo).elim
    | append_singleton p n _ =>
      obtain ⟨rfl, hm, ht⟩ := h.path
      obtain ⟨x, hp, hx⟩ := path_append.mp ht
      obtain ⟨rfl, hn, rfl⟩ := hx
      have u : ¬Marked m.dst := Shortest.unmarked (p := [m]) (q := p ++ [n]) h
        ⟨rfl, hm, rfl⟩ ht (by simp) (by simp)
      have v : ¬Marked n.src := Shortest.unmarked (p := m :: p) (q := [n]) h
        ⟨rfl, hm, hp⟩ ⟨rfl, hn, rfl⟩ (by simp) (by simp)
      refine ⟨m, p, n, rfl, ?_, ?_, u, v⟩
      · cases m with
        | face => rfl
        | trial => exact (u (Trial.marked_iff hm |>.mp h.left)).elim
      · cases n with
        | face => rfl
        | trial => exact (v (Trial.marked_iff hn |>.mpr h.right)).elim

private theorem section_open {s : PhysState} (hs : ClosedState s) (hu : ¬Marked s) :
    arccos s.h ∈ Set.Ioo 0 π := by
  have ne : ¬(arccos s.h = 0 ∨ arccos s.h = π) := fun he => hu (extreme 0 hs he).1
  exact ⟨(arccos_nonneg _).lt_of_ne (fun e => ne (.inl e.symm)),
    (arccos_le_pi _).lt_of_ne (fun e => ne (.inr e))⟩

theorem Shortest.sides (h : Shortest V a l b) (lo : 159 / 100 ≤ V) :
    (Incoming a.2 ∧ ¬Outgoing a.2 ∧ ¬Horizontal a.2 ∧ arccos a.2.h ∈ Set.Ioo 0 π) ∧
    (Outgoing b.2 ∧ ¬Incoming b.2 ∧ ¬Horizontal b.2 ∧ arccos b.2.h ∈ Set.Ioo 0 π) := by
  obtain ⟨m, p, n, rfl, hm, hn, hu, hv⟩ := h.outer_faces lo
  obtain ⟨rfl, fm, ht⟩ := h.path
  obtain ⟨_, _, rfl, fn, rfl⟩ := path_append.mp ht
  have f : Face m.src m.dst := by cases m <;> [exact fm.2; contradiction]
  have g : Face n.src n.dst := by cases n <;> [exact fn.2; contradiction]
  have left : ¬Outgoing m.src :=
    fun ho => hu ((marked_iff f.finish).mpr (.inr (f.outgoing ho)))
  have right : ¬Incoming n.dst :=
    fun hi => hv ((marked_iff g.start).mpr (.inl (g.incoming hi)))
  have h₁ := section_open f.finish hu
  have h₂ := section_open g.start hv
  rw [← f.height] at h₁
  rw [g.height] at h₂
  exact ⟨⟨((marked_iff f.start).mp h.left).resolve_right left, left,
    fun hh => left (horizontal_sides f.start hh).2, h₁⟩,
    ((marked_iff g.finish).mp h.right).resolve_left right, right,
    fun hh => right (horizontal_sides g.finish hh).1, h₂⟩

end

end DelaunayDirect.SaturatedTrials.Wall
