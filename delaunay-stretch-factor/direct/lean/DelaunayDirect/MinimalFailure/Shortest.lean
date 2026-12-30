import DelaunayDirect.MinimalFailure.MarkedWalls

namespace DelaunayDirect.MinimalFailure
open DirectModel Real
noncomputable section

abbrev Endpoint := ℝ × PhysState
def src (m : MoveStep) : Endpoint := (m.srcWeight, m.src)
def dst (m : MoveStep) : Endpoint := (m.dstWeight, m.dst)

def ClosedMove : MoveStep → Prop
  | .face w s r => 0 < w ∧ ClosedState s ∧ ClosedState r ∧ s.h = r.h ∧ |r.φ - s.φ| ≤ s.t - r.t
  | .trial w v s r => ClosedTrial w v s r

def Runs : Endpoint → List MoveStep → Endpoint → Prop
  | x, [], y => x = y
  | x, m :: l, y => x = src m ∧ ClosedMove m ∧ Runs (dst m) l y

def charge (V : ℝ) (m : MoveStep) :=
  m.faceContrib - V * m.trialXContrib + m.dstWeight * markPrice V m.dst -
    m.srcWeight * markPrice V m.src

def excess (V : ℝ) (l : List MoveStep) := (l.map (charge V)).sum

structure Violation (V : ℝ) (x : Endpoint) (l : List MoveStep) (y : Endpoint) : Prop where
  path : Runs x l y
  first : Marked x.2
  last : Marked y.2
  pos : 0 < excess V l

structure Shortest (V : ℝ) (x : Endpoint) (l : List MoveStep) (y : Endpoint)
    (B : WithTop ℕ := ⊤) : Prop extends Violation V x l y where
  fits : ↑(faceCount l) ≤ B
  least : ∀ {a k b}, Violation V a k b → ↑(faceCount k) ≤ B → l.length ≤ k.length

variable {V : ℝ} {x y z : Endpoint} {p q l : List MoveStep} {m n : MoveStep} {B : WithTop ℕ}

theorem Violation.shortest (h : Violation V x l y) (budget : WithTop ℕ := ⊤)
    (fit : ↑(faceCount l) ≤ budget := by exact le_top) : ∃ a k b, Shortest V a k b budget := by
  classical
  have hex : ∃ i : ℕ, ∃ a k b, Violation V a k b ∧ ↑(faceCount k) ≤ budget ∧ k.length = i :=
    ⟨_, x, l, y, h, fit, rfl⟩
  obtain ⟨a, k, b, hk, hf, he⟩ := Nat.find_spec hex
  exact ⟨a, k, b, hk, hf, fun {s r t} hr fr =>
    he.le.trans (Nat.find_min' hex ⟨s, r, t, hr, fr, rfl⟩)⟩

attribute [local simp] MoveStep.src MoveStep.dst MoveStep.srcWeight MoveStep.dstWeight
  MoveStep.faceContrib MoveStep.trialXContrib

theorem Runs.excess_eq (h : Runs x l y) (V : ℝ) :
    excess V l = totalFaceGain l - V * totalTrialX l +
      y.1 * markPrice V y.2 - x.1 * markPrice V x.2 := by
  induction l generalizing x with
  | nil => simp [excess, totalFaceGain, totalTrialX, show x = y from h]
  | cons m l ih =>
    obtain ⟨rfl, _, ht⟩ := h
    change charge V m + excess V l = _
    rw [ih ht, totalFaceGain, totalTrialX]
    simp only [src, dst, charge]
    ring

theorem runs_append : Runs x (p ++ q) y ↔ ∃ z, Runs x p z ∧ Runs z q y := by
  induction p generalizing x with
  | nil => simp [Runs]
  | cons m p ih => simp [Runs, ih, and_assoc, ← exists_and_left]

theorem faceCount_append : faceCount (p ++ q) = faceCount p + faceCount q := by
  induction p <;> simp_all [faceCount, add_assoc]

theorem Shortest.compare {y' : Endpoint} (h : Shortest V x l y B) (v : Violation V z p y')
    (hf : faceCount p ≤ faceCount l) :
    l.length ≤ p.length := h.least v ((WithTop.coe_le_coe.mpr hf).trans h.fits)

theorem Shortest.unmarked (h : Shortest V x (p ++ q) y B) (hp : p ≠ []) (hq : q ≠ [])
    (h₁ : Runs x p z) (h₂ : Runs z q y) : ¬ Marked z.2 := by
  intro hz
  have pos := h.pos
  rw [show excess V (p ++ q) = excess V p + excess V q by simp [excess]] at pos
  rcases lt_or_ge 0 (excess V p) with e | e
  · have := h.compare ⟨h₁, h.first, hz, e⟩ (by simp [faceCount_append])
    simp [hq] at this
  · have := h.compare ⟨h₂, hz, h.last, by linarith⟩ (by simp [faceCount_append])
    simp [hp] at this

theorem merge_moves (hm : ClosedMove m) (hn : ClosedMove n) (hj : dst m = src n)
    (hk : m.isFace = n.isFace) (V : ℝ) :
    ∃ k, ClosedMove k ∧ src k = src m ∧ dst k = dst n ∧ k.isFace = m.isFace ∧
      charge V m + charge V n ≤ charge V k := by
  cases m <;> cases n <;> try contradiction
  all_goals simp [dst, src] at hj
  · rename_i w s r v r' t
    obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨hw, hs, _, h₁, g₁⟩ := hm
    obtain ⟨_, _, ht, h₂, g₂⟩ := hn
    refine ⟨.face w s t, ⟨hw, hs, ht, h₁.trans h₂, ?_⟩, rfl, rfl, rfl, ?_⟩
    · linarith [abs_sub_le t.φ r.φ s.φ]
    have hg : faceGain s r + faceGain r t ≤ faceGain s t := by
      unfold faceGain
      linarith [abs_sub_le t.alpha r.alpha s.alpha]
    simp [charge]
    linarith [mul_le_mul_of_nonneg_left hg hw.le]
  · rename_i w u s r u' v r' t
    obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨hw, _, hs, _, ps, _, f, d, a, b, c⟩ := hm
    obtain ⟨_, hv, _, ht, _, pt, g, e, a', b', c'⟩ := hn
    refine ⟨.trial w v s t, ⟨hw, hv, hs, ht, ps, pt, f.trans g, d.trans e,
      a.trans a', b.trans b', c.trans c'⟩, rfl, rfl, rfl, ?_⟩
    apply le_of_eq
    simp [charge, trialMu, f]
    ring

theorem Shortest.alternating (h : Shortest V x l y B) : IsAlternating l := by
  suffices List.IsChain (fun a b : MoveStep => a.isFace ≠ b.isFace) l by
    clear h
    induction l using List.twoStepInduction <;> simp_all [IsAlternating]
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  rintro m n p q rfl hk
  obtain ⟨z, hp, rfl, hm, hj, hn, hq⟩ := runs_append.mp h.path
  obtain ⟨k, hv, hs, hd, hf, he⟩ := merge_moves hm hn hj hk V
  have path : Runs x (p ++ k :: q) y :=
    runs_append.mpr ⟨_, hp, hs.symm, hv, hd.symm ▸ hq⟩
  have pos := h.pos
  have bound := h.compare ⟨path, h.first, h.last, by
    simp only [excess, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at pos ⊢
    linarith⟩ (by simp [faceCount_append, faceCount, hf])
  simp at bound

theorem Shortest.move (h : Shortest V x l y B) (hm : m ∈ l) : ClosedMove m ∧ src m ≠ dst m := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, hp, rfl, hv, hq⟩ := runs_append.mp h.path
  refine ⟨hv, fun e => ?_⟩
  have he : charge V m = 0 := by
    cases m <;> simp [src, dst] at e
    · simp [charge, faceGain, e]
    · simp [charge, trialMu, e.1, e.2]
  have path : Runs x (p ++ q) y := runs_append.mpr ⟨_, hp, e.symm ▸ hq⟩
  have bound := h.compare ⟨path, h.first, h.last, by simpa [excess, he] using h.pos⟩
    (by simp [faceCount_append, faceCount])
  simp at bound

theorem Shortest.trial_strict {w v : ℝ} {s r : PhysState} (h : Shortest V x l y B)
    (hm : MoveStep.trial w v s r ∈ l) : s.t < r.t := by
  obtain ⟨⟨hw, _, _, _, ps, _, hφ, ht, hx, he, hb⟩, ne⟩ := h.move hm
  refine ht.lt_of_ne fun e => ne ?_
  have ew : w = v := mul_right_cancel₀ ps.ne' (by rwa [← e] at hx)
  subst v
  rw [hφ, e] at hb
  have hh := sub_left_inj.mp (mul_left_cancel₀ hw.ne' hb)
  have ee := mul_left_cancel₀ hw.ne' he
  change (w, s) = (w, r)
  cases s; cases r; simp_all

theorem Shortest.no_marked_move (h : Shortest V x l y B) (hV : 159 / 100 ≤ V)
    (hm : m ∈ l) (hs : Marked m.src) (hr : Marked m.dst) : False := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hm
  obtain ⟨_, hp, rfl, hv, hq⟩ := runs_append.mp h.path
  have ep : p = [] := by
    by_contra ne
    exact h.unmarked ne (List.cons_ne_nil _ _) hp ⟨rfl, hv, hq⟩ hs
  subst p
  have eq : q = [] := by
    by_contra ne
    exact Shortest.unmarked (p := [m]) (q := q) h (by simp) ne ⟨hp, hv, rfl⟩ hq hr
  subst q
  have pos : 0 < charge V m := by simpa [excess] using h.pos
  cases m with
  | face w s r =>
    obtain ⟨hw, cs, cr, hh, hg⟩ := hv
    have pass := marked_face_passes cs cr hh hg hs hr hV
    simp [charge] at pos
    linarith [mul_le_mul_of_nonneg_left pass hw.le]
  | trial w v s r =>
    simp [charge] at pos
    linarith [(ClosedTrial.walls hv V).2]

theorem Shortest.endpoint_face (h : Shortest V x l y B) (hV : 159 / 100 ≤ V)
    (hm : m ∈ l) (he : Marked m.src ∨ Marked m.dst) : m.isFace = true := by
  cases m with
  | face => rfl
  | trial w v s r =>
    have hw := (ClosedTrial.walls (h.move hm).1 V).1
    exact (h.no_marked_move hV hm (he.elim id hw.mpr) (he.elim hw.mp id)).elim

theorem alternating_count (ha : IsAlternating (m :: l))
    (he : ∀ n, (m :: l).getLast? = some n → n.isFace = true) :
    (m :: l).length + (if m.isFace then 1 else 0) = 2 * faceCount (m :: l) := by
  induction l generalizing m with
  | nil => simp [faceCount, he m rfl]
  | cons n l ih =>
    rw [List.getLast?_cons_cons] at he
    have h := ih ha.2 he
    have ne := ha.1
    rw [faceCount, List.length_cons]
    cases a : m.isFace <;> cases b : n.isFace <;> simp [a, b] at ne h ⊢ <;> omega

theorem Shortest.pattern (h : Shortest V x l y B) (hV : 159 / 100 ≤ V) :
    ∃ j : ℕ, 1 ≤ j ∧ l.length = 2 * j + 1 ∧ faceCount l = j + 1 := by
  cases l with
  | nil => simpa [excess] using h.pos
  | cons m l =>
    obtain ⟨rfl, _, tail⟩ := h.path
    have first := h.endpoint_face hV (List.mem_cons_self ..) (.inl h.first)
    have count := alternating_count h.alternating (by
      intro n hn
      obtain ⟨p, e⟩ := List.getLast?_eq_some_iff.mp hn
      obtain ⟨_, _, _, _, ey⟩ := runs_append.mp (e ▸ h.path : Runs _ (p ++ [n]) y)
      change dst n = y at ey
      subst y
      exact h.endpoint_face hV (by simp [e]) (.inr h.last))
    rw [first, ite_eq_left rfl] at count
    cases l with
    | nil =>
      change dst m = y at tail
      subst y
      exact (h.no_marked_move hV (by simp) h.first h.last).elim
    | cons n l =>
      refine ⟨faceCount (m :: n :: l) - 1, ?_⟩
      simp only [List.length_cons] at count ⊢
      omega

theorem Shortest.face_budget {a b : Endpoint} (h : Shortest V x l y) (hV : 159 / 100 ≤ V)
    (v : Violation V a p b) : l.length + 1 ≤ 2 * faceCount p ∧ faceCount l ≤ faceCount p := by
  obtain ⟨_, k, _, hk⟩ := v.shortest (faceCount p) le_rfl
  have le := h.least hk.toViolation le_top
  have fit : faceCount k ≤ faceCount p := WithTop.coe_le_coe.mp hk.fits
  obtain ⟨i, _, _, _⟩ := hk.pattern hV
  obtain ⟨j, _, _, _⟩ := h.pattern hV
  omega

theorem Violation.two_faces_le (h : Violation V x l y) (hV : 159 / 100 ≤ V) :
    2 ≤ faceCount l := by
  obtain ⟨_, k, _, hk⟩ := h.shortest
  have hf := (hk.face_budget hV h).2
  obtain ⟨j, _, _, _⟩ := hk.pattern hV
  omega

end
end DelaunayDirect.MinimalFailure
