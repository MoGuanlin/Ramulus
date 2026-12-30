import DelaunayDirect.MinimalFailure.PhysicalWords

namespace DelaunayDirect.MinimalFailure
open DirectModel Real
noncomputable section

def entryAt (h : ℝ) : PhysState := ⟨π - arccos h, π, 0, h⟩
def exitAt (h : ℝ) : PhysState := ⟨arccos h, 0, 0, h⟩

variable {s r t : PhysState} {w V : ℝ} {x y : Endpoint} {l : List MoveStep}

theorem ClosedState.apices (hs : ClosedState s) (hn : ¬ Marked s) :
    (entryAt s.h).IsEntry ∧ (exitAt s.h).IsExit ∧
    |s.φ - (entryAt s.h).φ| < π - s.t ∧ |(exitAt s.h).φ - s.φ| < s.t := by
  obtain ⟨_, _, _, _, _, lo, hi⟩ := hs.interior hn
  have hl := (neg_one_le_cos _).trans_lt lo
  have hu := hi.trans_le (cos_le_one _)
  have ha := arccos_pos.mpr hu
  have hb := arccos_lt_pi.mpr hl
  have hc := cos_arccos hl.le hu.le
  obtain ⟨gi, go, ei, eo⟩ := hs.apex_guards rfl
  have off := mt (hs.rectangle rfl).2.mpr hn
  refine ⟨⟨sub_pos.mpr hb, sub_lt_self _ ha, rfl, rfl, ?_⟩, ⟨ha, hb, rfl, rfl, hc.symm⟩,
    gi.lt_of_ne (fun e => off (.inl (ei.mp e))), go.lt_of_ne (fun e => off (.inr (eo.mp e)))⟩
  simp [entryAt, hc]

theorem ClosedState.apex_eq (hs : ClosedState s) :
    (s.t = π → s = entryAt s.h) ∧ (s.t = 0 → s = exitAt s.h) := by
  have box := (hs.rectangle rfl).1
  have he := hs.label
  constructor <;> intro ht
  · rw [ht, sin_pi, abs_nonpos_iff] at he
    have hp : s.φ = π - arccos s.h := by linarith
    cases s
    simp_all only [entryAt]
  · rw [ht, sin_zero, abs_nonpos_iff] at he
    have hp : s.φ = arccos s.h := by linarith
    cases s
    simp_all only [exitAt]

private theorem merge_faces (h₁ : ClosedMove (.face w s r)) (h₂ : ClosedMove (.face w r t))
    (V : ℝ) : ClosedMove (.face w s t) ∧
    charge V (.face w s r) + charge V (.face w r t) ≤ charge V (.face w s t) := by
  obtain ⟨k, hk, hs, ht, hf, hg⟩ := merge_moves h₁ h₂ rfl rfl V
  cases k with
  | trial => contradiction
  | face =>
    change (_, _) = (w, s) at hs
    change (_, _) = (w, t) at ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    cases ht
    exact ⟨hk, hg⟩

attribute [local simp] MoveStep.src MoveStep.dst MoveStep.srcWeight MoveStep.dstWeight
  MoveStep.faceContrib MoveStep.trialXContrib

theorem attach_entry (h : ClosedMove (.face w s r)) (ms : Marked s) (nr : ¬ Marked r)
    (V : ℝ) : ClosedMove (.face w (entryAt s.h) r) ∧
    charge V (.face w s r) ≤ charge V (.face w (entryAt s.h) r) := by
  obtain ⟨hw, cs, cr, hh, hg⟩ := h
  have ha := congrArg arccos hh.symm
  have no : ¬ Outgoing s (arccos s.h) := fun ho =>
    nr ((cr.rectangle ha).2.mpr (.inr ((face_sides cs cr rfl ha hg).2 ho)))
  have hi := ((cs.rectangle rfl).2.mp ms).resolve_right no
  have nh : ¬ Horizontal s := fun u => no (cs.horizontal_sides rfl u).2
  have ps := (cs.side_prices rfl nh V).1 hi
  have he : (entryAt s.h).IsEntry := by rw [hh]; exact (cr.apices nr).1
  obtain ⟨ce, _, pe⟩ := entry_info he V
  have zero : charge V (.face w (entryAt s.h) s) = 0 := by
    simp [charge, ps, pe]
    simp [faceGain, W, PhysState.alpha, entryAt,
      show s.φ + s.e - (π - arccos s.h) = s.φ + s.e + arccos s.h - π by ring]
    ring
  have m := merge_faces (w := w) (s := entryAt s.h) (r := s) (t := r)
    ⟨hw, ce, cs, rfl, (cs.apex_guards rfl).1⟩ ⟨hw, cs, cr, hh, hg⟩ V
  simpa only [zero, zero_add] using m

theorem attach_exit (h : ClosedMove (.face w s r)) (ns : ¬ Marked s) (mr : Marked r)
    (V : ℝ) : ClosedMove (.face w s (exitAt r.h)) ∧
    charge V (.face w s r) ≤ charge V (.face w s (exitAt r.h)) := by
  obtain ⟨hw, cs, cr, hh, hg⟩ := h
  have ha := congrArg arccos hh
  have ni : ¬ Incoming r (arccos r.h) := fun hi =>
    ns ((cs.rectangle ha).2.mpr (.inl ((face_sides cs cr ha rfl hg).1 hi)))
  have ho := ((cr.rectangle rfl).2.mp mr).resolve_left ni
  have nh : ¬ Horizontal r := fun u => ni (cr.horizontal_sides rfl u).1
  have pr := (cr.side_prices rfl nh V).2 ho
  have hx : (exitAt r.h).IsExit := by rw [← hh]; exact (cs.apices ns).2.1
  obtain ⟨cx, _, px⟩ := exit_info hx V
  have zero : charge V (.face w r (exitAt r.h)) = 0 := by
    simp [charge, pr, px]
    simp [faceGain, L, PhysState.alpha, exitAt, abs_sub_comm (arccos r.h)]
    ring
  have m := merge_faces (w := w) (s := s) (r := r) (t := exitAt r.h) ⟨hw, cs, cr, hh, hg⟩
    ⟨hw, cr, cx, rfl, by simpa [exitAt] using (cr.apex_guards rfl).2.1⟩ V
  simpa only [zero, add_zero] using m

theorem Shortest.outer_faces (h : Shortest V x l y) (hV : 159 / 100 ≤ V) :
    ∃ w s r p v u t, l = .face w s r :: (p ++ [.face v u t]) ∧ x = (w, s) ∧ y = (v, t) ∧
      ClosedMove (.face w s r) ∧ Runs (w, r) p (v, u) ∧ ClosedMove (.face v u t) ∧
      ¬ Marked r ∧ ¬ Marked u := by
  obtain ⟨j, hj, len, _⟩ := h.pattern hV
  cases l with
  | nil => simp at len
  | cons m l =>
    cases l using List.reverseRecOn with
    | nil => simp at len; omega
    | append_singleton p n =>
      obtain ⟨rfl, hm, tail⟩ := h.path
      obtain ⟨_, hp, rfl, hn, hy⟩ := runs_append.mp tail
      change dst n = y at hy
      subst y
      have first : m ∈ m :: (p ++ [n]) := by simp
      have last : n ∈ m :: (p ++ [n]) := by simp
      have fm := h.endpoint_face hV first (.inl h.first)
      have fn := h.endpoint_face hV last (.inr h.last)
      have nr := h.no_marked_move hV first h.first
      have nu : ¬ Marked n.src := fun e => h.no_marked_move hV last e h.last
      cases m <;> cases n <;> try contradiction
      exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, hm, hp, hn, nr, nu⟩

def SlackEnds (l : List MoveStep) : Prop :=
  ∃ w s r p v u t, l = .face w s r :: (p ++ [.face v u t]) ∧
    |r.φ - s.φ| < s.t - r.t ∧ |t.φ - u.φ| < u.t - t.t

theorem Shortest.apex_ends (h : Shortest V x l y) (hV : 159 / 100 ≤ V)
    (he : x.2.t = π) (hx : y.2.t = 0) : x.2.IsEntry ∧ y.2.IsExit ∧ SlackEnds l := by
  obtain ⟨w, s, r, p, v, u, t, rfl, rfl, rfl, hf, _, hl, nr, nu⟩ := h.outer_faces hV
  obtain ⟨_, cs, cr, h₁, _⟩ := hf
  obtain ⟨_, cu, ct, h₂, _⟩ := hl
  have es := (cs.apex_eq.1 he).trans (congrArg entryAt h₁)
  have et := (ct.apex_eq.2 hx).trans (congrArg exitAt h₂.symm)
  subst s t
  obtain ⟨entry, _, left, _⟩ := cr.apices nr
  obtain ⟨_, exit, _, right⟩ := cu.apices nu
  refine ⟨entry, exit, w, _, r, p, v, u, _, rfl, left, ?_⟩
  simpa [exitAt] using right

theorem ClosedState.marked_of_apex (hs : ClosedState s) (ht : s.t = π ∨ s.t = 0) : Marked s := by
  by_contra hn
  obtain ⟨_, _, lo, hi, _⟩ := hs.interior hn
  exact ht.elim hi.ne lo.ne'

theorem Shortest.of_same_length {a b : Endpoint} {k : List MoveStep}
    (h : Shortest V x l y) (v : Violation V a k b) (len : k.length = l.length) :
    Shortest V a k b :=
  ⟨v, le_top, fun hv hb => len.le.trans (h.least hv hb)⟩

theorem Shortest.passes_of_shorter {a b : Endpoint} {k : List MoveStep}
    (h : Shortest V x l y) (path : Runs a k b) (ma : Marked a.2) (mb : Marked b.2)
    (len : k.length < l.length) : excess V k ≤ 0 :=
  le_of_not_gt fun pos => len.not_ge (h.least ⟨path, ma, mb, pos⟩ le_top)

theorem Shortest.attach_apices (h : Shortest V x l y) (hV : 159 / 100 ≤ V) :
    ∃ a k b, Shortest V a k b ∧ a.2.IsEntry ∧ b.2.IsExit ∧ SlackEnds k ∧
      k.length = l.length ∧ faceCount k = faceCount l ∧ excess V l ≤ excess V k := by
  obtain ⟨w, s, r, p, v, u, t, rfl, rfl, rfl, hf, hp, hl, nr, nu⟩ := h.outer_faces hV
  obtain ⟨hin, gin⟩ := attach_entry hf h.first nr V
  obtain ⟨hout, gout⟩ := attach_exit hl nu h.last V
  let k := MoveStep.face w (entryAt s.h) r :: (p ++ [.face v u (exitAt t.h)])
  let a : Endpoint := (w, entryAt s.h)
  let b : Endpoint := (v, exitAt t.h)
  have path : Runs a k b :=
    ⟨rfl, hin, runs_append.mpr ⟨_, hp, rfl, hout, rfl⟩⟩
  have gain : excess V (.face w s r :: (p ++ [.face v u t])) ≤ excess V k := by
    simp only [k, excess, List.map_cons, List.map_append, List.sum_append, List.sum_cons,
      List.map_nil, List.sum_nil, add_zero]
    exact add_le_add gin (add_le_add le_rfl gout)
  have len : k.length = (MoveStep.face w s r :: (p ++ [.face v u t])).length := by simp [k]
  have first : Marked a.2 := hin.2.1.marked_of_apex (.inl rfl)
  have last : Marked b.2 := hout.2.2.1.marked_of_apex (.inr rfl)
  have hk := h.of_same_length ⟨path, first, last, h.pos.trans_le gain⟩ len
  obtain ⟨he, hx, slack⟩ := hk.apex_ends hV rfl rfl
  refine ⟨a, k, b, hk, he, hx, slack, len, ?_, gain⟩
  simp [k, faceCount_append, faceCount, MoveStep.isFace]

theorem Shortest.min_faces (h : Shortest V x l y) (hV : 159 / 100 ≤ V)
    (A : PhysWord) (hf : ¬ A.PassesAt V) : faceCount l ≤ faceCount A.moves := by
  obtain ⟨_, _, hv⟩ := violation_of_failure A hf
  exact (h.face_budget hV hv).2

theorem minimum_failure (hV : 159 / 100 ≤ V) (A : PhysWord) (hf : ¬ A.PassesAt V) :
    ∃ (D : PhysWord) (x y : Endpoint), faceCount D.moves ≤ faceCount A.moves ∧
      IsAlternating D.moves ∧ ¬ D.PassesAt V ∧ SlackEnds D.moves ∧
      Shortest V x D.moves y ∧ x.2.IsEntry ∧ y.2.IsExit := by
  obtain ⟨_, _, hv⟩ := violation_of_failure A hf
  obtain ⟨_, _, _, h⟩ := hv.shortest
  obtain ⟨x, k, y, hk, he, hx, slack, _⟩ := h.attach_apices hV
  obtain ⟨D, rfl, hd⟩ := hk.physical he hx
  exact ⟨D, x, y, hk.min_faces hV A hf, hk.alternating, hd, slack, hk, he, hx⟩

end
end DelaunayDirect.MinimalFailure
