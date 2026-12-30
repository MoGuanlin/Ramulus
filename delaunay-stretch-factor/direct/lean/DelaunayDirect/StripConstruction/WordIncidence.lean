import DelaunayDirect.StripConstruction.WordFaces

noncomputable section
namespace DelaunayDirect.StripConstruction

namespace WordIndex

variable {n k : ℕ} {e s : WordIndex n k × WordIndex n k} {v o q : WordIndex n k}

def CyclicSide (e : WordIndex n k × WordIndex n k) (v : WordIndex n k)
    (s : WordIndex n k × WordIndex n k) (o : WordIndex n k) : Prop :=
  (s = e ∧ o = v) ∨ (s = (e.2, v) ∧ o = e.1) ∨ (s = (v, e.1) ∧ o = e.2)

theorem CyclicSide.cycle (h : CyclicSide e v s o) : CyclicSide e v (s.2, o) s.1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)
  · exact .inl ⟨rfl, rfl⟩

theorem CyclicSide.cases_side (h : CyclicSide e v s o) :
    (s = e ∧ o = v) ∨ NewSide e v s := by
  rcases h with h | ⟨hs, _⟩ | ⟨hs, _⟩
  · exact .inl h
  · exact .inr (.inl hs)
  · exact .inr (.inr hs)

theorem CyclicSide.unique (h : CyclicSide e v s o) (h' : CyclicSide e v s q) : o = q := by
  grind [CyclicSide]

theorem NewSide.exists_opposite (h : NewSide e v s) : ∃ o, CyclicSide e v s o := by
  rcases h with rfl | rfl
  · exact ⟨_, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨_, .inr (.inr ⟨rfl, rfl⟩)⟩

end WordIndex

namespace GroupWord

open WordIndex

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)
  {a b u v o q : WordIndex n k} {e d s : WordIndex n k × WordIndex n k}

def Incident (s : WordIndex n k × WordIndex n k) (o : WordIndex n k) : Prop :=
  ∃ e v, w.HalfFace e v ∧ CyclicSide e v s o

def HasSide (s : WordIndex n k × WordIndex n k) : Prop := ∃ o, w.Incident s o

def BoundarySide (s : WordIndex n k × WordIndex n k) (o : WordIndex n k) : Prop :=
  w.Incident s o ∧ ¬w.HasSide s.swap

variable {w}

theorem HalfFace.incident (h : w.HalfFace e v) : w.Incident e v :=
  ⟨e, v, h, .inl ⟨rfl, rfl⟩⟩

theorem Incident.cycle (h : w.Incident s o) : w.Incident (s.2, o) s.1 := by
  obtain ⟨e, v, hf, hs⟩ := h
  exact ⟨e, v, hf, hs.cycle⟩

theorem Incident.positive (h : w.Incident s o) :
    PositiveFace (w.point s.1) (w.point s.2) (w.point o) := by
  obtain ⟨e, v, hf, hs⟩ := h
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf.positive
  · exact hf.positive.cycle.cycle
  · exact hf.positive.cycle

theorem Incident.adj (h : w.Incident s o) : w.halfGraph.Adj s.1 s.2 := by
  obtain ⟨e, v, hf, hs⟩ := h
  rcases hs.cases_side with ⟨rfl, _⟩ | rfl | rfl
  · exact hf.sides.1
  · exact hf.new_sides.1
  · exact hf.new_sides.2

theorem ForwardEdge.hasSide (h : w.ForwardEdge u v) :
    w.HasSide (u, v) ∨ w.HasSide (v, u) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, b, ht, hu⟩
  · exact .inr ⟨_, w.first_face.incident⟩
  have hf := ht.oriented.incident
  unfold orientSide at hf
  split at hf
  · rcases hu with rfl | rfl
    · exact .inr ⟨_, hf.cycle.cycle⟩
    · exact .inl ⟨_, hf.cycle⟩
  · rcases hu with rfl | rfl
    · exact .inl ⟨_, hf.cycle⟩
    · exact .inr ⟨_, hf.cycle.cycle⟩

theorem halfGraph_adj_iff_side (w : GroupWord p n k) (a b : WordIndex n k) :
    w.halfGraph.Adj a b ↔ w.HasSide (a, b) ∨ w.HasSide (b, a) := by
  constructor
  · intro h
    exact ((w.halfGraph_adj a b).mp h).elim ForwardEdge.hasSide (fun hr => hr.hasSide.symm)
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h.adj
    · exact h.adj.symm

theorem HalfFace.rank_ge_two (h : w.HalfFace e v) : 2 ≤ v.rank := by
  have hne : e.1.rank ≠ e.2.rank := fun he => h.sides.1.ne (rank_injective he)
  rw [← h.rank_eq]
  omega

theorem HalfFace.new_rank (h : w.HalfFace e v) (hs : NewSide e v s) :
    max s.1.rank s.2.rank = v.rank := by
  have hp : w.PreviousSide (v.rank + 1) s := .inr ⟨e, v, h, rfl, hs⟩
  exact Nat.succ.inj hp.rank_eq

theorem HalfFace.new_no_reverse (h : w.HalfFace e v) (hs : NewSide e v s)
    (hd : w.HalfFace d u) : ¬NewSide d u s.swap := by
  intro ht
  have hv : v = u := by
    apply rank_injective
    rw [← h.new_rank hs, ← hd.new_rank ht, max_comm]
    rfl
  subst u
  obtain rfl := h.unique hd
  obtain ⟨hab, hb, ha⟩ := h.sides
  rcases hs with rfl | rfl <;>
    simp [NewSide, hab.ne, hab.symm.ne, hb.ne, ha.ne] at ht

theorem HalfFace.not_new (h : w.HalfFace e v) (hd : w.HalfFace d u) : ¬NewSide d u e := by
  intro hn
  by_cases he : e = (.fan 0, .base)
  · have hr := h.seam_iff.mp he
    have := hd.rank_ge_two
    rw [← h.rank_eq, hd.new_rank hn] at hr
    omega
  obtain ⟨_, ⟨_, _, hf, hs⟩, _⟩ := h.previous he
  exact hd.new_no_reverse hn hf hs

theorem HalfFace.no_reverse (h : w.HalfFace e v) : ¬w.HalfFace e.swap u := by
  intro hd
  obtain rfl := h.incoming_unique hd (.inr rfl)
  exact h.sides.1.ne (congrArg Prod.fst (h.unique hd))

theorem HalfFace.side_unique (h : w.HalfFace e v) (hs : CyclicSide e v s o)
    (hd : w.HalfFace d u) (ht : CyclicSide d u s q) : e = d ∧ v = u ∧ o = q := by
  have hv : v = u := by
    rcases hs.cases_side with ⟨rfl, _⟩ | hn
    · rcases ht.cases_side with ⟨rfl, _⟩ | hm
      · exact h.incoming_unique hd (.inl rfl)
      · exact (h.not_new hd hm).elim
    · rcases ht.cases_side with ⟨rfl, _⟩ | hm
      · exact (hd.not_new h hn).elim
      · exact rank_injective ((h.new_rank hn).symm.trans (hd.new_rank hm))
  subst u
  obtain rfl := h.unique hd
  exact ⟨rfl, rfl, hs.unique ht⟩

theorem Incident.unique (h : w.Incident s o) (h' : w.Incident s q) : o = q := by
  obtain ⟨_, _, hf, hs⟩ := h
  obtain ⟨_, _, hd, ht⟩ := h'
  exact (hf.side_unique hs hd ht).2.2

theorem HasSide.existsUnique (h : w.HasSide s) : ∃! o, w.Incident s o := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o, ho, fun _ hq => hq.unique ho⟩

theorem HasSide.existsUnique_face (h : w.HasSide s) :
    ∃! f : (WordIndex n k × WordIndex n k) × WordIndex n k,
      w.HalfFace f.1 f.2 ∧ ∃ o, CyclicSide f.1 f.2 s o := by
  obtain ⟨o, e, v, hf, hs⟩ := h
  refine ⟨(e, v), ⟨hf, o, hs⟩, ?_⟩
  rintro ⟨d, u⟩ ⟨hd, q, ht⟩
  obtain ⟨he, hv, _⟩ := hd.side_unique ht hf hs
  exact Prod.ext he hv

theorem HalfFace.new_reverse_iff (h : w.HalfFace e v) (hn : NewSide e v s) :
    w.Incident s.swap q ↔ w.HalfFace s.swap q := by
  refine ⟨?_, HalfFace.incident⟩
  rintro ⟨d, u, hd, ht⟩
  obtain ⟨he, rfl⟩ := ht.cases_side.resolve_right (h.new_no_reverse hn hd)
  exact he.symm ▸ hd

def JoinedSide (w : GroupWord p n k) (s : WordIndex n k × WordIndex n k)
    (v q : WordIndex n k) : Prop :=
  w.HalfFace s v ∧ ∃ d u, w.HalfFace d u ∧ u.rank + 1 = v.rank ∧
    NewSide d u s.swap ∧ CyclicSide d u s.swap q

theorem HalfFace.joined (h : w.HalfFace e v) (hr : w.Incident e.swap q) :
    w.JoinedSide e v q := by
  obtain ⟨d, u, hd, ht⟩ := hr
  have hn : NewSide d u e.swap := ht.cases_side.resolve_left (by
    rintro ⟨rfl, _⟩
    exact h.no_reverse hd)
  refine ⟨h, d, u, hd, ?_, hn, ht⟩
  rw [← hd.new_rank hn, ← h.rank_eq, max_comm]
  rfl

theorem JoinedSide.incidents (h : w.JoinedSide s v q) :
    w.Incident s v ∧ w.Incident s.swap q := by
  obtain ⟨hf, d, u, hd, _, _, ht⟩ := h
  exact ⟨hf.incident, d, u, hd, ht⟩

theorem JoinedSide.ranks (h : w.JoinedSide s v q) :
    q.rank < max s.1.rank s.2.rank ∧ max s.1.rank s.2.rank < v.rank := by
  obtain ⟨hf, d, u, hd, hr, hn, ht⟩ := h
  rw [Nat.succ.inj (hf.rank_eq.trans hr.symm)]
  refine ⟨?_, hr.le⟩
  rcases ht with ⟨he, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rw [he] at hn
    exact (hd.not_new hd hn).elim
  · exact hd.fresh.1
  · exact hd.fresh.2

theorem incident_both_iff (w : GroupWord p n k) (s : WordIndex n k × WordIndex n k)
    (o q : WordIndex n k) :
    w.Incident s o ∧ w.Incident s.swap q ↔ w.JoinedSide s o q ∨ w.JoinedSide s.swap q o := by
  constructor
  · rintro ⟨⟨e, v, hf, hs⟩, hq⟩
    rcases hs.cases_side with ⟨rfl, rfl⟩ | hn
    · exact .inl (hf.joined hq)
    · exact .inr (((hf.new_reverse_iff hn).mp hq).joined ⟨e, v, hf, hs⟩)
  · rintro (h | h)
    · exact h.incidents
    · exact h.incidents.symm

theorem joinedSide_exists_iff (w : GroupWord p n k) (s : WordIndex n k × WordIndex n k)
    (v : WordIndex n k) :
    (∃ q, w.JoinedSide s v q) ↔ w.HalfFace s v ∧ s ≠ (.fan 0, .base) := by
  constructor
  · rintro ⟨_, hf, _, _, hd, hr, _⟩
    refine ⟨hf, fun he => ?_⟩
    have := hd.rank_ge_two
    rw [hf.seam_iff.mp he] at hr
    omega
  · rintro ⟨hf, he⟩
    obtain ⟨u, ⟨hr, d, hd, hn⟩, _⟩ := hf.previous he
    obtain ⟨q, hq⟩ := hn.exists_opposite
    exact ⟨q, hf, d, u, hd, hr, hn, hq⟩

theorem HalfFace.reverse_iff (h : w.HalfFace e v) :
    w.HasSide e.swap ↔ e ≠ (.fan 0, .base) := by
  constructor
  · rintro ⟨q, hq⟩
    exact ((w.joinedSide_exists_iff e v).mp ⟨q, h.joined hq⟩).2
  · intro he
    obtain ⟨q, hj⟩ := (w.joinedSide_exists_iff e v).mpr ⟨h, he⟩
    exact ⟨q, hj.incidents.2⟩

theorem both_sides_iff (w : GroupWord p n k) (s : WordIndex n k × WordIndex n k) :
    w.HasSide s ∧ w.HasSide s.swap ↔
      (s ≠ (.fan 0, .base) ∧ ∃ v, w.HalfFace s v) ∨
      (s.swap ≠ (.fan 0, .base) ∧ ∃ v, w.HalfFace s.swap v) := by
  constructor
  · rintro ⟨⟨o, ho⟩, ⟨q, hq⟩⟩
    rcases (w.incident_both_iff s o q).mp ⟨ho, hq⟩ with hj | hj
    · exact .inl ⟨hj.1.reverse_iff.mp ⟨q, hq⟩, o, hj.1⟩
    · exact .inr ⟨hj.1.reverse_iff.mp ⟨o, ho⟩, q, hj.1⟩
  · rintro (⟨he, v, hf⟩ | ⟨he, v, hf⟩)
    · exact ⟨⟨v, hf.incident⟩, hf.reverse_iff.mpr he⟩
    · exact ⟨hf.reverse_iff.mpr he, v, hf.incident⟩

theorem seam_incidence (w : GroupWord p n k) :
    w.BoundarySide (.fan 0, .base) (.fan w.firstFan.succ) :=
  ⟨w.first_face.incident, fun hr => w.first_face.reverse_iff.mp hr rfl⟩

theorem Attachment.new_incidents (h : w.Attachment a b v) :
    w.Incident (orientSide v.frame b v) a ∧ w.Incident (orientSide v.frame a v).swap b := by
  have hf := h.oriented.incident
  by_cases he : Even v.frame
  · simp only [orientSide, he, ite_true] at hf ⊢
    exact ⟨hf.cycle, hf.cycle.cycle⟩
  · simp only [orientSide, he, ite_false] at hf ⊢
    exact ⟨hf.cycle.cycle, hf.cycle⟩

theorem Incident.boundary_of_last (h : w.Incident s o)
    (hr : max s.1.rank s.2.rank + 1 = Fintype.card (WordIndex n k)) : w.BoundarySide s o := by
  refine ⟨h, ?_⟩
  rintro ⟨q, hq⟩
  rw [card] at hr
  rcases (w.incident_both_iff s o q).mp ⟨h, hq⟩ with hj | hj
  · exact o.rank_lt.ne (hj.1.rank_eq.symm.trans hr)
  · rw [max_comm] at hr
    exact q.rank_lt.ne (hj.1.rank_eq.symm.trans hr)

theorem terminal_incidence (w : GroupWord p n k) :
    w.BoundarySide (w.secondIndex (Fin.last k), w.firstIndex (Fin.last k))
      (w.switchMoving w.lastGroup (w.group w.lastGroup).lastIdx.castSucc) := by
  refine Incident.boundary_of_last ?_ w.terminal_side.rank_eq
  have hi := (Attachment.moving (w := w) w.lastGroup (w.group w.lastGroup).lastIdx).new_incidents.2
  rw [← w.lastGroup_succ, (w.row_exchange w.lastGroup).1, (w.row_exchange w.lastGroup).2,
    ← (w.group w.lastGroup).lastIdx_succ, w.switchMoving_succ]
  rw [frame, orientSide] at hi
  split at hi <;> simp_all only [ite_true, ite_false, Prod.swap_prod_mk]

end GroupWord
end DelaunayDirect.StripConstruction
