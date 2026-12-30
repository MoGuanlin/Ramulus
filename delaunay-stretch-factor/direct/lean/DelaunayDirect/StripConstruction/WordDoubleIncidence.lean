import DelaunayDirect.StripConstruction.WordDoubleDisk

noncomputable section
namespace DelaunayDirect.StripConstruction

namespace IndexedFace

variable {V W : Type*} {f : IndexedFace V} {s : V × V} {o : V}

def Cyclic (f : IndexedFace V) (s : V × V) (o : V) : Prop :=
  (s = f.1 ∧ o = f.2) ∨ (s = (f.1.2, f.2) ∧ o = f.1.1) ∨
    (s = (f.2, f.1.1) ∧ o = f.1.2)

theorem traverses_iff_cyclic : Traverses f s ↔ ∃ o, Cyclic f s o := by
  simp [Traverses, Cyclic, exists_or]

theorem cyclic_iff_cyclicSide {n k : ℕ} {e t : WordIndex n k × WordIndex n k}
    {v u : WordIndex n k} : Cyclic (e, v) t u ↔ WordIndex.CyclicSide e v t u := Iff.rfl

theorem Cyclic.cycle (h : Cyclic f s o) : Cyclic f (s.2, o) s.1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)
  · exact .inl ⟨rfl, rfl⟩

theorem cyclic_map_iff (i : V ↪ W) (f : IndexedFace V) (s : W × W) (o : W) :
    Cyclic (map i f) s o ↔
      ∃ a b c, Cyclic f (a, b) c ∧ s = (i a, i b) ∧ o = i c := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨f.1.1, f.1.2, f.2, .inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨f.1.2, f.2, f.1.1, .inr (.inl ⟨rfl, rfl⟩), rfl, rfl⟩
    · exact ⟨f.2, f.1.1, f.1.2, .inr (.inr ⟨rfl, rfl⟩), rfl, rfl⟩
  · rintro ⟨a, b, c, h, rfl, rfl⟩
    simpa only [map_apply, Cyclic, Prod.ext_iff, i.injective.eq_iff] using h

theorem cyclic_mapRev_iff (i : V ↪ W) (f : IndexedFace V) (s : W × W) (o : W) :
    Cyclic (mapRev i f) s o ↔
      ∃ a b c, Cyclic f (a, b) c ∧ s = (i b, i a) ∧ o = i c := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨f.1.1, f.1.2, f.2, .inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨f.2, f.1.1, f.1.2, .inr (.inr ⟨rfl, rfl⟩), rfl, rfl⟩
    · exact ⟨f.1.2, f.2, f.1.1, .inr (.inl ⟨rfl, rfl⟩), rfl, rfl⟩
  · rintro ⟨a, b, c, h, rfl, rfl⟩
    simp only [mapRev_apply, Cyclic, Prod.ext_iff, i.injective.eq_iff] at h ⊢
    tauto

end IndexedFace

namespace GroupWord

open WordIndex IndexedFace

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)
  {a b c u v d : WordIndex n k} {t : WordIndex n k × WordIndex n k}
  {f g : IndexedFace w.indexedHalf.Vertex} {s : w.indexedHalf.Vertex × w.indexedHalf.Vertex}
  {o q : w.indexedHalf.Vertex}

def DoubledIncident (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex)
    (o : w.indexedHalf.Vertex) : Prop :=
  ∃ f ∈ w.doubledFaces, Cyclic f s o

def DoubledHasSide (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex) : Prop :=
  ∃ o, w.DoubledIncident s o

theorem doubledHasSide_iff (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex) :
    w.DoubledHasSide s ↔ ∃ f ∈ w.doubledFaces, Traverses f s := by
  constructor
  · rintro ⟨o, f, hf, ht⟩
    exact ⟨f, hf, traverses_iff_cyclic.mpr ⟨o, ht⟩⟩
  · rintro ⟨f, hf, ht⟩
    obtain ⟨o, ho⟩ := traverses_iff_cyclic.mp ht
    exact ⟨o, f, hf, ho⟩

theorem doubledFace_cases (hf : f ∈ w.doubledFaces) (ht : Cyclic f s o) :
    ∃ e x a b c, w.HalfFace e x ∧ CyclicSide e x (a, b) c ∧
      ((f = IndexedFace.map w.indexedHalf.right (e, x) ∧
        s = (w.indexedHalf.right a, w.indexedHalf.right b) ∧ o = w.indexedHalf.right c) ∨
       (f = mapRev w.indexedHalf.left (e, x) ∧
        s = (w.indexedHalf.left b, w.indexedHalf.left a) ∧ o = w.indexedHalf.left c)) := by
  rcases hf with ⟨⟨e, x⟩, h, rfl⟩ | ⟨⟨e, x⟩, h, rfl⟩
  · obtain ⟨a, b, c, hc, hs, ho⟩ := (cyclic_map_iff _ _ _ _).mp ht
    exact ⟨e, x, a, b, c, h, cyclic_iff_cyclicSide.mp hc, .inl ⟨rfl, hs, ho⟩⟩
  · obtain ⟨a, b, c, hc, hs, ho⟩ := (cyclic_mapRev_iff _ _ _ _).mp ht
    exact ⟨e, x, a, b, c, h, cyclic_iff_cyclicSide.mp hc, .inr ⟨rfl, hs, ho⟩⟩

variable {w}

theorem Incident.right (h : w.Incident t c) :
    w.DoubledIncident (w.indexedHalf.right t.1, w.indexedHalf.right t.2)
      (w.indexedHalf.right c) := by
  obtain ⟨e, x, hf, ht⟩ := h
  exact ⟨_, .inl ⟨(e, x), hf, rfl⟩, (cyclic_map_iff _ _ _ _).mpr ⟨t.1, t.2, c, ht, rfl, rfl⟩⟩

theorem Incident.left (h : w.Incident t c) :
    w.DoubledIncident (w.indexedHalf.left t.2, w.indexedHalf.left t.1)
      (w.indexedHalf.left c) := by
  obtain ⟨e, x, hf, ht⟩ := h
  exact ⟨_, .inr ⟨(e, x), hf, rfl⟩, (cyclic_mapRev_iff _ _ _ _).mpr ⟨t.1, t.2, c, ht, rfl, rfl⟩⟩

theorem doubledIncident_iff (w : GroupWord p n k)
    (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex) (o : w.indexedHalf.Vertex) :
    w.DoubledIncident s o ↔
      (∃ a b c, w.Incident (a, b) c ∧ s = (w.indexedHalf.right a, w.indexedHalf.right b) ∧
        o = w.indexedHalf.right c) ∨
      (∃ a b c, w.Incident (a, b) c ∧ s = (w.indexedHalf.left b, w.indexedHalf.left a) ∧
        o = w.indexedHalf.left c) := by
  constructor
  · rintro ⟨f, hf, ht⟩
    obtain ⟨e, x, a, b, c, h, hc, ⟨_, hs⟩ | ⟨_, hs⟩⟩ := w.doubledFace_cases hf ht
    · exact .inl ⟨a, b, c, ⟨e, x, h, hc⟩, hs⟩
    · exact .inr ⟨a, b, c, ⟨e, x, h, hc⟩, hs⟩
  · rintro (⟨a, b, c, h, rfl, rfl⟩ | ⟨a, b, c, h, rfl, rfl⟩)
    · exact h.right
    · exact h.left

theorem Incident.seam_of_right_eq_left (h : w.Incident (a, b) c)
    (he : (w.indexedHalf.right a, w.indexedHalf.right b) =
      (w.indexedHalf.left u, w.indexedHalf.left v)) :
    (a, b) = (.fan 0, .base) ∧ (u, v) = (.fan 0, .base) := by
  obtain ⟨rfl, hu⟩ := (w.indexedHalf.left_eq_right_iff u a).mp (congrArg Prod.fst he.symm)
  obtain ⟨rfl, hv⟩ := (w.indexedHalf.left_eq_right_iff v b).mp (congrArg Prod.snd he.symm)
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (h.adj.ne rfl).elim
  · exact ⟨rfl, rfl⟩
  · exact (w.seam_incidence.2 ⟨_, h⟩).elim
  · exact (h.adj.ne rfl).elim

theorem Incident.right_ne_left (h : w.Incident (a, b) c) (h' : w.Incident (u, v) d) :
    (w.indexedHalf.right a, w.indexedHalf.right b) ≠
      (w.indexedHalf.left v, w.indexedHalf.left u) := by
  intro he
  obtain ⟨_, hvu⟩ := h.seam_of_right_eq_left he
  cases hvu
  exact w.seam_incidence.2 ⟨_, h'⟩

variable (w)

theorem doubled_seam_incidence :
    w.DoubledIncident (w.indexedHalf.right (.fan 0), w.indexedHalf.right .base)
      (w.indexedHalf.right (.fan w.firstFan.succ)) ∧
    w.DoubledIncident (w.indexedHalf.right .base, w.indexedHalf.right (.fan 0))
      (w.indexedHalf.left (.fan w.firstFan.succ)) := by
  refine ⟨w.seam_incidence.1.right, ?_⟩
  rw [← (w.indexedHalf.left_eq_right_iff .base .base).mpr ⟨rfl, .inr rfl⟩,
    ← (w.indexedHalf.left_eq_right_iff (.fan 0) (.fan 0)).mpr ⟨rfl, .inl rfl⟩]
  exact w.seam_incidence.1.left

theorem doubledFace_side_unique (hf : f ∈ w.doubledFaces) (ht : Cyclic f s o)
    (hg : g ∈ w.doubledFaces) (hs : Cyclic g s q) : f = g ∧ o = q := by
  obtain ⟨e, x, a, b, c, hx, hc, h₁⟩ := w.doubledFace_cases hf ht
  obtain ⟨r, y, u, v, d, hy, hd, h₂⟩ := w.doubledFace_cases hg hs
  have ha : w.Incident (a, b) c := ⟨e, x, hx, hc⟩
  have hu : w.Incident (u, v) d := ⟨r, y, hy, hd⟩
  rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, he, rfl⟩ | ⟨rfl, he, rfl⟩
  · simp only [Prod.mk.injEq, w.indexedHalf.right.injective.eq_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl, rfl⟩ := hx.side_unique hc hy hd
    exact ⟨rfl, rfl⟩
  · exact (ha.right_ne_left hu he).elim
  · exact (hu.right_ne_left ha he.symm).elim
  · simp only [Prod.mk.injEq, w.indexedHalf.left.injective.eq_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl, rfl⟩ := hx.side_unique hc hy hd
    exact ⟨rfl, rfl⟩

variable {w}

theorem DoubledIncident.unique (h : w.DoubledIncident s o) (h' : w.DoubledIncident s q) :
    o = q := by
  obtain ⟨_, hf, ht⟩ := h
  obtain ⟨_, hg, hs⟩ := h'
  exact (w.doubledFace_side_unique hf ht hg hs).2

theorem DoubledHasSide.existsUnique (h : w.DoubledHasSide s) :
    ∃! o, w.DoubledIncident s o := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o, ho, fun _ hq => hq.unique ho⟩

theorem DoubledHasSide.existsUnique_face (h : w.DoubledHasSide s) :
    ∃! f, f ∈ w.doubledFaces ∧ Traverses f s := by
  obtain ⟨o, f, hf, ht⟩ := h
  refine ⟨f, ⟨hf, traverses_iff_cyclic.mpr ⟨o, ht⟩⟩, ?_⟩
  rintro g ⟨hg, hs⟩
  obtain ⟨q, hq⟩ := traverses_iff_cyclic.mp hs
  exact (w.doubledFace_side_unique hg hq hf ht).1

theorem DoubledIncident.cycle (h : w.DoubledIncident s o) :
    w.DoubledIncident (s.2, o) s.1 := by
  obtain ⟨f, hf, ht⟩ := h
  exact ⟨f, hf, ht.cycle⟩

theorem DoubledIncident.positive (h : w.DoubledIncident s o) :
    PositiveFace (w.indexedHalf.doubledPoint s.1) (w.indexedHalf.doubledPoint s.2)
      (w.indexedHalf.doubledPoint o) := by
  rcases (w.doubledIncident_iff s o).mp h with
    ⟨a, b, c, ha, rfl, rfl⟩ | ⟨a, b, c, ha, rfl, rfl⟩
  · exact ha.positive
  · simp only [IndexedHalf.doubledPoint_left]
    exact ha.positive.cycle.reflect_reverse

theorem doubledFaces_positive (w : GroupWord p n k) {f : IndexedFace w.indexedHalf.Vertex}
    (hf : f ∈ w.doubledFaces) :
    PositiveFace (w.indexedHalf.doubledPoint f.1.1) (w.indexedHalf.doubledPoint f.1.2)
      (w.indexedHalf.doubledPoint f.2) :=
  (show w.DoubledIncident f.1 f.2 from ⟨f, hf, .inl ⟨rfl, rfl⟩⟩).positive

theorem DoubledIncident.adj (h : w.DoubledIncident s o) :
    w.indexedHalf.doubled.Adj s.1 s.2 := by
  rcases (w.doubledIncident_iff s o).mp h with
    ⟨a, b, c, ha, rfl, rfl⟩ | ⟨a, b, c, ha, rfl, rfl⟩
  · exact w.indexedHalf.rightHom.map_adj ha.adj
  · exact w.indexedHalf.leftHom.map_adj ha.adj.symm

variable (w)

theorem doubled_adj_iff_side (x y : w.indexedHalf.Vertex) :
    w.indexedHalf.doubled.Adj x y ↔ w.DoubledHasSide (x, y) ∨ w.DoubledHasSide (y, x) := by
  constructor
  · intro h
    rcases (w.indexedHalf.doubled_adj x y).mp h with
      ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
    · rcases (w.halfGraph_adj_iff_side a b).mp hab with ⟨_, ht⟩ | ⟨_, ht⟩
      · exact .inl ⟨_, ht.right⟩
      · exact .inr ⟨_, ht.right⟩
    · rcases (w.halfGraph_adj_iff_side a b).mp hab with ⟨_, ht⟩ | ⟨_, ht⟩
      · exact .inr ⟨_, ht.left⟩
      · exact .inl ⟨_, ht.left⟩
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h.adj
    · exact h.adj.symm

theorem doubled_adj_iff_traverses (x y : w.indexedHalf.Vertex) :
    w.indexedHalf.doubled.Adj x y ↔
      ∃ f ∈ w.doubledFaces, Traverses f (x, y) ∨ Traverses f (y, x) := by
  simp only [w.doubled_adj_iff_side, w.doubledHasSide_iff, and_or_left, exists_or]

end GroupWord
end DelaunayDirect.StripConstruction
