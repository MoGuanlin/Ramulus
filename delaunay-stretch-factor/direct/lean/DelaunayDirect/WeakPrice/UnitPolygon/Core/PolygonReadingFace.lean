module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonTests
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonReadingSegment

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EdgeReading EuclideanGeometry Geometry Real Set

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {F G : P.faces}
  {x y : P.vertices → ℝ} {u v w p q : P.vertices} {e : Sym2 ι}
  {X : P.vertices → Point} {h : P.vertices → ℝ} {f : Profile} {U : ℝ}

structure SideMark (F : P.faces) (x : P.vertices → ℝ) where
  a : P.vertices
  b : P.vertices
  tip : P.vertices
  face : F.val = {a.val, b.val, tip.val}
  mem : x ∈ P.simplex {a.val, b.val}

namespace SideMark

def edge (M : SideMark F x) : Sym2 ι := s(M.a.val, M.b.val)

theorem face_mem (M : SideMark F x) : {M.a.val, M.b.val, M.tip.val} ∈ P.faces :=
  M.face ▸ F.property

theorem adj (M : SideMark F x) : P.edgeGraph.Adj M.a M.b :=
  (edges_of_face M.face_mem).1

theorem endpoints_ne (M : SideMark F x) (hX : P.Nondegenerate X) : X M.a ≠ X M.b :=
  dist_pos.mp (hX.edge_pos M.adj)

theorem edge_mem (M : SideMark F x) : M.edge ∈ faceSides F.val := by
  have hab := (Finset.card_triple_eq_three_iff.mp (card_face M.face_mem)).1
  rw [edge, mk_mem_faceSides, M.face]
  exact ⟨hab, by simp, by simp⟩

theorem mem_edge (M : SideMark F x) : x ∈ P.simplex M.edge.toFinset := by
  rw [edge, Sym2.toFinset_mk_eq]
  exact M.mem

theorem exists_of_side (he : e ∈ faceSides F.val) (hx : x ∈ P.simplex e.toFinset) :
    ∃ M : SideMark F x, M.edge = e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, hF⟩ := exists_tip_of_side F.property he
  obtain ⟨ha, hb, hc⟩ := vertices_of_face (P := P) (hF ▸ F.property)
  rw [Sym2.toFinset_mk_eq] at hx
  exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, hF, hx⟩, rfl⟩

theorem exists_at_hinge (d : P.dual.Dart) (hx : x ∈ closedHinge d) :
    ∃ (M : SideMark d.fst x) (N : SideMark d.snd x),
      M.edge = (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val ∧ M.edge = N.edge := by
  have hs := mem_dualEdge_iff (P := P) ⟨d.edge, d.edge_mem⟩
  obtain ⟨M, hm⟩ := exists_of_side ((hs d.fst).mp (Sym2.mem_mk_left ..)) hx
  obtain ⟨N, hn⟩ := exists_of_side ((hs d.snd).mp (Sym2.mem_mk_right ..)) hx
  exact ⟨M, N, hm, hm.trans hn.symm⟩

theorem exists_at_vertex_ne (hx : x = P.vertex p) (hF : x ∈ P.simplex F.val) (e : Sym2 ι) :
    ∃ M : SideMark F x, M.edge ≠ e := by
  subst x
  have hp := vertex_mem_simplex.mp hF
  have hc : (F.val.erase p.val).card = 2 := by
    rw [Finset.card_erase_of_mem hp, card_face F.property]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hc
  have ht : F.val = {p.val, a, b} := by rw [← he, Finset.insert_erase hp]
  obtain ⟨_, ha, hb⟩ := vertices_of_face (P := P) (ht ▸ F.property)
  by_cases h : s(p.val, a) = e
  · refine ⟨⟨p, ⟨b, hb⟩, ⟨a, ha⟩, ?_, by simp⟩, fun h' => hab ?_⟩
    · exact ht.trans (congrArg (insert p.val) (Finset.pair_comm a b))
    · exact Sym2.congr_right.mp (h.trans h'.symm)
  · exact ⟨⟨p, ⟨a, ha⟩, ⟨b, hb⟩, ht, by simp⟩, h⟩

private theorem eq_or_swap (M : SideMark F x) (he : M.edge = s(u.val, v.val)) :
    u = M.a ∧ v = M.b ∨ u = M.b ∧ v = M.a := by
  simpa only [edge, Sym2.eq_iff, Subtype.val_inj] using he.symm

theorem face_of_edge_eq (M : SideMark F x) (he : M.edge = s(u.val, v.val)) :
    F.val = {u.val, v.val, M.tip.val} := by
  rcases M.eq_or_swap he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact M.face
  · rw [Finset.insert_comm]
    exact M.face

theorem develop_wbtw (M : SideMark F x) (X : P.vertices → Point)
    (he : M.edge = s(u.val, v.val)) : Wbtw ℝ (X u) (P.develop X x) (X v) := by
  rw [← mem_segment_iff_wbtw, ← develop_image_pair, ← Sym2.toFinset_mk_eq, ← he]
  exact ⟨x, M.mem_edge, rfl⟩

theorem exists_common_triple (M : SideMark F x) (N : SideMark F y) (hne : M.edge ≠ N.edge) :
    ∃ u v w : P.vertices, F.val = {u.val, v.val, w.val} ∧
      M.edge = s(u.val, v.val) ∧ N.edge = s(u.val, w.val) := by
  obtain ⟨hab, hac, hbc⟩ := Finset.card_triple_eq_three_iff.mp (card_face M.face_mem)
  have hn := N.edge_mem
  rw [M.face, faceSides_triple hab hac hbc, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hn
  rcases hn with he | he | he
  · exact (hne he.symm).elim
  · exact ⟨M.a, M.b, M.tip, M.face, rfl, he⟩
  · exact ⟨M.b, M.a, M.tip, M.face_of_edge_eq Sym2.eq_swap, Sym2.eq_swap, he⟩

def entry (M : SideMark F x) (X : P.vertices → Point) (h : P.vertices → ℝ) (f : Profile) : ℝ :=
  onSide f (X M.a) (X M.b) (P.develop X x) (h M.a) (h M.b) (∠ (X M.a) (X M.tip) (X M.b))

def exit (M : SideMark F x) (X : P.vertices → Point) (h : P.vertices → ℝ) (f : Profile) : ℝ :=
  onSide f (X M.a) (X M.b) (P.develop X x) (h M.a) (h M.b) (π - ∠ (X M.a) (X M.tip) (X M.b))

theorem exit_angle_mem (M : SideMark F x) (hX : P.Nondegenerate X) :
    π - ∠ (X M.a) (X M.tip) (X M.b) ∈ Ioo 0 π := by
  have ha := hX.angle_mem M.face_mem
  exact ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩

theorem readings_eq (M : SideMark F x) (hX : P.Nondegenerate X) (hh : EdgeAdmissible X h)
    (hf : IsReading f) (hF : F.val = {u.val, v.val, w.val}) (he : M.edge = s(u.val, v.val)) :
    M.entry X h f = onSide f (X u) (X v) (P.develop X x) (h u) (h v) (∠ (X u) (X w) (X v)) ∧
    M.exit X h f = onSide f (X u) (X v) (P.develop X x) (h u) (h v) (π - ∠ (X u) (X w) (X v)) := by
  have hw : w = M.tip := Subtype.ext (tip_eq_of_face_eq (P := P) (hF ▸ F.property)
    (hF.symm.trans (M.face_of_edge_eq he)))
  subst w
  rcases M.eq_or_swap he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [angle_comm (X M.b) (X M.tip) (X M.a)]
    have hswap {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :=
      hf.onSide_swap (M.endpoints_ne hX) (hh M.adj) (M.develop_wbtw X rfl) hθ
    exact ⟨hswap (hX.angle_mem M.face_mem), hswap (M.exit_angle_mem hX)⟩

theorem readings_vertex (M : SideMark F x) (hX : P.Nondegenerate X) (hh : EdgeAdmissible X h)
    (hf : IsReading f) (hx : x = P.vertex p) :
    M.entry X h f = h p ∧ M.exit X h f = h p := by
  subst x
  have hp := vertex_mem_simplex.mp M.mem
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.val_inj] at hp
  have hr (θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
      onSide f (X M.a) (X M.b) (P.develop X (P.vertex p)) (h M.a) (h M.b) θ = h p := by
    rw [develop_vertex]
    rcases hp with ha | hb
    · rw [congrArg X ha, congrArg h ha]
      exact hf.onSide_left (M.endpoints_ne hX) (hh M.adj) hθ
    · rw [congrArg X hb, congrArg h hb]
      exact hf.onSide_right (M.endpoints_ne hX) (hh M.adj) hθ
  exact ⟨hr _ (hX.angle_mem M.face_mem), hr _ (M.exit_angle_mem hX)⟩

theorem exit_sub_entry_le (M : SideMark F x) (N : SideMark F y) (hX : P.Nondegenerate X)
    (hh : EdgeAdmissible X h) (hf : IsReading f) (hc : SideComparison f U)
    (hne : M.edge ≠ N.edge) :
    N.exit X h f - M.entry X h f ≤ U * dist (P.develop X x) (P.develop X y) := by
  obtain ⟨u, v, w, hF, hm, hn⟩ := M.exists_common_triple N hne
  have ht : {u.val, v.val, w.val} ∈ P.faces := hF ▸ F.property
  have hF' : F.val = {u.val, w.val, v.val} := by rwa [Finset.pair_comm w.val v.val]
  rw [(M.readings_eq hX hh hf hF hm).1, (N.readings_eq hX hh hf hF' hn).2]
  obtain ⟨huv, huw, hvw⟩ := hh.on_face ht
  exact hc (nondegenerate_iff.mp hX u v w ht) huv huw hvw
    (M.develop_wbtw X hm) (N.develop_wbtw X hn)

theorem exit_sub_label_le (N : SideMark F y) (hX : P.Nondegenerate X)
    (hh : EdgeAdmissible X h) (hf : IsReading f) (hc : SideComparison f U)
    (hp : P.vertex p ∈ P.simplex F.val) :
    N.exit X h f - h p ≤ U * dist (X p) (P.develop X y) := by
  obtain ⟨M, hne⟩ := exists_at_vertex_ne rfl hp N.edge
  have hl := M.exit_sub_entry_le N hX hh hf hc hne
  rwa [(M.readings_vertex hX hh hf rfl).1, develop_vertex] at hl

theorem label_sub_entry_le (M : SideMark F x) (hX : P.Nondegenerate X)
    (hh : EdgeAdmissible X h) (hf : IsReading f) (hc : SideComparison f U)
    (hp : P.vertex p ∈ P.simplex F.val) :
    h p - M.entry X h f ≤ U * dist (P.develop X x) (X p) := by
  obtain ⟨N, hne⟩ := exists_at_vertex_ne rfl hp M.edge
  have hl := M.exit_sub_entry_le N hX hh hf hc hne.symm
  rwa [(N.readings_vertex hX hh hf rfl).2, develop_vertex] at hl

theorem entry_le_exit (M : SideMark F x) (N : SideMark G x) (hX : P.LegalPlacement X)
    (hh : EdgeAdmissible X h) (hf : IsReading f) (hne : F ≠ G) (he : M.edge = N.edge) :
    N.entry X h f ≤ M.exit X h f := by
  have hG := N.face_of_edge_eq (u := M.a) (v := M.b) he.symm
  have hg : {M.a.val, M.b.val, N.tip.val} ∈ P.faces := hG ▸ G.property
  have ht : M.tip ≠ N.tip := by
    intro htip
    exact hne (Subtype.ext (by rw [M.face, hG, htip]))
  rw [(N.readings_eq hX.nondegenerate hh hf hG he.symm).1]
  exact hf.onSide_mono (M.endpoints_ne hX.nondegenerate) (hh M.adj) (M.develop_wbtw X rfl)
    (hX.nondegenerate.angle_mem hg) (M.exit_angle_mem hX.nondegenerate)
    (hX.entry_le_exit M.face_mem hg ht)

end SideMark

theorem EdgeAdmissible.sub_le_of_mem_face (hh : EdgeAdmissible X h) (hX : P.Nondegenerate X)
    (hf : IsReading f) (hc : SideComparison f U)
    (hp : P.vertex p ∈ P.simplex F.val) (hq : P.vertex q ∈ P.simplex F.val) :
    h q - h p ≤ U * dist (X p) (X q) := by
  obtain ⟨M, _⟩ := SideMark.exists_at_vertex_ne rfl hp s(p.val, q.val)
  have hl := M.label_sub_entry_le hX hh hf hc hq
  rwa [(M.readings_vertex hX hh hf rfl).1, develop_vertex] at hl

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
