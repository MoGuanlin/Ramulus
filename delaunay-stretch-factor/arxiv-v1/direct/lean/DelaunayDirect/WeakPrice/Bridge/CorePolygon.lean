module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.Polygon
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.CoreModel

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

open Geometry

variable {b n : ℕ} (C : Core b n)

def faceLabels (i : Fin n) : Finset (Vertex n) :=
  {C.held i, C.moving i, .inr i}

theorem held_ne_fresh (i : Fin n) : C.held i ≠ .inr i :=
  C.fresh_ne le_rfl _

theorem moving_ne_fresh (i : Fin n) : C.moving i ≠ .inr i :=
  C.fresh_ne le_rfl _

theorem faceSides_faceLabels (i : Fin n) :
    faceSides (C.faceLabels i) = {C.activeEdge i.castSucc, C.activeEdge i.succ, C.unitEdge i} := by
  rw [activeEdge_castSucc, activeEdge_succ]
  exact faceSides_triple (C.held_ne_moving i) (C.held_ne_fresh i) (C.moving_ne_fresh i)

theorem mem_faceSides_faceLabels (e : Sym2 (Vertex n)) (i : Fin n) :
    e ∈ faceSides (C.faceLabels i) ↔ C.Incident e i := by
  rw [faceSides_faceLabels, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  rfl

theorem faceLabels_injective : Function.Injective C.faceLabels := by
  intro i j hij
  apply (C.unitEdge_incident i j).mp
  rw [← mem_faceSides_faceLabels, ← hij, mem_faceSides_faceLabels]
  exact Or.inr (Or.inr rfl)

def prefixFaces (k : Fin (n + 1)) : Finset (Finset (Vertex n)) :=
  (Finset.univ.filter fun i : Fin n => i.succ ≤ k).image C.faceLabels

theorem prefixFaces_zero : C.prefixFaces 0 = ∅ := by
  simp [prefixFaces, fun i : Fin n => i.succ_pos.not_ge]

theorem prefixFaces_succ (i : Fin n) :
    C.prefixFaces i.succ = insert (C.faceLabels i) (C.prefixFaces i.castSucc) := by
  unfold prefixFaces
  rw [← Finset.image_insert]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff]
  exact le_iff_eq_or_lt

theorem prefixFaces_last :
    C.prefixFaces (Fin.last n) = Finset.univ.image C.faceLabels := by
  simp [prefixFaces, Fin.le_last]

theorem fresh_notMem_prefix {P : Polygon (Vertex n)} {i : Fin n}
    (hP : P.faces = C.prefixFaces i.castSucc) : Sum.inr i ∉ P.vertices := by
  intro h
  obtain ⟨f, hf, ht⟩ := Polygon.mem_vertices.mp h
  rw [hP, prefixFaces] at hf
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
  have hji := (Finset.mem_filter.mp hj).2
  have hle := j.castSucc_le_succ.trans hji
  simp only [faceLabels, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at ht
  rcases ht with h | h | h
  · exact C.fresh_ne hle _ h.symm
  · exact C.fresh_ne hle _ h.symm
  · exact (Fin.succ_le_castSucc_iff.mp hji).ne h.symm

theorem exists_polygonPrefix (k : Fin (n + 1)) (hk : 0 < k) :
    ∃ P : Polygon (Vertex n), P.faces = C.prefixFaces k ∧ C.activeEdge k ∈ P.boundary := by
  induction k using Fin.induction with
  | zero => exact (lt_irrefl _ hk).elim
  | succ i ih =>
    rw [prefixFaces_succ, activeEdge_succ]
    by_cases h : i.castSucc = 0
    · rw [h, prefixFaces_zero]
      refine ⟨Polygon.triangle (C.held_ne_moving i) (C.held_ne_fresh i)
        (C.moving_ne_fresh i), rfl, ?_⟩
      rw [Polygon.boundary_triangle]
      simp
    obtain ⟨P, hP, he⟩ := ih (Fin.pos_iff_ne_zero.mpr h)
    rw [activeEdge_castSucc] at he
    refine ⟨P.attach he (C.fresh_notMem_prefix hP), ?_, ?_⟩
    · rw [Polygon.faces_attach, hP]
      rfl
    · rw [Polygon.boundary_attach]
      exact Finset.mem_insert_self ..

variable (hn : 0 < n)

def polygon : Polygon (Vertex n) where
  faces := Finset.univ.image C.faceLabels
  built := by
    obtain ⟨P, hP, _⟩ := C.exists_polygonPrefix (Fin.last n) hn
    rw [← C.prefixFaces_last, ← hP]
    exact P.built

theorem polygon_faces : (C.polygon hn).faces = Finset.univ.image C.faceLabels := rfl

theorem mem_polygon_faces_iff (f : Finset (Vertex n)) :
    f ∈ (C.polygon hn).faces ↔ ∃ i, C.faceLabels i = f := by
  simp [polygon_faces]

theorem faceLabels_mem_polygon_faces (i : Fin n) : C.faceLabels i ∈ (C.polygon hn).faces :=
  (C.mem_polygon_faces_iff hn _).mpr ⟨i, rfl⟩

theorem card_polygon_faces : (C.polygon hn).faces.card = n := by
  rw [polygon_faces, Finset.card_image_of_injective _ C.faceLabels_injective,
    Finset.card_univ, Fintype.card_fin]

theorem polygon_vertices : (C.polygon hn).vertices = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [← Polygon.card_faces_add_two, card_polygon_faces, card_vertex, add_comm]

def polygonVertex : Vertex n ≃ (C.polygon hn).vertices where
  toFun v := ⟨v, by rw [polygon_vertices]; exact Finset.mem_univ _⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem polygonVertex_val (v : Vertex n) : (C.polygonVertex hn v).val = v := rfl

theorem mem_polygon_edges_iff (e : Sym2 (Vertex n)) :
    e ∈ (C.polygon hn).edges ↔ e ∈ C.graph.edgeSet := by
  rw [Polygon.edges, polygon_faces, Finset.image_biUnion, Finset.mem_biUnion, C.edgeSet]
  simp only [Finset.mem_univ, true_and, mem_faceSides_faceLabels]
  constructor
  · rintro ⟨i, h | h | h⟩
    · exact Or.inl ⟨i.castSucc, h.symm⟩
    · exact Or.inl ⟨i.succ, h.symm⟩
    · exact Or.inr ⟨i, h.symm⟩
  · rintro (⟨k, rfl⟩ | ⟨i, rfl⟩)
    · cases k using Fin.cases with
      | zero => exact ⟨⟨0, hn⟩, Or.inl rfl⟩
      | succ i => exact ⟨i, Or.inr (Or.inl rfl)⟩
    · exact ⟨i, Or.inr (Or.inr rfl)⟩

theorem polygon_edges : ((C.polygon hn).edges : Set (Sym2 (Vertex n))) = C.graph.edgeSet :=
  Set.ext (C.mem_polygon_edges_iff hn)

theorem mem_polygon_boundary_iff (e : Sym2 (Vertex n)) :
    e ∈ (C.polygon hn).boundary ↔ ∃! i, C.Incident e i := by
  rw [Polygon.mem_boundary, Polygon.incident, polygon_faces, Finset.filter_image,
    Finset.card_image_of_injective _ C.faceLabels_injective, Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_faceSides_faceLabels]

theorem unitEdge_mem_polygon_boundary (i : Fin n) :
    C.unitEdge i ∈ (C.polygon hn).boundary :=
  (C.mem_polygon_boundary_iff hn _).mpr (C.unitEdge_exposed i)

theorem activeEdge_mem_polygon_boundary_iff (k : Fin (n + 1)) :
    C.activeEdge k ∈ (C.polygon hn).boundary ↔ k = 0 ∨ k = Fin.last n :=
  (C.mem_polygon_boundary_iff hn _).trans (C.activeEdge_boundary_iff hn k)

theorem polygon_boundary :
    ((C.polygon hn).boundary : Set (Sym2 (Vertex n))) =
      Set.range C.unitEdge ∪ {C.activeEdge 0, C.activeEdge (Fin.last n)} := by
  ext e
  rw [Finset.mem_coe, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro he
    have h := (C.mem_polygon_edges_iff hn e).mp ((C.polygon hn).boundary_subset_edges he)
    rw [C.edgeSet] at h
    rcases h with ⟨k, rfl⟩ | hu
    · exact Or.inr (((C.activeEdge_mem_polygon_boundary_iff hn k).mp he).imp
        (congrArg C.activeEdge) (congrArg C.activeEdge))
    · exact Or.inl hu
  · rintro (⟨i, rfl⟩ | rfl | rfl)
    · exact C.unitEdge_mem_polygon_boundary hn i
    · exact (C.activeEdge_mem_polygon_boundary_iff hn _).mpr (Or.inl rfl)
    · exact (C.activeEdge_mem_polygon_boundary_iff hn _).mpr (Or.inr rfl)

theorem activeEdge_mem_polygon_hinges_iff (k : Fin (n + 1)) :
    C.activeEdge k ∈ (C.polygon hn).hinges ↔ 0 < k ∧ k < Fin.last n := by
  have he := (C.mem_polygon_edges_iff hn (C.activeEdge k)).mpr (C.adj_active k)
  rw [Polygon.edges_eq_boundary_union_hinges, Finset.mem_union] at he
  rw [Fin.pos_iff_ne_zero, Fin.lt_last_iff_ne_last, ← not_or,
    ← C.activeEdge_mem_polygon_boundary_iff hn]
  exact ⟨fun hh hb => Finset.disjoint_left.mp (C.polygon hn).disjoint_boundary_hinges hb hh,
    he.resolve_left⟩

theorem polygon_hinges :
    ((C.polygon hn).hinges : Set (Sym2 (Vertex n))) = C.activeEdge '' Set.Ioo 0 (Fin.last n) := by
  ext e
  rw [Finset.mem_coe]
  constructor
  · intro he
    have h : e ∈ (C.polygon hn).edges := by
      rw [Polygon.edges_eq_boundary_union_hinges]
      exact Finset.mem_union_right _ he
    rw [mem_polygon_edges_iff, C.edgeSet] at h
    rcases h with ⟨k, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨k, (C.activeEdge_mem_polygon_hinges_iff hn k).mp he, rfl⟩
    · exact (Finset.disjoint_left.mp (C.polygon hn).disjoint_boundary_hinges
        (C.unitEdge_mem_polygon_boundary hn i) he).elim
  · rintro ⟨k, hk, rfl⟩
    exact (C.activeEdge_mem_polygon_hinges_iff hn k).mpr hk

theorem polygon_incident_activeEdge {i j : Fin n} (hij : i.succ = j.castSucc) :
    (C.polygon hn).incident (C.activeEdge i.succ) = {C.faceLabels i, C.faceLabels j} := by
  rw [Polygon.incident, polygon_faces, Finset.filter_image]
  have h : (Finset.univ.filter fun k : Fin n =>
      C.activeEdge i.succ ∈ faceSides (C.faceLabels k)) = {i, j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_faceSides_faceLabels,
      activeEdge_incident, Finset.mem_insert, Finset.mem_singleton]
    rw [(Fin.succ_injective n).eq_iff, hij, (Fin.castSucc_injective n).eq_iff]
    exact or_comm.trans (or_congr eq_comm eq_comm)
  rw [h, Finset.image_insert, Finset.image_singleton]

theorem polygon_hinge_faces {e : Sym2 (Vertex n)} (he : e ∈ (C.polygon hn).hinges) :
    ∃ i j : Fin n, i.succ = j.castSucc ∧ e = C.activeEdge i.succ ∧
      (C.polygon hn).incident e = {C.faceLabels i, C.faceLabels j} := by
  rw [← Finset.mem_coe, polygon_hinges] at he
  obtain ⟨k, hk, rfl⟩ := he
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk.1.ne'
  obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hk.2.ne
  exact ⟨i, j, hj.symm, rfl, C.polygon_incident_activeEdge hn hj.symm⟩

theorem faceLabels_of_incoming {x y : Vertex n} {i : Fin n}
    (h : s(x, y) = C.activeEdge i.castSucc) : C.faceLabels i = {x, y, .inr i} := by
  rw [activeEdge_castSucc] at h
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.insert_comm ..

theorem faceLabels_of_outgoing {x y : Vertex n} {i : Fin n}
    (h : s(x, y) = C.activeEdge i.succ) : C.faceLabels i = {x, y, C.moving i} := by
  rw [activeEdge_succ] at h
  unfold faceLabels
  rw [Finset.pair_comm (C.moving i) (.inr i)]
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.insert_comm ..

theorem polygon_hinge_tips {x y : Vertex n} (he : s(x, y) ∈ (C.polygon hn).hinges) :
    ∃ i j : Fin n, i.succ = j.castSucc ∧ s(x, y) = C.activeEdge i.succ ∧
      (C.polygon hn).incident s(x, y) = {{x, y, C.moving i}, {x, y, .inr j}} := by
  obtain ⟨i, j, hij, hi, h⟩ := C.polygon_hinge_faces hn he
  have hj := hi.trans (congrArg C.activeEdge hij)
  exact ⟨i, j, hij, hi, by rw [h, C.faceLabels_of_outgoing hi, C.faceLabels_of_incoming hj]⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Core
