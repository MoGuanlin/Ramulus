module

public import DelaunayDirect.Geometry.RationalEdges

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Geometry

inductive EarConstruction {ι : Type*} [DecidableEq ι] : Finset (Finset ι) → Prop
  | triangle {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      EarConstruction {{a, b, c}}
  | attach {F : Finset (Finset ι)} {a b c : ι} (hF : EarConstruction F)
      (hab : (F.filter fun f => s(a, b) ∈ faceSides f).card = 1)
      (hc : c ∉ F.biUnion id) : EarConstruction (insert {a, b, c} F)

@[ext] structure Polygon (ι : Type*) [DecidableEq ι] where
  faces : Finset (Finset ι)
  built : EarConstruction faces

namespace Polygon

variable {ι : Type*} [DecidableEq ι] {a b c x : ι} {e : Sym2 ι} {f : Finset ι}

def vertices (P : Polygon ι) : Finset ι := P.faces.biUnion id

def edges (P : Polygon ι) : Finset (Sym2 ι) := P.faces.biUnion faceSides

def incident (P : Polygon ι) (e : Sym2 ι) : Finset (Finset ι) :=
  P.faces.filter fun f => e ∈ faceSides f

def boundary (P : Polygon ι) : Finset (Sym2 ι) :=
  P.edges.filter fun e => (P.incident e).card = 1

def hinges (P : Polygon ι) : Finset (Sym2 ι) :=
  P.edges.filter fun e => (P.incident e).card = 2

variable {P : Polygon ι}

theorem mem_vertices : x ∈ P.vertices ↔ ∃ f ∈ P.faces, x ∈ f :=
  Finset.mem_biUnion

theorem mem_incident : f ∈ P.incident e ↔ f ∈ P.faces ∧ e ∈ faceSides f :=
  Finset.mem_filter

theorem mem_edges : e ∈ P.edges ↔ 0 < (P.incident e).card := by
  simp only [edges, Finset.mem_biUnion, Finset.card_pos, Finset.Nonempty, mem_incident]

theorem mem_boundary : e ∈ P.boundary ↔ (P.incident e).card = 1 := by
  rw [boundary, Finset.mem_filter, mem_edges]
  omega

theorem mem_hinges : e ∈ P.hinges ↔ (P.incident e).card = 2 := by
  rw [hinges, Finset.mem_filter, mem_edges]
  omega

theorem boundary_subset_edges (P : Polygon ι) : P.boundary ⊆ P.edges :=
  Finset.filter_subset _ _

theorem edge_vertices (he : s(a, b) ∈ P.edges) :
    a ≠ b ∧ a ∈ P.vertices ∧ b ∈ P.vertices := by
  obtain ⟨f, hf, hs⟩ := Finset.mem_biUnion.mp he
  obtain ⟨hne, ha, hb⟩ := mk_mem_faceSides.mp hs
  exact ⟨hne, mem_vertices.mpr ⟨f, hf, ha⟩, mem_vertices.mpr ⟨f, hf, hb⟩⟩

theorem card_incident_fresh (x : ι) (hc : c ∉ P.vertices) :
    (P.incident s(x, c)).card = 0 := by
  by_contra h
  exact hc (edge_vertices (mem_edges.mpr (Nat.pos_of_ne_zero h))).2.2

def triangle (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Polygon ι :=
  ⟨{{a, b, c}}, .triangle hab hac hbc⟩

def attach (P : Polygon ι) (hab : s(a, b) ∈ P.boundary) (hc : c ∉ P.vertices) : Polygon ι :=
  ⟨insert {a, b, c} P.faces, .attach P.built (mem_boundary.mp hab) hc⟩

@[elab_as_elim] theorem inductionOn {motive : Polygon ι → Prop} (P : Polygon ι)
    (base : ∀ {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      motive (triangle hab hac hbc))
    (step : ∀ (Q : Polygon ι) {a b c : ι} (hab : s(a, b) ∈ Q.boundary) (hc : c ∉ Q.vertices),
      motive Q → motive (Q.attach hab hc)) : motive P := by
  obtain ⟨F, hF⟩ := P
  induction hF with
  | triangle hab hac hbc => exact base hab hac hbc
  | @attach F a b c hF hab hc ih =>
    exact step ⟨F, hF⟩ (mem_boundary.mpr hab) hc ih

section Triangle

variable (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

@[simp] theorem faces_triangle : (triangle hab hac hbc).faces = {{a, b, c}} := rfl

@[simp] theorem vertices_triangle : (triangle hab hac hbc).vertices = {a, b, c} :=
  Finset.singleton_biUnion

theorem edges_triangle :
    (triangle hab hac hbc).edges = {s(a, b), s(a, c), s(b, c)} := by
  rw [edges, faces_triangle, Finset.singleton_biUnion, faceSides_triple hab hac hbc]

theorem boundary_triangle :
    (triangle hab hac hbc).boundary = {s(a, b), s(a, c), s(b, c)} := by
  rw [← faceSides_triple hab hac hbc]
  ext e
  rw [mem_boundary, incident, faces_triangle, Finset.filter_singleton]
  split <;> simp_all

@[simp] theorem hinges_triangle : (triangle hab hac hbc).hinges = ∅ := by
  ext e
  rw [mem_hinges, incident, faces_triangle, Finset.filter_singleton]
  split <;> simp

end Triangle

section Attach

variable (hab : s(a, b) ∈ P.boundary) (hc : c ∉ P.vertices)

include hab hc in
theorem ear_distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨hne, ha, hb⟩ := edge_vertices (P.boundary_subset_edges hab)
  exact ⟨hne, ne_of_mem_of_not_mem ha hc, ne_of_mem_of_not_mem hb hc⟩

theorem ear_notMem (hc : c ∉ P.vertices) (a b : ι) : {a, b, c} ∉ P.faces :=
  fun h => hc (mem_vertices.mpr ⟨_, h, by simp⟩)

include hab hc in
theorem ear_inter_vertices : {a, b, c} ∩ P.vertices = {a, b} := by
  obtain ⟨_, ha, hb⟩ := edge_vertices (P.boundary_subset_edges hab)
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  grind

@[simp] theorem faces_attach :
    (P.attach hab hc).faces = insert {a, b, c} P.faces := rfl

@[simp] theorem vertices_attach : (P.attach hab hc).vertices = insert c P.vertices := by
  obtain ⟨_, ha, hb⟩ := edge_vertices (P.boundary_subset_edges hab)
  change (insert {a, b, c} P.faces).biUnion id = _
  rw [Finset.biUnion_insert, id_eq]
  change {a, b, c} ∪ P.vertices = _
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem incident_attach (e : Sym2 ι) :
    (P.attach hab hc).incident e =
      if e = s(a, b) ∨ e = s(a, c) ∨ e = s(b, c) then insert {a, b, c} (P.incident e)
      else P.incident e := by
  obtain ⟨hne, hac, hbc⟩ := ear_distinct hab hc
  simp only [incident, faces_attach, Finset.filter_insert, faceSides_triple hne hac hbc,
    Finset.mem_insert, Finset.mem_singleton]

theorem card_incident_attach (e : Sym2 ι) :
    ((P.attach hab hc).incident e).card =
      if e = s(a, b) ∨ e = s(a, c) ∨ e = s(b, c) then (P.incident e).card + 1
      else (P.incident e).card := by
  rw [incident_attach]
  split
  · exact Finset.card_insert_of_notMem fun h => ear_notMem hc a b (mem_incident.mp h).1
  · rfl

theorem edges_attach :
    (P.attach hab hc).edges = insert s(a, c) (insert s(b, c) P.edges) := by
  have h := mem_boundary.mp hab
  ext e
  simp only [Finset.mem_insert, mem_edges, card_incident_attach]
  grind

theorem boundary_attach :
    (P.attach hab hc).boundary = insert s(a, c) (insert s(b, c) (P.boundary.erase s(a, b))) := by
  have h := mem_boundary.mp hab
  have ha := card_incident_fresh a hc
  have hb := card_incident_fresh b hc
  ext e
  simp only [Finset.mem_insert, Finset.mem_erase, mem_boundary, card_incident_attach]
  grind

theorem hinges_attach :
    (P.attach hab hc).hinges = insert s(a, b) P.hinges := by
  have h := mem_boundary.mp hab
  have ha := card_incident_fresh a hc
  have hb := card_incident_fresh b hc
  ext e
  simp only [Finset.mem_insert, mem_hinges, card_incident_attach]
  grind

theorem card_vertices_attach : (P.attach hab hc).vertices.card = P.vertices.card + 1 := by
  rw [vertices_attach, Finset.card_insert_of_notMem hc]

theorem card_faces_attach : (P.attach hab hc).faces.card = P.faces.card + 1 := by
  rw [faces_attach, Finset.card_insert_of_notMem (ear_notMem hc a b)]

theorem card_hinges_attach : (P.attach hab hc).hinges.card = P.hinges.card + 1 := by
  rw [hinges_attach, Finset.card_insert_of_notMem]
  simp [mem_hinges, mem_boundary.mp hab]

end Attach

theorem card_face (hf : f ∈ P.faces) : f.card = 3 := by
  induction P using inductionOn with
  | base hab hac hbc =>
    rw [faces_triangle, Finset.mem_singleton] at hf
    rw [hf, Finset.card_triple_eq_three_iff]
    exact ⟨hab, hac, hbc⟩
  | step Q hab hc ih =>
    rcases Finset.mem_insert.mp hf with rfl | h
    · exact Finset.card_triple_eq_three_iff.mpr (ear_distinct hab hc)
    · exact ih h

theorem on_boundary (hx : x ∈ P.vertices) : ∃ y, s(x, y) ∈ P.boundary := by
  induction P using inductionOn with
  | @base a b c hab hac hbc =>
    simp only [vertices_triangle, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [boundary_triangle]
    rcases hx with rfl | rfl | rfl
    · exact ⟨b, by simp⟩
    · exact ⟨c, by simp⟩
    · exact ⟨a, by rw [Sym2.eq_swap]; simp⟩
  | @step Q a b c hab hc ih =>
    rw [vertices_attach, Finset.mem_insert] at hx
    rw [boundary_attach]
    rcases hx with rfl | hx
    · exact ⟨a, by rw [Sym2.eq_swap]; simp⟩
    obtain ⟨y, hy⟩ := ih hx
    by_cases h : s(x, y) = s(a, b)
    · refine ⟨c, ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact ⟨y, by simp [h, hy]⟩

theorem disjoint_boundary_hinges (P : Polygon ι) : Disjoint P.boundary P.hinges := by
  rw [Finset.disjoint_left]
  intro e hb hh
  simp [mem_hinges, mem_boundary.mp hb] at hh

theorem edges_eq_boundary_union_hinges (P : Polygon ι) : P.edges = P.boundary ∪ P.hinges := by
  induction P using inductionOn with
  | base => simp [edges_triangle, boundary_triangle]
  | step Q hab hc ih =>
    rw [edges_attach, boundary_attach, hinges_attach, ih]
    ext e
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
    grind

theorem incident_boundary (he : e ∈ P.boundary) : ∃! f, f ∈ P.faces ∧ e ∈ faceSides f := by
  simp only [← mem_incident]
  exact Finset.card_eq_one_iff_existsUnique.mp (mem_boundary.mp he)

theorem incident_hinge (he : e ∈ P.hinges) : ∃ f g, f ≠ g ∧ P.incident e = {f, g} :=
  Finset.card_eq_two.mp (mem_hinges.mp he)

theorem card_faces_add_two (P : Polygon ι) : P.faces.card + 2 = P.vertices.card := by
  induction P using inductionOn with
  | base hab hac hbc =>
    rw [faces_triangle, Finset.card_singleton, vertices_triangle,
      Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩]
  | step Q hab hc ih =>
    rw [card_faces_attach, card_vertices_attach]
    omega

theorem card_hinges_add_three (P : Polygon ι) : P.hinges.card + 3 = P.vertices.card := by
  induction P using inductionOn with
  | base hab hac hbc =>
    rw [hinges_triangle, Finset.card_empty, vertices_triangle,
      Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩]
  | step Q hab hc ih =>
    rw [card_hinges_attach, card_vertices_attach]
    omega

theorem three_le_card_vertices (P : Polygon ι) : 3 ≤ P.vertices.card :=
  P.card_hinges_add_three ▸ Nat.le_add_left 3 P.hinges.card

theorem disk_count (P : Polygon ι) : P.faces.card = P.hinges.card + 1 := by
  have hF := P.card_faces_add_two
  have hE := P.card_hinges_add_three
  omega

end Polygon

end DelaunayDirect.WeakPrice.UnitPolygon
