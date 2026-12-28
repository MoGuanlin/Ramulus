module

public import DelaunayDirect.WeakPrice.Bridge.CorePolygon
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.GraphCap

@[expose] public section

namespace DelaunayDirect

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

theorem Geometry.faceSides_map (e : ι ↪ κ) (f : Finset ι) :
    faceSides (f.map e) = (faceSides f).map e.sym2Map := by
  rw [faceSides, Finset.sym2_map, Finset.filter_map, faceSides, Finset.map_inj]
  exact Finset.filter_congr fun _ _ => not_congr (Sym2.isDiag_map e.injective)

namespace WeakPrice.UnitPolygon

open Geometry

private theorem relabel_union (e : ι ↪ κ) (S : Finset (Finset ι)) :
    (S.map (Finset.mapEmbedding e).toEmbedding).biUnion id = (S.biUnion id).map e := by
  rw [Finset.map_eq_image, Finset.image_biUnion, Finset.map_eq_image, Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun f _ => Finset.map_eq_image e f

private theorem relabel_filter (e : ι ↪ κ) (S : Finset (Finset ι)) (p : Sym2 ι) :
    ((S.map (Finset.mapEmbedding e).toEmbedding).filter fun f => e.sym2Map p ∈ faceSides f) =
      (S.filter fun f => p ∈ faceSides f).map (Finset.mapEmbedding e).toEmbedding := by
  rw [Finset.filter_map, Finset.map_inj]
  apply Finset.filter_congr
  intro f _
  change e.sym2Map p ∈ faceSides (f.map e) ↔ _
  rw [faceSides_map, Finset.mem_map']

private theorem relabel_triple (e : ι ↪ κ) (a b c : ι) :
    (Finset.mapEmbedding e).toEmbedding {a, b, c} = {e a, e b, e c} := by
  change ({a, b, c} : Finset ι).map e = _
  simp

theorem EarConstruction.relabel {S : Finset (Finset ι)} (h : EarConstruction S) (e : ι ↪ κ) :
    EarConstruction (S.map (Finset.mapEmbedding e).toEmbedding) := by
  induction h with
  | triangle hab hac hbc =>
    rw [Finset.map_singleton, relabel_triple]
    exact .triangle (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)
  | @attach S a b c _ hab hc ih =>
    rw [Finset.map_insert, relabel_triple]
    refine .attach ih ?_ ?_
    · change ((S.map (Finset.mapEmbedding e).toEmbedding).filter fun f =>
        e.sym2Map s(a, b) ∈ faceSides f).card = 1
      rw [relabel_filter, Finset.card_map, hab]
    · rw [relabel_union, Finset.mem_map']
      exact hc

namespace Polygon

variable (P : Polygon ι) (e : ι ↪ κ)

def relabel : Polygon κ where
  faces := P.faces.map (Finset.mapEmbedding e).toEmbedding
  built := P.built.relabel e

theorem faces_relabel :
    (P.relabel e).faces = P.faces.map (Finset.mapEmbedding e).toEmbedding := rfl

theorem vertices_relabel : (P.relabel e).vertices = P.vertices.map e :=
  relabel_union e P.faces

theorem edges_relabel : (P.relabel e).edges = P.edges.map e.sym2Map := by
  rw [edges, faces_relabel, Finset.map_eq_image, Finset.image_biUnion, edges,
    Finset.map_eq_image, Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun f _ =>
    (faceSides_map e f).trans (Finset.map_eq_image _ _)

theorem incident_relabel (p : Sym2 ι) :
    (P.relabel e).incident (e.sym2Map p) =
      (P.incident p).map (Finset.mapEmbedding e).toEmbedding :=
  relabel_filter e P.faces p

@[simp] theorem card_incident_relabel (p : Sym2 ι) :
    ((P.relabel e).incident (p.map e)).card = (P.incident p).card :=
  (congrArg Finset.card (P.incident_relabel e p)).trans (Finset.card_map _)

theorem boundary_relabel : (P.relabel e).boundary = P.boundary.map e.sym2Map := by
  rw [boundary, edges_relabel, Finset.filter_map, boundary, Finset.map_inj]
  exact Finset.filter_congr fun _ _ => by simp

theorem hinges_relabel : (P.relabel e).hinges = P.hinges.map e.sym2Map := by
  rw [hinges, edges_relabel, Finset.filter_map, hinges, Finset.map_inj]
  exact Finset.filter_congr fun _ _ => by simp

@[simp] theorem mem_relabel_faces (f : Finset ι) :
    f.map e ∈ (P.relabel e).faces ↔ f ∈ P.faces :=
  Finset.mem_map' (Finset.mapEmbedding e).toEmbedding

@[simp] theorem mem_relabel_vertices (x : ι) :
    e x ∈ (P.relabel e).vertices ↔ x ∈ P.vertices := by
  rw [vertices_relabel, Finset.mem_map']

@[simp] theorem mem_relabel_edges (x y : ι) :
    s(e x, e y) ∈ (P.relabel e).edges ↔ s(x, y) ∈ P.edges := by
  rw [edges_relabel]
  exact Finset.mem_map' e.sym2Map (a := s(x, y))

@[simp] theorem mem_relabel_boundary (x y : ι) :
    s(e x, e y) ∈ (P.relabel e).boundary ↔ s(x, y) ∈ P.boundary := by
  rw [boundary_relabel]
  exact Finset.mem_map' e.sym2Map (a := s(x, y))

noncomputable def relabelVertex : P.vertices ≃ (P.relabel e).vertices :=
  (P.vertices.equivMap e).trans (Finset.equivOfEq (P.vertices_relabel e).symm)

@[simp] theorem relabelVertex_val (x : P.vertices) :
    (P.relabelVertex e x).val = e x := rfl

end Polygon

namespace FanCap

variable {b : ℕ} {X : Type} [DecidableEq X] (F : FanCap b)

noncomputable abbrev oldPolygon (P : Polygon X) : Polygon (F.WithFan X) :=
  P.relabel Function.Embedding.inl

@[simp] theorem inl_mem_oldPolygon_vertices (P : Polygon X) (x : X) :
    Sum.inl x ∈ (F.oldPolygon P).vertices ↔ x ∈ P.vertices :=
  P.mem_relabel_vertices Function.Embedding.inl x

@[simp] theorem inr_notMem_oldPolygon_vertices (P : Polygon X) (i : Fin (F.J - 1)) :
    Sum.inr i ∉ (F.oldPolygon P).vertices := by
  simp [oldPolygon, Polygon.vertices_relabel, Finset.mem_map]

@[simp] theorem inl_mem_oldPolygon_boundary (P : Polygon X) (x y : X) :
    s(Sum.inl x, Sum.inl y) ∈ (F.oldPolygon P).boundary ↔ s(x, y) ∈ P.boundary :=
  P.mem_relabel_boundary Function.Embedding.inl x y

noncomputable def lastRimIndex : Fin (F.J - 1) :=
  ⟨F.J - 2, by
    have := F.two_le_J
    omega⟩

theorem lastRimIndex_spec : F.lastRimIndex.val + 2 = F.J :=
  Nat.sub_add_cancel F.two_le_J

namespace Base

variable {F : FanCap b} {G : WeightedGraph X} (B : F.Base G)
    {P : Polygon X} (h : s(B.u, B.v) ∈ P.boundary)

include h in
theorem base_mem_oldPolygon_boundary :
    s(Sum.inl B.u, Sum.inl B.v) ∈ (F.oldPolygon P).boundary :=
  (F.inl_mem_oldPolygon_boundary P _ _).mpr h

noncomputable def firstEar : Polygon (F.WithFan X) :=
  (F.oldPolygon P).attach (B.base_mem_oldPolygon_boundary h)
    (F.inr_notMem_oldPolygon_vertices P F.lastRimIndex)

theorem inl_mem_firstEar_boundary_iff (x y : X) :
    s(Sum.inl x, Sum.inl y) ∈ (B.firstEar h).boundary ↔
      s(x, y) ≠ s(B.u, B.v) ∧ s(x, y) ∈ P.boundary := by
  rw [firstEar, Polygon.boundary_attach]
  simp

end Base

end FanCap

namespace Core

variable {b n : ℕ} (C : Core b (n + 1))

theorem initialBase_mem_polygon_boundary :
    s(C.initialBase.u, C.initialBase.v) ∈ (C.polygon (Nat.succ_pos n)).boundary :=
  (C.activeEdge_mem_polygon_boundary_iff _ 0).mpr (Or.inl rfl)

theorem finalBase_mem_firstEar_boundary :
    s(C.finalBase.u, C.finalBase.v) ∈
      (C.initialBase.firstEar C.initialBase_mem_polygon_boundary).boundary := by
  apply (C.initialBase.inl_mem_firstEar_boundary_iff C.initialBase_mem_polygon_boundary
    (C.endpoint (Fin.last _) false) (C.endpoint (Fin.last _) true)).mpr
  exact ⟨C.activeEdge_injective.ne Fin.last_pos.ne',
    (C.activeEdge_mem_polygon_boundary_iff _ _).mpr (Or.inr rfl)⟩

end Core

end WeakPrice.UnitPolygon

end DelaunayDirect
