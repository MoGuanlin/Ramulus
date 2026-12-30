module

public import DelaunayDirect.WeakPrice.Bridge.PolygonRelabel
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Geometry

namespace FanCap

variable {b : ℕ} (F : FanCap b)

def firstRimIndex : Fin (F.J - 1) :=
  ⟨0, by have := F.two_le_J; omega⟩

@[simp] theorem firstRimIndex_val : F.firstRimIndex.val = 0 := rfl

private theorem Ici_firstRimIndex : Finset.Ici F.firstRimIndex = Finset.univ := by
  ext i
  simp only [Finset.mem_Ici, Finset.mem_univ, iff_true]
  exact Nat.zero_le i.val

private theorem Ici_lastRimIndex : Finset.Ici F.lastRimIndex = {F.lastRimIndex} := by
  ext i
  rw [Finset.mem_Ici, Finset.mem_singleton]
  have := F.lastRimIndex_spec
  omega

namespace Base

variable {X : Type} {F : FanCap b} {G : WeightedGraph X} (B : F.Base G)

def nextRim (i : Fin (F.J - 1)) : F.WithFan X :=
  if hi : i.val + 1 < F.J - 1 then .inr ⟨i.val + 1, hi⟩ else .inl B.v

theorem nextRim_of_succ {i j : Fin (F.J - 1)} (hij : i.val + 1 = j.val) :
    B.nextRim i = .inr j := by
  rw [nextRim, dite_eq_left (show i.val + 1 < F.J - 1 by omega)]
  exact congrArg Sum.inr (Fin.ext hij)

@[simp] theorem nextRim_last : B.nextRim F.lastRimIndex = .inl B.v := by
  have := F.lastRimIndex_spec
  rw [nextRim, dite_eq_right (by omega)]

theorem center_ne_nextRim (i : Fin (F.J - 1)) : Sum.inl B.u ≠ B.nextRim i := by
  unfold nextRim
  split <;> simp [B.adj.ne]

theorem nextRim_ne_tip (i : Fin (F.J - 1)) : B.nextRim i ≠ Sum.inr i := by
  unfold nextRim
  split <;> simp [Fin.ext_iff]

def spokeEdge (i : Fin (F.J - 1)) : Sym2 (F.WithFan X) := s(.inl B.u, .inr i)

def nextSpoke (i : Fin (F.J - 1)) : Sym2 (F.WithFan X) := s(.inl B.u, B.nextRim i)

def rimEdge (i : Fin (F.J - 1)) : Sym2 (F.WithFan X) := s(B.nextRim i, .inr i)

theorem spokeEdge_injective : Function.Injective B.spokeEdge := by
  intro i j
  simp [spokeEdge]

theorem spokeEdge_ne_rimEdge (i j : Fin (F.J - 1)) : B.spokeEdge i ≠ B.rimEdge j := by
  simp [spokeEdge, rimEdge, B.center_ne_nextRim]

variable [DecidableEq X]

def fanFace (i : Fin (F.J - 1)) : Finset (F.WithFan X) := {.inl B.u, B.nextRim i, .inr i}

theorem faceSides_fanFace (i : Fin (F.J - 1)) :
    faceSides (B.fanFace i) = {B.nextSpoke i, B.spokeEdge i, B.rimEdge i} :=
  faceSides_triple (B.center_ne_nextRim i) (by simp) (B.nextRim_ne_tip i)

theorem le_of_inr_mem_fanFace {i j : Fin (F.J - 1)} (hj : Sum.inr j ∈ B.fanFace i) : i ≤ j := by
  unfold fanFace nextRim at hj
  split at hj <;> simp [Fin.ext_iff] at hj <;> omega

theorem spokeEdge_notMem_oldPolygon_boundary (P : Polygon X) (i : Fin (F.J - 1)) :
    B.spokeEdge i ∉ (F.oldPolygon P).boundary := fun he =>
  F.inr_notMem_oldPolygon_vertices P i
    (Polygon.edge_vertices ((F.oldPolygon P).boundary_subset_edges he)).2.2

structure IsFanSuffix (P : Polygon X) (i : Fin (F.J - 1)) (Q : Polygon (F.WithFan X)) : Prop where
  faces : Q.faces = (Finset.Ici i).image B.fanFace ∪ (F.oldPolygon P).faces
  vertices : Q.vertices = (Finset.Ici i).image Sum.inr ∪ (F.oldPolygon P).vertices
  boundary : Q.boundary = insert (B.spokeEdge i) ((Finset.Ici i).image B.rimEdge ∪
    (F.oldPolygon P).boundary.erase s(Sum.inl B.u, Sum.inl B.v))
  hinges : Q.hinges = (Finset.Ici i).image B.nextSpoke ∪ (F.oldPolygon P).hinges

variable {B} {P : Polygon X} {Q : Polygon (F.WithFan X)} {i j : Fin (F.J - 1)}

theorem IsFanSuffix.inr_mem_vertices_iff (H : B.IsFanSuffix P j Q) (k : Fin (F.J - 1)) :
    Sum.inr k ∈ Q.vertices ↔ j ≤ k := by
  rw [H.vertices]
  simp

theorem IsFanSuffix.fresh (H : B.IsFanSuffix P j Q) (hij : i < j) :
    Sum.inr i ∉ Q.vertices :=
  mt (H.inr_mem_vertices_iff i).mp hij.not_ge

theorem IsFanSuffix.exposed (H : B.IsFanSuffix P j Q) :
    s(Sum.inl B.u, Sum.inr j) ∈ Q.boundary := by
  rw [H.boundary]
  exact Finset.mem_insert_self ..

private theorem erase_exposed (H : B.IsFanSuffix P j Q) :
    Q.boundary.erase s(Sum.inl B.u, Sum.inr j) = (Finset.Ici j).image B.rimEdge ∪
      (F.oldPolygon P).boundary.erase s(Sum.inl B.u, Sum.inl B.v) := by
  rw [H.boundary]
  apply Finset.erase_insert
  intro he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp he
    exact B.spokeEdge_ne_rimEdge j k hk.symm
  · exact B.spokeEdge_notMem_oldPolygon_boundary P j (Finset.mem_erase.mp he).2

theorem IsFanSuffix.step (H : B.IsFanSuffix P j Q) (hij : i.val + 1 = j.val) :
    B.IsFanSuffix P i (Q.attach H.exposed (H.fresh (show i < j by omega))) := by
  have hs : Finset.Ici i = insert i (Finset.Ici j) := by
    ext k
    simp only [Finset.mem_Ici, Finset.mem_insert]
    omega
  constructor
  · rw [Polygon.faces_attach, H.faces, hs, Finset.image_insert, Finset.insert_union,
      fanFace, B.nextRim_of_succ hij]
  · rw [Polygon.vertices_attach, H.vertices, hs, Finset.image_insert, Finset.insert_union]
  · rw [Polygon.boundary_attach, erase_exposed H, hs, Finset.image_insert,
      Finset.insert_union, rimEdge, B.nextRim_of_succ hij, spokeEdge]
  · rw [Polygon.hinges_attach, H.hinges, hs, Finset.image_insert, Finset.insert_union,
      nextSpoke, B.nextRim_of_succ hij]

variable (B) (h : s(B.u, B.v) ∈ P.boundary)

theorem firstEar_isFanSuffix : B.IsFanSuffix P F.lastRimIndex (B.firstEar h) := by
  constructor <;>
    simp only [firstEar, Polygon.faces_attach, Polygon.vertices_attach, Polygon.boundary_attach,
      Polygon.hinges_attach, Ici_lastRimIndex, Finset.image_singleton, Finset.singleton_union,
      fanFace, nextSpoke, spokeEdge, rimEdge, nextRim_last]

include h in
theorem exists_fanSuffix (i : Fin (F.J - 1)) :
    ∃ Q, B.IsFanSuffix P i Q := by
  induction i using (Finite.wellFounded_of_trans_of_irrefl
      (α := Fin (F.J - 1)) (· > ·)).induction with
  | h i ih =>
    by_cases hi : i = F.lastRimIndex
    · subst i
      exact ⟨_, B.firstEar_isFanSuffix h⟩
    have := F.lastRimIndex_spec
    let j : Fin (F.J - 1) := ⟨i.val + 1, by omega⟩
    obtain ⟨Q, H⟩ := ih j (show i < j from Nat.lt_succ_self _)
    exact ⟨_, H.step (i := i) rfl⟩

def fanPolygon : Polygon (F.WithFan X) where
  faces := Finset.univ.image B.fanFace ∪ (F.oldPolygon P).faces
  built := by
    obtain ⟨Q, H⟩ := B.exists_fanSuffix h F.firstRimIndex
    rw [← F.Ici_firstRimIndex, ← H.faces]
    exact Q.built

theorem fanPolygon_faces :
    (B.fanPolygon h).faces = Finset.univ.image B.fanFace ∪ (F.oldPolygon P).faces := rfl

theorem fanPolygon_isFanSuffix : B.IsFanSuffix P F.firstRimIndex (B.fanPolygon h) := by
  obtain ⟨Q, H⟩ := B.exists_fanSuffix h F.firstRimIndex
  have he : Q = B.fanPolygon h := Polygon.ext (by rw [H.faces, Ici_firstRimIndex, fanPolygon_faces])
  exact he ▸ H

theorem mem_fanPolygon_faces_iff (f : Finset (F.WithFan X)) :
    f ∈ (B.fanPolygon h).faces ↔ (∃ i, B.fanFace i = f) ∨ f ∈ (F.oldPolygon P).faces := by
  simp [fanPolygon_faces]

theorem fanFace_mem_fanPolygon_faces (i : Fin (F.J - 1)) :
    B.fanFace i ∈ (B.fanPolygon h).faces :=
  (B.mem_fanPolygon_faces_iff h _).mpr (.inl ⟨i, rfl⟩)

@[simp] theorem map_mem_fanPolygon_faces_iff (f : Finset X) :
    f.map Function.Embedding.inl ∈ (B.fanPolygon h).faces ↔ f ∈ P.faces := by
  rw [mem_fanPolygon_faces_iff, oldPolygon, Polygon.mem_relabel_faces, or_iff_right]
  rintro ⟨i, hi⟩
  have htip : Sum.inr i ∈ f.map (Function.Embedding.inl : X ↪ F.WithFan X) := by
    rw [← hi]
    simp [fanFace]
  simp [Finset.mem_map] at htip

theorem fanPolygon_vertices :
    (B.fanPolygon h).vertices = Finset.univ.image Sum.inr ∪ (F.oldPolygon P).vertices := by
  rw [(B.fanPolygon_isFanSuffix h).vertices, Ici_firstRimIndex]

@[simp] theorem inl_mem_fanPolygon_vertices (x : X) :
    Sum.inl x ∈ (B.fanPolygon h).vertices ↔ x ∈ P.vertices := by
  simp [fanPolygon_vertices]

@[simp] theorem inr_mem_fanPolygon_vertices (i : Fin (F.J - 1)) :
    Sum.inr i ∈ (B.fanPolygon h).vertices := by
  simp [fanPolygon_vertices]

theorem fanPolygon_vertices_eq_univ [Fintype X] (hP : P.vertices = Finset.univ) :
    (B.fanPolygon h).vertices = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro (x | i) <;> simp [hP]

theorem fanPolygon_boundary :
    (B.fanPolygon h).boundary = insert (B.spokeEdge F.firstRimIndex)
      (Finset.univ.image B.rimEdge ∪
        (F.oldPolygon P).boundary.erase s(Sum.inl B.u, Sum.inl B.v)) := by
  rw [(B.fanPolygon_isFanSuffix h).boundary, Ici_firstRimIndex]

theorem inl_mem_fanPolygon_boundary_iff (x y : X) :
    s(Sum.inl x, Sum.inl y) ∈ (B.fanPolygon h).boundary ↔
      s(x, y) ≠ s(B.u, B.v) ∧ s(x, y) ∈ P.boundary := by
  simp [fanPolygon_boundary, spokeEdge, rimEdge]

theorem spokeEdge_mem_fanPolygon_boundary_iff (i : Fin (F.J - 1)) :
    B.spokeEdge i ∈ (B.fanPolygon h).boundary ↔ i = F.firstRimIndex := by
  rw [fanPolygon_boundary, Finset.mem_insert, Finset.mem_union]
  simp [B.spokeEdge_notMem_oldPolygon_boundary, Ne.symm (B.spokeEdge_ne_rimEdge i _),
    B.spokeEdge_injective.eq_iff]

theorem rimEdge_mem_fanPolygon_boundary (i : Fin (F.J - 1)) :
    B.rimEdge i ∈ (B.fanPolygon h).boundary := by
  rw [fanPolygon_boundary]
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp)))

theorem fanFace_exposed (i : Fin (F.J - 1)) :
    B.rimEdge i ∈ (B.fanPolygon h).boundary ∧ B.rimEdge i ∈ faceSides (B.fanFace i) :=
  ⟨B.rimEdge_mem_fanPolygon_boundary h i, by simp [faceSides_fanFace]⟩

theorem fanPolygon_hinges :
    (B.fanPolygon h).hinges = Finset.univ.image B.nextSpoke ∪ (F.oldPolygon P).hinges := by
  rw [(B.fanPolygon_isFanSuffix h).hinges, Ici_firstRimIndex]

end Base

end FanCap

namespace Core

variable {b n : ℕ} (C : Core b (n + 1))

theorem finalBase_mem_fanPolygon_boundary :
    s(C.finalBase.u, C.finalBase.v) ∈
      (C.initialBase.fanPolygon C.initialBase_mem_polygon_boundary).boundary := by
  let h := C.initialBase_mem_polygon_boundary
  exact (C.initialBase.inl_mem_fanPolygon_boundary_iff h _ _).mpr
    ((C.initialBase.inl_mem_firstEar_boundary_iff h _ _).mp C.finalBase_mem_firstEar_boundary)

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
