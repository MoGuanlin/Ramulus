module

public import DelaunayDirect.WeakPrice.Bridge.PolygonDevelopedGraph
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open AffineMap Set SaturatedPrice Geometry.TerminalNormalization TerminalRefinement
open scoped Affine unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {a c : P.faces} {r : P.dual.Walk a c} {d : P.dual.Dart} {t : I}

def crossingMark (r : P.dual.Walk a c) (γ : I → P.vertices → ℝ)
    (j : Fin r.darts.length) : ℝ :=
  (firstHit γ (r.darts.get j)).val

def crossingEdge (r : P.dual.Walk a c) (j : Fin r.darts.length) : Sym2 ι :=
  (P.dualEdgeEquiv ⟨(r.darts.get j).edge, (r.darts.get j).edge_mem⟩).val

theorem exists_crossingEdge_triples (r : P.dual.Walk a c) (j : Fin r.darts.length) :
    ∃ u v w z : P.vertices, crossingEdge r j = s(u.val, v.val) ∧
      (r.getVert j.castSucc.val).val = {u.val, v.val, w.val} ∧
      (r.getVert j.succ.val).val = {u.val, v.val, z.val} ∧ w ≠ z := by
  obtain ⟨u, v, w, z, he, hf, hg, hne⟩ := exists_adjacent_triples (r.darts.get j).adj
  rw [List.get_eq_getElem, SimpleGraph.Walk.darts_getElem_eq_getVert] at hf hg
  exact ⟨u, v, w, z, he, hf, hg, hne⟩

namespace TraversesFaces

variable {x y : P.vertices → ℝ} {γ : Path x y} (hr : TraversesFaces γ r)
include hr

theorem strictMono_crossingMark : StrictMono (crossingMark r γ) := by
  intro i j hij
  have h := hr.strictMono (Fin.strictMono_succ (Fin.strictMono_castSucc hij))
  rw [firstHitTimes_castSucc_succ, firstHitTimes_castSucc_succ] at h
  exact h

theorem firstHit_get_mem_Ioo (j : Fin r.darts.length) :
    firstHit γ (r.darts.get j) ∈ Ioo 0 1 := by
  have hl := hr.strictMono j.castSucc.succ_pos
  have hu := hr.strictMono j.succ.castSucc_lt_last
  rw [firstHitTimes_zero, firstHitTimes_castSucc_succ] at hl
  rw [← Fin.succ_castSucc, firstHitTimes_castSucc_succ, firstHitTimes_last] at hu
  exact ⟨hl, hu⟩

end TraversesFaces

open SegmentNormalization in
private theorem transitDet_ne_of_notMem_line {S T A B : ℂ} {s : ℝ} (hab : A ≠ B)
    (hm : lineMap S T s ∈ openSegment ℝ A B) (hs : S ∉ line[ℝ, A, B]) :
    transitDet (T - S) (B - A) ≠ 0 := by
  intro hd
  have he : sideDet A B S = sideDet A B T := by
    rw [← sub_eq_zero, ← hd]
    simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
    ring
  have hz := sideDet_eq_zero_of_mem_line
    (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ hm)).mem_affineSpan
  rw [sideDet_lineMap, ← he, ← add_mul, sub_add_cancel, one_mul] at hz
  have hy := im_sub_im A B A S
  rw [toUnit_source, Complex.zero_im, sub_zero, ← sideDet, hz, zero_div] at hy
  apply hs
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨(toUnit A B S).re, toUnit_injective hab ?_⟩
  rw [toUnit_lineMap hab]
  exact Complex.ext rfl hy.symm

variable {p q u v : P.vertices} {γ : Path (P.vertex p) (P.vertex q)}

theorem developedGraph_point_mem_line_iff :
    (developedGraph X).point p ∈ line[ℝ, (developedGraph X).point u, (developedGraph X).point v] ↔
      X p ∈ line[ℝ, X u, X v] := by
  let F := ofComplex.symm.toLinearEquiv.toAffineEquiv
  change F (X p) ∈ line[ℝ, F (X u), F (X v)] ↔ _
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, ← F.apply_lineMap, F.injective.eq_iff]

namespace CrossesHinge

variable (hc : CrossesHinge γ t d) (hγ : IsStraightLift X γ)
include hc hγ

theorem complex_onSide (he : (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val = s(u.val, v.val)) :
    lineMap ((developedGraph X).point p) ((developedGraph X).point q) t.val ∈
      openSegment ℝ ((developedGraph X).point u) ((developedGraph X).point v) := by
  let F := ofComplex.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  rw [← hγ.complex_develop_apply]
  change F (P.develop X (γ t)) ∈ openSegment ℝ (F (X u)) (F (X v))
  rw [← image_openSegment, ← develop_image_openHinge X d he]
  exact mem_image_of_mem F (mem_image_of_mem _ hc.contact)

theorem transverseCrossing (hX : P.Nondegenerate X) (ho : P.OppositeTips X)
    (hi : MapsTo γ (Ioo 0 1) P.interiorRegion)
    (he : (P.dualEdgeEquiv ⟨d.edge, d.edge_mem⟩).val = s(u.val, v.val)) :
    TransverseCrossing ((developedGraph X).point p) ((developedGraph X).point q)
      ((developedGraph X).point u) ((developedGraph X).point v) t.val := by
  have hm := hc.complex_onSide hγ he
  have huv := dist_pos.mp (hX.edge_pos (he ▸ hinge_mem_edges d : s(u.val, v.val) ∈ P.edges))
  refine ⟨⟨hc.inner.1, hc.inner.2⟩, hm,
    transitDet_ne_of_notMem_line (developedGraph_point_eq_iff.not.mpr huv) hm ?_⟩
  have hs := (hγ.mem_hingeLine_iff_eq_of_not_followsEdge hX ho
    (fun _ ht => notMem_range_vertex_of_mem_interiorRegion (hi ht)) hc.inner hc.contact
    (hc.not_followsEdge _) 0).not.mpr hc.inner.1.ne
  rw [γ.source, develop_vertex, hingeLine_eq_line X d he] at hs
  exact developedGraph_point_mem_line_iff.not.mpr hs

end CrossesHinge

namespace IsTest

variable {b : ℕ} (h : IsTest b X p q) (hne : ¬ P.edgeGraph.Adj p q)
  (hγ : IsStraightLift X γ) (hi : MapsTo γ (Ioo 0 1) P.interiorRegion) (hr : TraversesFaces γ r)
include h hne hγ hi hr

theorem crossesHinge_firstHit_get (j : Fin r.darts.length) :
    CrossesHinge γ (firstHit γ (r.darts.get j)) (r.darts.get j) :=
  (hγ.crossesHinge_iff_firstHit h.placement.nondegenerate h.placement.opposite
    (fun _ ht => notMem_range_vertex_of_mem_interiorRegion (hi ht))
    (h.not_followsEdge_of_not_adj hne) hr.isPath hr.endpoints.1 hr.endpoints.2).mpr
      ⟨List.get_mem _ _, rfl, hr.firstHit_get_mem_Ioo j⟩

theorem transverseCrossing (j : Fin r.darts.length) (he : crossingEdge r j = s(u.val, v.val)) :
    TransverseCrossing ((developedGraph X).point p) ((developedGraph X).point q)
      ((developedGraph X).point u) ((developedGraph X).point v) (crossingMark r γ j) :=
  (h.crossesHinge_firstHit_get hne hγ hi hr j).transverseCrossing hγ
    h.placement.nondegenerate h.placement.opposite hi he

end IsTest

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
