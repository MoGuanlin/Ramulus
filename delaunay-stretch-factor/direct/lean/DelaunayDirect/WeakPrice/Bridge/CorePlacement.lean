module

public import DelaunayDirect.WeakPrice.Bridge.CorePolygon
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonTests
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.Development
public import Mathlib.Geometry.Euclidean.Congruence
import DelaunayDirect.EdgeReading.PolarSegment

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

open EdgeReading EuclideanGeometry Real
open scoped EuclideanSpace

variable {b n : ℕ} (C : Core b n)

theorem adj_of_activeEdge {x y : Vertex n} {k : Fin (n + 1)}
    (he : s(x, y) = C.activeEdge k) : C.graph.Adj x y := by
  change s(x, y) ∈ C.graph.edgeSet
  rw [he]
  exact C.adj_active k

theorem develop_face_distances (i : Fin n) :
    dist (C.develop (C.held i)) (C.develop (C.moving i)) = dist 0 (C.face i).old ∧
    dist (C.develop (C.held i)) (C.develop (.inr i)) = dist 0 (C.face i).fresh ∧
    dist (C.develop (C.moving i)) (C.develop (.inr i)) =
      dist (C.face i).old (C.face i).fresh := by
  rw [C.dist_develop_adj (C.adj_of_activeEdge (C.activeEdge_castSucc i).symm),
    C.dist_develop_adj (C.adj_of_activeEdge (C.activeEdge_succ i).symm),
    C.dist_develop_adj (C.adj_unit i), dist_comm 0, dist_comm 0]
  exact C.face_weights i

theorem develop_face_congruent (i : Fin n) :
    Congruent ![C.develop (C.held i), C.develop (C.moving i), C.develop (.inr i)]
      ![(0 : Point), (C.face i).old, (C.face i).fresh] := by
  obtain ⟨hm, hf, hu⟩ := C.develop_face_distances i
  exact side_side_side hm hu ((dist_comm ..).trans (hf.trans (dist_comm ..)))

theorem develop_face_angles (i : Fin n) :
    ∠ (C.develop (C.moving i)) (C.develop (C.held i)) (C.develop (.inr i)) =
      ∠ (C.face i).old (0 : Point) (C.face i).fresh ∧
    ∠ (C.develop (C.held i)) (C.develop (C.moving i)) (C.develop (.inr i)) =
      ∠ (0 : Point) (C.face i).old (C.face i).fresh ∧
    ∠ (C.develop (C.held i)) (C.develop (.inr i)) (C.develop (C.moving i)) =
      ∠ (0 : Point) (C.face i).fresh (C.face i).old := by
  have h := C.develop_face_congruent i
  exact ⟨angle_eq_of_congruent h 1 0 2, angle_eq_of_congruent h 0 1 2,
    angle_eq_of_congruent h 0 2 1⟩

theorem develop_exposed_edge (i : Fin n) :
    let a := ∠ (C.develop (C.moving i)) (C.develop (C.held i)) (C.develop (.inr i))
    dist (C.develop (C.moving i)) (C.develop (.inr i)) = 1 ∧
      a ∈ Set.Ioo 0 (π / 2) ∧ sin a ≤ 1 / R b := by
  rw [(C.develop_face_angles i).1, (C.develop_face_distances i).2.2]
  exact (C.face i).exposed_edge

theorem develop_incoming_angle {x y : Vertex n} {i : Fin n}
    (he : s(x, y) = C.activeEdge i.castSucc) :
    ∠ (C.develop x) (C.develop (.inr i)) (C.develop y) =
      ∠ (0 : Point) (C.face i).fresh (C.face i).old := by
  rw [activeEdge_castSucc] at he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (C.develop_face_angles i).2.2
  · exact (angle_comm ..).trans (C.develop_face_angles i).2.2

theorem develop_outgoing_angle {x y : Vertex n} {i : Fin n}
    (he : s(x, y) = C.activeEdge i.succ) :
    ∠ (C.develop x) (C.develop (C.moving i)) (C.develop y) =
      ∠ (0 : Point) (C.face i).old (C.face i).fresh := by
  rw [activeEdge_succ] at he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (C.develop_face_angles i).2.1
  · exact (angle_comm ..).trans (C.develop_face_angles i).2.1

private theorem develop_endpoint_sub (k : Fin (n + 1)) (a : Bool) :
    C.develop (C.endpoint k a) - C.develop (C.endpoint k (!a)) =
      if a then C.activeVector k else -C.activeVector k := by
  rw [develop_endpoint, develop_endpoint]
  cases a <;> simp [position]

private theorem side_active (k : Fin (n + 1)) (a : Bool) (P : Point) :
    side (C.develop (C.endpoint k false)) (C.develop (C.endpoint k true)) P =
      planeOrientation.areaForm (C.activeVector k) (P - C.develop (C.endpoint k a)) := by
  have h : C.develop (C.endpoint k true) - C.develop (C.endpoint k false) =
      C.activeVector k := C.develop_endpoint_sub k true
  cases a
  · rw [side, h]
  · rw [side_swap (C.develop (C.endpoint k true)), side, ← neg_sub, h, map_neg,
      LinearMap.neg_apply, neg_neg]

theorem develop_tip_sides (i : Fin n) :
    0 < side (C.develop (C.endpoint i.castSucc false))
      (C.develop (C.endpoint i.castSucc true)) (C.develop (.inr i)) ∧
    side (C.develop (C.endpoint i.succ false))
      (C.develop (C.endpoint i.succ true)) (C.develop (C.moving i)) < 0 := by
  have ho : C.develop (C.moving i) - C.develop (C.held i) =
      if C.move i then C.activeVector i.castSucc else -C.activeVector i.castSucc :=
    C.develop_endpoint_sub i.castSucc (C.move i)
  have hf := C.develop_endpoint_sub i.succ (C.move i)
  rw [endpoint_move, endpoint_hold] at hf
  rw [C.side_active i.castSucc (!C.move i), C.side_active i.succ (!C.move i), endpoint_hold]
  change 0 < planeOrientation.areaForm _ (C.develop (.inr i) - C.develop (C.held i)) ∧
    planeOrientation.areaForm _ (C.develop (C.moving i) - C.develop (C.held i)) < 0
  rw [hf, ho]
  have ha : planeOrientation.areaForm (C.activeVector i.castSucc) (C.activeVector i.succ) =
      C.L i.castSucc * C.L i.succ * sin (C.heading i.succ - C.heading i.castSucc) :=
    planeArea_polar _ _ _ _
  rw [heading_succ] at ha
  have hp := mul_pos (mul_pos ((R_pos b).trans_le (C.hL i.castSucc).1)
    ((R_pos b).trans_le (C.hL i.succ).1)) (sin_pos_of_pos_of_lt_pi (C.face i).acute.1
      ((C.face i).acute.2.trans (half_lt_self pi_pos)))
  cases hm : C.move i <;>
    simp [hm, planeOrientation.areaForm_swap (C.activeVector i.succ) (C.activeVector i.castSucc),
      ha, hp]

theorem develop_shared_side {x y : Vertex n} {i j : Fin n} (hij : i.succ = j.castSucc)
    (he : s(x, y) = C.activeEdge i.succ) :
    side (C.develop x) (C.develop y) (C.develop (C.moving i)) *
      side (C.develop x) (C.develop y) (C.develop (.inr j)) < 0 ∧
    ∠ (C.develop x) (C.develop (C.moving i)) (C.develop y) +
      ∠ (C.develop x) (C.develop (.inr j)) (C.develop y) ≤ π := by
  rw [C.develop_outgoing_angle he, C.develop_incoming_angle (he.trans (congrArg C.activeEdge hij))]
  refine ⟨?_, (C.shared_side hij).2⟩
  have hj := (C.develop_tip_sides j).1
  rw [← hij] at hj
  have hs := mul_neg_of_neg_of_pos (C.develop_tip_sides i).2 hj
  unfold activeEdge at he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hs
  · rw [side_swap _ _ (C.develop (C.moving i)), side_swap _ _ (C.develop (.inr j)), neg_mul_neg]
    exact hs

variable (hn : 0 < n)

theorem polygon_two_tips {x y w z : Vertex n} (hw : {x, y, w} ∈ (C.polygon hn).faces)
    (hz : {x, y, z} ∈ (C.polygon hn).faces) (hne : w ≠ z) :
    ∃ i j : Fin n, i.succ = j.castSucc ∧ s(x, y) = C.activeEdge i.succ ∧
      s(w, z) = s(C.moving i, .inr j) := by
  obtain ⟨i, j, hij, he, hi⟩ :=
    C.polygon_hinge_tips hn (Polygon.hinge_of_two_tips hw hz hne)
  have ht := (Polygon.incident_of_two_tips hw hz hne).symm.trans hi
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at ht
  refine ⟨i, j, hij, he, Sym2.eq_iff.mpr ?_⟩
  exact ht.imp (And.imp (Polygon.tip_eq_of_face_eq hw) (Polygon.tip_eq_of_face_eq hz))
    (And.imp (Polygon.tip_eq_of_face_eq hw) (Polygon.tip_eq_of_face_eq hz))

theorem develop_hinge {x y w z : Vertex n} (hw : {x, y, w} ∈ (C.polygon hn).faces)
    (hz : {x, y, z} ∈ (C.polygon hn).faces) (hne : w ≠ z) :
    side (C.develop x) (C.develop y) (C.develop w) *
      side (C.develop x) (C.develop y) (C.develop z) < 0 ∧
    ∠ (C.develop x) (C.develop w) (C.develop y) +
      ∠ (C.develop x) (C.develop z) (C.develop y) ≤ π := by
  obtain ⟨i, j, hij, he, ht⟩ := C.polygon_two_tips hn hw hz hne
  rcases Sym2.eq_iff.mp ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact C.develop_shared_side hij he
  · rw [mul_comm, add_comm]
    exact C.develop_shared_side hij he

def polygonPlacement : (C.polygon hn).vertices → Point := fun v => C.develop v.val

@[simp] theorem polygonPlacement_polygonVertex (v : Vertex n) :
    C.polygonPlacement hn (C.polygonVertex hn v) = C.develop v := rfl

theorem polygon_realizesLengths :
    (C.polygon hn).RealizesLengths C.weight (C.polygonPlacement hn) :=
  fun _ _ he => C.dist_develop_adj ((C.mem_polygon_edges_iff hn _).mp he)

theorem polygon_unit_angle {x y w : Vertex n} {i : Fin n}
    (hf : {x, y, w} ∈ (C.polygon hn).faces) (he : s(x, y) = C.unitEdge i) :
    ∠ (C.develop x) (C.develop w) (C.develop y) < π / 2 ∧
      sin (∠ (C.develop x) (C.develop w) (C.develop y)) ≤ 1 / R b := by
  have hh : {x, y, C.held i} ∈ (C.polygon hn).faces := by
    have h := C.faceLabels_mem_polygon_faces hn i
    rw [faceLabels, Finset.insert_comm, Finset.pair_comm (C.held i)] at h
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · rwa [Finset.insert_comm]
  have hw : w = C.held i := by
    by_contra hne
    have hb := C.unitEdge_mem_polygon_boundary hn i
    rw [← he] at hb
    exact Finset.disjoint_left.mp (C.polygon hn).disjoint_boundary_hinges hb
      (Polygon.hinge_of_two_tips hf hh hne)
  rw [hw]
  obtain ⟨_, ha, hs⟩ := C.develop_exposed_edge i
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha.2, hs⟩
  · rw [angle_comm]
    exact ⟨ha.2, hs⟩

theorem polygon_nondegenerate : (C.polygon hn).Nondegenerate (C.polygonPlacement hn) := by
  rintro ⟨f, hf⟩
  obtain ⟨i, rfl⟩ := (C.mem_polygon_faces_iff hn f).mp hf
  have h := C.faceLabels_of_incoming (i := i) (x := C.endpoint i.castSucc false)
    (y := C.endpoint i.castSucc true) rfl
  change AffineIndepOn ℝ (C.polygonPlacement hn) {v | v.val ∈ C.faceLabels i}
  rw [h] at hf ⊢
  apply (Polygon.affineIndepOn_face_iff (C.polygonVertex hn (C.endpoint i.castSucc false))
    (C.polygonVertex hn (C.endpoint i.castSucc true)) (C.polygonVertex hn (.inr i)) hf).mpr
  exact mt side_eq_zero_iff_collinear.mpr (C.develop_tip_sides i).1.ne'

theorem polygon_legalPlacement : (C.polygon hn).LegalPlacement (C.polygonPlacement hn) where
  nondegenerate := C.polygon_nondegenerate hn
  opposite _ _ _ _ hw hz hne := (C.develop_hinge hn hw hz (Subtype.coe_ne_coe.mpr hne)).1
  hinge _ _ _ _ hw hz hne := (C.develop_hinge hn hw hz (Subtype.coe_ne_coe.mpr hne)).2

end DelaunayDirect.WeakPrice.UnitPolygon.Core
