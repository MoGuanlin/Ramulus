module

public import DelaunayDirect.WeakPrice.Bridge.CorePlacement
public import DelaunayDirect.WeakPrice.Bridge.FanLegality

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

open EuclideanGeometry Real

variable {b n : ℕ} (C : Core b (n + 1))

theorem initialBase_face :
    {C.initialBase.u, C.initialBase.v, Sum.inr 0} ∈ (C.polygon (Nat.succ_pos n)).faces :=
  (C.mem_polygon_faces_iff _ _).mpr ⟨0, C.faceLabels_of_incoming rfl⟩

theorem finalActiveEdge_face :
    {C.endpoint (Fin.last _) false, C.endpoint (Fin.last _) true, C.moving (Fin.last n)} ∈
      (C.polygon (Nat.succ_pos n)).faces :=
  (C.mem_polygon_faces_iff _ _).mpr ⟨Fin.last n, C.faceLabels_of_outgoing rfl⟩

theorem initialBase_oppositeAngleLE_iff {θ : ℝ} :
    (C.polygon (Nat.succ_pos n)).OppositeAngleLE (C.polygonPlacement (Nat.succ_pos n))
      (C.activeEdge 0) θ ↔ ∠ (0 : Point) (C.face 0).fresh (C.face 0).old ≤ θ := by
  let v := C.polygonVertex (Nat.succ_pos n)
  refine (Polygon.oppositeAngleLE_iff_of_boundary
    (u := v C.initialBase.u) (v := v C.initialBase.v) (t := v (.inr 0))
    C.initialBase_mem_polygon_boundary C.initialBase_face rfl).trans ?_
  exact iff_of_eq (congrArg (· ≤ θ) (C.develop_incoming_angle (i := 0) rfl))

theorem finalActiveEdge_oppositeAngleLE_iff {θ : ℝ} :
    (C.polygon (Nat.succ_pos n)).OppositeAngleLE (C.polygonPlacement (Nat.succ_pos n))
      (C.activeEdge (Fin.last _)) θ ↔
        ∠ (0 : Point) (C.face (Fin.last n)).old (C.face (Fin.last n)).fresh ≤ θ := by
  let v := C.polygonVertex (Nat.succ_pos n)
  have hb := (C.activeEdge_mem_polygon_boundary_iff (Nat.succ_pos n) (Fin.last _)).mpr
    (Or.inr rfl)
  refine (Polygon.oppositeAngleLE_iff_of_boundary
    (u := v (C.endpoint (Fin.last _) false)) (v := v (C.endpoint (Fin.last _) true))
    (t := v (C.moving (Fin.last n))) hb C.finalActiveEdge_face rfl).trans ?_
  exact iff_of_eq (congrArg (· ≤ θ) (C.develop_outgoing_angle (i := Fin.last n) rfl))

theorem end_angles_lt :
    ∠ (0 : Point) (C.face 0).fresh (C.face 0).old < C.initialCap.β ∧
    ∠ (0 : Point) (C.face (Fin.last n)).old (C.face (Fin.last n)).fresh < C.finalCap.β := by
  have h := C.cap_fits.2.2
  simpa only [FanCap.base_opposite, ← lt_sub_iff_add_lt', sub_sub_cancel] using h

section CoreAngles

variable {x y w : (C.polygon (Nat.succ_pos n)).vertices}

theorem initialBase_oppositeAngleLE :
    (C.polygon (Nat.succ_pos n)).OppositeAngleLE (C.polygonPlacement (Nat.succ_pos n))
      s(C.initialBase.u, C.initialBase.v) C.initialCap.β :=
  C.initialBase_oppositeAngleLE_iff.mpr C.end_angles_lt.1.le

theorem finalActiveEdge_oppositeAngleLE :
    (C.polygon (Nat.succ_pos n)).OppositeAngleLE (C.polygonPlacement (Nat.succ_pos n))
      (C.activeEdge (Fin.last _)) C.finalCap.β :=
  C.finalActiveEdge_oppositeAngleLE_iff.mpr C.end_angles_lt.2.le

end CoreAngles

abbrev initialFanPolygon : Polygon (C.initialCap.WithFan (Vertex (n + 1))) :=
  C.initialBase.fanPolygon C.initialBase_mem_polygon_boundary

section Extension

variable {Y : C.initialFanPolygon.vertices → Point}
    (hext : ∀ v, Y (C.initialBase.fanOldVertex C.initialBase_mem_polygon_boundary v) =
      C.polygonPlacement (Nat.succ_pos n) v)
    {x y w z : C.initialFanPolygon.vertices}

include hext

theorem initialFan_finalBase_oppositeAngleLE_iff {θ : ℝ} :
    C.initialFanPolygon.OppositeAngleLE Y s(C.finalBase.u, C.finalBase.v) θ ↔
      (C.polygon (Nat.succ_pos n)).OppositeAngleLE (C.polygonPlacement (Nat.succ_pos n))
        (C.activeEdge (Fin.last _)) θ :=
  C.initialBase.fanPolygon_oppositeAngleLE_iff C.initialBase_mem_polygon_boundary hext
    (a := C.endpoint (Fin.last _) false) (c := C.endpoint (Fin.last _) true)
    C.finalBase_mem_fanPolygon_boundary

end Extension

theorem existsUnique_initialFan_legal_extension :
    ∃! Y : C.initialFanPolygon.vertices → Point,
      C.initialFanPolygon.RealizesLengths C.initialBase.attach.weight Y ∧
      C.initialFanPolygon.LegalPlacement Y ∧
      (∀ v, Y (C.initialBase.fanOldVertex C.initialBase_mem_polygon_boundary v) =
        C.polygonPlacement (Nat.succ_pos n) v) ∧
      C.initialFanPolygon.OppositeAngleLE Y s(C.finalBase.u, C.finalBase.v) C.finalCap.β := by
  obtain ⟨Y, ⟨hY, hlY, he⟩, hu⟩ := C.initialBase.existsUnique_fanPolygon_legal_extension
    C.initialBase_mem_polygon_boundary (C.polygon_realizesLengths (Nat.succ_pos n))
    (C.polygon_legalPlacement (Nat.succ_pos n)) C.initialBase_oppositeAngleLE
  refine ⟨Y, ⟨hY, hlY, he, ?_⟩, ?_⟩
  · exact (C.initialFan_finalBase_oppositeAngleLE_iff he).mpr C.finalActiveEdge_oppositeAngleLE
  · rintro Z ⟨hZ, hlZ, heZ, _⟩
    exact hu Z ⟨hZ, hlZ, heZ⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Core
