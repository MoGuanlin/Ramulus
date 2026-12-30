module

public import DelaunayDirect.WeakPrice.Bridge.FanMarkInclusion
public import DelaunayDirect.WeakPrice.Bridge.CoreTravel
public import DelaunayDirect.WeakPrice.Bridge.CappedPolygon

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

open AffineMap Polygon

variable {b n : ℕ}

theorem polygon_realizesMarks (C : Core b n) (hn : 0 < n) :
    (C.polygon hn).RealizesMarks (C.polygonPlacement hn) C.faces Sum.inl (C.polygonMark hn) where
  mem := C.polygonMark_mem_realization hn
  vertex _ := rfl
  leg := by
    intro p q d h
    exact ⟨C.leg_common_face hn h, C.dist_develop_polygonMark_of_leg hn h⟩

variable (C : Core b (n + 1))

def initialFanPolygonVertex :
    C.initialCap.WithFan (Vertex (n + 1)) ≃ C.initialFanPolygon.vertices :=
  C.initialBase.fanPolygonVertex C.initialBase_mem_polygon_boundary
    (C.polygon_vertices (Nat.succ_pos n))

@[simp] theorem initialFanPolygonVertex_val (x : C.initialCap.WithFan (Vertex (n + 1))) :
    (C.initialFanPolygonVertex x).val = x := rfl

def initialFanPolygonMark :
    C.initialCap.WithMarks (Mark (n + 1)) → C.initialFanPolygon.vertices → ℝ :=
  C.initialBase.extendPolygonMark C.initialBase_mem_polygon_boundary
    (C.polygonMark (Nat.succ_pos n))

theorem initialFanPolygon_realizesMarks :
    C.initialFanPolygon.RealizesMarks C.initialFanPlacement C.initialFaces
      (C.initialCap.vertexMark Sum.inl) C.initialFanPolygonMark :=
  C.initialBase.extendPolygonMark_realizesMarks C.initialBase_mem_polygon_boundary
    C.initialFanPlacement_fanOldVertex (C.polygonMark_mark (Nat.succ_pos n) 0)
    C.initialFanPolygon_realizesLengths (C.polygon_realizesMarks (Nat.succ_pos n))

theorem initialFanPolygonMark_finalMark (z : unitInterval) :
    C.initialFanPolygonMark (C.finalMark z) =
      lineMap (C.initialFanPolygon.vertex (C.initialFanPolygonVertex C.finalBase.u))
        (C.initialFanPolygon.vertex (C.initialFanPolygonVertex C.finalBase.v)) z.val := by
  rw [initialFanPolygonMark, finalMark, FanCap.Base.extendPolygonMark_inl, polygonMark_mark,
    FanCap.Base.fanInclusion_lineMap, FanCap.Base.fanInclusion_vertex,
    FanCap.Base.fanInclusion_vertex]
  rfl

def cappedPolygonMark : C.CappedMark → C.cappedPolygon.vertices → ℝ :=
  C.finalBase.extendPolygonMark C.finalBase_mem_fanPolygon_boundary C.initialFanPolygonMark

theorem cappedPolygon_realizesMarks :
    C.cappedPolygon.RealizesMarks C.cappedPlacement C.cappedFaces C.cappedMark
      C.cappedPolygonMark :=
  C.finalBase.extendPolygonMark_realizesMarks C.finalBase_mem_fanPolygon_boundary
    C.cappedPlacement_fanOldVertex C.initialFanPolygonMark_finalMark
    C.cappedPolygon_realizesLengths C.initialFanPolygon_realizesMarks

theorem cappedPolygonMark_mem_realization (p : C.CappedMark) :
    C.cappedPolygonMark p ∈ C.cappedPolygon.realization :=
  C.cappedPolygon_realizesMarks.mem p

@[simp] theorem cappedPolygonMark_cappedMark (x : C.CappedVertex) :
    C.cappedPolygonMark (C.cappedMark x) = C.cappedPolygon.vertex (C.cappedPolygonVertex x) :=
  C.cappedPolygon_realizesMarks.vertex (C.cappedPolygonVertex x)

theorem cappedPolygonMark_mark (j : Fin (n + 2)) (z : unitInterval) :
    C.cappedPolygonMark (.inl (.inl (C.mark j z))) =
      lineMap (C.cappedPolygon.vertex (C.cappedPolygonVertex (C.oldVertex (C.endpoint j false))))
        (C.cappedPolygon.vertex (C.cappedPolygonVertex (C.oldVertex (C.endpoint j true))))
        z.val := by
  simp only [cappedPolygonMark, initialFanPolygonMark, FanCap.Base.extendPolygonMark_inl,
    polygonMark_mark, FanCap.Base.fanInclusion_lineMap, FanCap.Base.fanInclusion_vertex]
  rfl

theorem cappedPolygonMark_inl_inr (i : Fin (C.initialCap.J - 1)) (z : Set.Ioc (0 : ℝ) 1) :
    C.cappedPolygonMark (.inl (.inr (i, z))) =
      lineMap (C.cappedPolygon.vertex (C.cappedPolygonVertex (C.oldVertex C.initialBase.u)))
        (C.cappedPolygon.vertex (C.cappedPolygonVertex (.inl (.inr i)))) z.val := by
  rw [cappedPolygonMark, FanCap.Base.extendPolygonMark_inl, initialFanPolygonMark,
    FanCap.Base.extendPolygonMark_inr, FanCap.Base.fanInclusion_lineMap,
    FanCap.Base.fanInclusion_vertex, FanCap.Base.fanInclusion_vertex]
  rfl

theorem cappedPolygonMark_inr (i : Fin (C.finalCap.J - 1)) (z : Set.Ioc (0 : ℝ) 1) :
    C.cappedPolygonMark (.inr (i, z)) =
      lineMap (C.cappedPolygon.vertex (C.cappedPolygonVertex (.inl C.finalBase.u)))
        (C.cappedPolygon.vertex (C.cappedPolygonVertex (.inr i))) z.val := rfl

theorem cappedPolygonMark_initialSpoke {i : ℕ} (hi : i + 1 ≤ C.initialCap.J) (z : unitInterval) :
    C.cappedPolygonMark (.inl (C.initialCap.spokeMark (C.mark 0) i z)) =
      lineMap (C.cappedPolygon.vertex (C.cappedPolygonVertex (C.oldVertex C.initialBase.u)))
        (C.cappedPolygon.vertex (C.cappedPolygonVertex (.inl
          (C.initialBase.fanSpokeEnd C.initialBase_mem_polygon_boundary ⟨i, hi⟩).val))) z.val := by
  rw [cappedPolygonMark, FanCap.Base.extendPolygonMark_inl, initialFanPolygonMark,
    C.initialBase.extendPolygonMark_spokeMark C.initialBase_mem_polygon_boundary
      (C.polygonMark_mark (Nat.succ_pos n) 0) hi,
    FanCap.Base.fanInclusion_lineMap, FanCap.Base.fanInclusion_vertex,
    FanCap.Base.fanInclusion_vertex]
  rfl

theorem cappedPolygonMark_finalSpoke {i : ℕ} (hi : i + 1 ≤ C.finalCap.J) (z : unitInterval) :
    C.cappedPolygonMark (C.finalCap.spokeMark C.finalMark i z) =
      lineMap (C.cappedPolygon.vertex (C.cappedPolygonVertex (.inl C.finalBase.u)))
        (C.cappedPolygon.vertex (C.finalBase.fanSpokeEnd C.finalBase_mem_fanPolygon_boundary
          ⟨i, hi⟩)) z.val :=
  C.finalBase.extendPolygonMark_spokeMark C.finalBase_mem_fanPolygon_boundary
    C.initialFanPolygonMark_finalMark hi z

variable {p q : C.CappedMark} {D : ℝ}

theorem cappedLeg_common_face (h : C.cappedFaces.leg p q D) :
    ∃ f : C.cappedPolygon.faces, C.cappedPolygonMark p ∈ C.cappedPolygon.simplex f.val ∧
      C.cappedPolygonMark q ∈ C.cappedPolygon.simplex f.val :=
  (C.cappedPolygon_realizesMarks.leg h).1

end DelaunayDirect.WeakPrice.UnitPolygon.Core
