module

public import DelaunayDirect.WeakPrice.Bridge.CappedHingeMarks

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open AffineMap Polygon

namespace FanCap.Base

variable {b : ℕ} {X M : Type} [DecidableEq X] {F : FanCap b} {G : WeightedGraph X}
    (B : F.Base G) {P : Polygon X} (h : s(B.u, B.v) ∈ P.boundary)
    (φ : M → P.vertices → ℝ)

theorem extendPolygonMark_inr_apply_tip (i : Fin (F.J - 1)) (z : Set.Ioc (0 : ℝ) 1) :
    B.extendPolygonMark h φ (.inr (i, z)) (B.fanTip h i) = z.val := by
  have hne : B.fanTip h i ≠ B.fanCenter h := by simp [Subtype.ext_iff]
  simp [lineMap_apply_module, vertex_apply_of_ne hne]

theorem tip_mem_of_extendPolygonMark_mem_simplex {s : Finset (F.WithFan X)}
    {i : Fin (F.J - 1)} {z : Set.Ioc (0 : ℝ) 1}
    (hp : B.extendPolygonMark h φ (.inr (i, z)) ∈ (B.fanPolygon h).simplex s) :
    Sum.inr i ∈ s := by
  by_contra hi
  have hz := (mem_simplex.mp hp).2.2 (B.fanTip h i) hi
  rw [B.extendPolygonMark_inr_apply_tip h φ] at hz
  exact z.property.1.ne' hz

theorem extendPolygonMark_mem_oldSimplex_iff (s : Finset X) (p : F.WithMarks M) :
    B.extendPolygonMark h φ p ∈ (B.fanPolygon h).simplex (s.map Function.Embedding.inl) ↔
      ∃ a, p = .inl a ∧ φ a ∈ P.simplex s := by
  constructor
  · intro hp
    rcases p with a | ⟨i, z⟩
    · exact ⟨a, rfl, (B.fanInclusion_mem_simplex_iff h s).mp hp⟩
    · have hi := B.tip_mem_of_extendPolygonMark_mem_simplex h φ hp
      simp [Finset.mem_map] at hi
  · rintro ⟨a, rfl, ha⟩
    exact (B.fanInclusion_mem_simplex_iff h s).mpr ha

end FanCap.Base

theorem Polygon.RealizesMarks.travel_of_leg_or_reverse {X M : Type} [DecidableEq X]
    {P : Polygon X} {Z : P.vertices → Point} {A : Faces M} {v : X → M}
    {φ : M → P.vertices → ℝ} (hφ : P.RealizesMarks Z A v φ) {p q : M}
    (h : ∃ D, A.leg p q D ∨ A.leg q p D) :
    A.Travel p q (dist (P.develop Z (φ p)) (P.develop Z (φ q))) := by
  obtain ⟨D, hl | hl⟩ := h
  · rw [(hφ.leg hl).2]
    exact Faces.travel_single hl
  · rw [dist_comm, (hφ.leg hl).2]
    exact (Faces.travel_single hl).symm

namespace Core

variable {b n : ℕ} (C : Core b n) (hn : 0 < n)

theorem endpoint_mem_range_mark (j : Fin (n + 1)) (a : Bool) :
    (.inl (C.endpoint j a) : Mark n) ∈ Set.range (C.mark j) := by
  cases a
  · exact ⟨0, C.mark_zero j⟩
  · exact ⟨1, C.mark_one j⟩

theorem polygonMark_inr_mem_openEdge (j : Fin (n + 1)) (z : Set.Ioo (0 : ℝ) 1) :
    C.polygonMark hn (.inr (j, z)) ∈ (C.polygon hn).openEdge (C.activeEdge j) := by
  rw [openEdge_eq_openSegment (C.activeEdge_mem_polygon_edges hn j)
    (u := C.polygonVertex hn (C.endpoint j false))
    (v := C.polygonVertex hn (C.endpoint j true)) rfl]
  exact lineMap_mem_openSegment ℝ _ _ z.property

theorem polygonMark_inr_mem_faceLabels_iff (i : Fin n) (j : Fin (n + 1))
    (z : Set.Ioo (0 : ℝ) 1) :
    C.polygonMark hn (.inr (j, z)) ∈ (C.polygon hn).simplex (C.faceLabels i) ↔
      j = i.castSucc ∨ j = i.succ := by
  rw [mem_simplex_iff_of_mem_openEdge (C.activeEdge_mem_polygon_edges hn j)
    (C.polygonMark_inr_mem_openEdge hn j z), C.mem_faceSides_faceLabels, C.activeEdge_incident]

theorem polygonMark_mem_faceLabels_iff (i : Fin n) (p : Mark n) :
    C.polygonMark hn p ∈ (C.polygon hn).simplex (C.faceLabels i) ↔
      p ∈ Set.range (C.mark i.castSucc) ∪ Set.range (C.mark i.succ) := by
  constructor
  · intro hp
    rcases p with x | ⟨j, z⟩
    · simp only [polygonMark_vertex, vertex_mem_simplex, polygonVertex_val, faceLabels,
        Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact .inl (C.endpoint_mem_range_mark i.castSucc (!C.move i))
      · exact .inl (C.endpoint_mem_range_mark i.castSucc (C.move i))
      · exact .inr (by simpa using C.endpoint_mem_range_mark i.succ (C.move i))
    · rcases (C.polygonMark_inr_mem_faceLabels_iff hn i j z).mp hp with rfl | rfl
      · exact .inl ⟨_, C.mark_interior i.castSucc z⟩
      · exact .inr ⟨_, C.mark_interior i.succ z⟩
  · let f : (C.polygon hn).faces := ⟨_, C.faceLabels_mem_polygon_faces hn i⟩
    rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact edge_subset_face (f := f) ((C.mem_faceSides_faceLabels _ i).mpr (Or.inl rfl))
        (C.polygonMark_mem_active hn i.castSucc z)
    · exact edge_subset_face (f := f) ((C.mem_faceSides_faceLabels _ i).mpr (Or.inr (Or.inl rfl)))
        (C.polygonMark_mem_active hn i.succ z)

theorem leg_or_reverse_of_mem_faceLabels (i : Fin n) {p q : Mark n}
    (hp : C.polygonMark hn p ∈ (C.polygon hn).simplex (C.faceLabels i))
    (hq : C.polygonMark hn q ∈ (C.polygon hn).simplex (C.faceLabels i)) :
    ∃ D, C.Leg p q D ∨ C.Leg q p D := by
  rw [C.polygonMark_mem_faceLabels_iff hn i] at hp hq
  rcases hp with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> rcases hq with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ⟨_, .inl (.along i.castSucc z w)⟩
  · exact ⟨_, .inl (.across i z w)⟩
  · exact ⟨_, .inr (.across i w z)⟩
  · exact ⟨_, .inl (.along i.succ z w)⟩

variable (C : Core b (n + 1))

theorem cappedPolygonMark_mem_oldSimplex_iff (f : Finset (Vertex (n + 1))) (p : C.CappedMark) :
    C.cappedPolygonMark p ∈ C.cappedPolygon.simplex (f.map ⟨C.oldVertex, C.oldVertex_injective⟩) ↔
      ∃ a, p = .inl (.inl a) ∧
        C.polygonMark (Nat.succ_pos n) a ∈ (C.polygon (Nat.succ_pos n)).simplex f := by
  have h₁ := C.initialBase.extendPolygonMark_mem_oldSimplex_iff
    C.initialBase_mem_polygon_boundary (C.polygonMark (Nat.succ_pos n)) f
  have h₂ := C.finalBase.extendPolygonMark_mem_oldSimplex_iff
    C.finalBase_mem_fanPolygon_boundary C.initialFanPolygonMark (f.map Function.Embedding.inl) p
  rw [Finset.map_map] at h₂
  refine h₂.trans ?_
  constructor
  · rintro ⟨a, rfl, ha⟩
    obtain ⟨x, rfl, hx⟩ := (h₁ a).mp ha
    exact ⟨x, rfl, hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨.inl x, rfl, (h₁ _).mpr ⟨x, rfl, hx⟩⟩

variable {p q : C.CappedMark} {f : Finset (Vertex (n + 1))}
    (hf : f ∈ (C.polygon (Nat.succ_pos n)).faces)
    (hp : C.cappedPolygonMark p ∈
      C.cappedPolygon.simplex (f.map ⟨C.oldVertex, C.oldVertex_injective⟩))
    (hq : C.cappedPolygonMark q ∈
      C.cappedPolygon.simplex (f.map ⟨C.oldVertex, C.oldVertex_injective⟩))

include hf hp hq

theorem cappedLeg_or_reverse_of_mem_coreFace :
    ∃ D, C.cappedFaces.leg p q D ∨ C.cappedFaces.leg q p D := by
  obtain ⟨i, rfl⟩ := (C.mem_polygon_faces_iff _ f).mp hf
  obtain ⟨a, rfl, ha⟩ := (C.cappedPolygonMark_mem_oldSimplex_iff _ p).mp hp
  obtain ⟨c, rfl, hc⟩ := (C.cappedPolygonMark_mem_oldSimplex_iff _ q).mp hq
  obtain ⟨D, hl | hl⟩ := C.leg_or_reverse_of_mem_faceLabels (Nat.succ_pos n) i ha hc
  · exact ⟨D, .inl (FanCap.Leg.old (FanCap.Leg.old hl))⟩
  · exact ⟨D, .inr (FanCap.Leg.old (FanCap.Leg.old hl))⟩

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
