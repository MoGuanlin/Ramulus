module

public import DelaunayDirect.WeakPrice.Bridge.CoreFaceTravel

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open AffineMap Polygon

namespace Core

variable {b n : ℕ} (C : Core b n) (hn : 0 < n)

theorem polygonMark_mem_active_iff (j : Fin (n + 1)) (p : Mark n) :
    C.polygonMark hn p ∈ (C.polygon hn).simplex {C.endpoint j false, C.endpoint j true} ↔
      p ∈ Set.range (C.mark j) := by
  constructor
  · intro hp
    rcases p with x | ⟨k, z⟩
    · simp only [polygonMark_vertex, vertex_mem_simplex, polygonVertex_val,
        Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact C.endpoint_mem_range_mark j false
      · exact C.endpoint_mem_range_mark j true
    · have he := mem_edge_iff_of_mem_openEdge (C.activeEdge_mem_polygon_edges hn k)
        (C.polygonMark_inr_mem_openEdge hn k z) (C.activeEdge j)
      rw [activeEdge, Sym2.toFinset_mk_eq] at he
      obtain rfl := C.activeEdge_injective (he.mp hp)
      exact ⟨_, C.mark_interior j z⟩
  · rintro ⟨z, rfl⟩
    simpa only [activeEdge, Sym2.toFinset_mk_eq] using C.polygonMark_mem_active hn j z

theorem polygonMark_mem_center_iff (j : Fin (n + 1)) (p : Mark n) :
    C.polygonMark hn p ∈ (C.polygon hn).simplex {C.endpoint j false} ↔ p = C.mark j 0 := by
  rw [mark_zero]
  rcases p with x | ⟨k, z⟩
  · simp
  · refine ⟨fun hp => ?_, by simp⟩
    let v := C.polygonVertex hn (C.endpoint j false)
    change _ ∈ (C.polygon hn).simplex {v.val} at hp
    rw [simplex_singleton, Set.mem_singleton_iff] at hp
    exact ((C.polygonMark_inr_mem_openEdge hn k z).2 ⟨v, hp.symm⟩).elim

variable (C : Core b (n + 1)) (p : C.initialCap.WithMarks (Mark (n + 1)))

theorem initialFanPolygonMark_mem_finalBase_iff :
    C.initialFanPolygonMark p ∈ C.initialFanPolygon.simplex {C.finalBase.u, C.finalBase.v} ↔
      p ∈ Set.range C.finalMark := by
  have he := C.initialBase.extendPolygonMark_mem_oldSimplex_iff
    C.initialBase_mem_polygon_boundary (C.polygonMark (Nat.succ_pos n))
      {C.endpoint (Fin.last _) false, C.endpoint (Fin.last _) true} p
  rw [Finset.map_insert, Finset.map_singleton] at he
  refine he.trans ?_
  simp only [C.polygonMark_mem_active_iff]
  constructor
  · rintro ⟨a, rfl, z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl, z, rfl⟩

theorem initialFanPolygonMark_mem_finalCenter_iff :
    C.initialFanPolygonMark p ∈ C.initialFanPolygon.simplex {C.finalBase.u} ↔
      p = C.finalMark 0 := by
  have he := C.initialBase.extendPolygonMark_mem_oldSimplex_iff
    C.initialBase_mem_polygon_boundary (C.polygonMark (Nat.succ_pos n))
      {C.endpoint (Fin.last _) false} p
  rw [Finset.map_singleton] at he
  refine he.trans ?_
  simp only [C.polygonMark_mem_center_iff, exists_eq_right, finalMark]

end Core

namespace FanCap

variable {b : ℕ} {M : Type} (F : FanCap b) (base : unitInterval → M)

theorem inr_mem_range_spokeMark (i : Fin (F.J - 1)) (z : Set.Ioc (0 : ℝ) 1) :
    (.inr (i, z) : F.WithMarks M) ∈ Set.range (F.spokeMark base i.val) := by
  refine ⟨⟨z.val, Set.Ioc_subset_Icc_self z.property⟩, ?_⟩
  rw [spokeMark, dite_eq_left ⟨i.isLt, z.property.1⟩]

namespace Base

variable {X : Type} [DecidableEq X] {F : FanCap b} {G : WeightedGraph X}
    (B : F.Base G) {P : Polygon X} (h : s(B.u, B.v) ∈ P.boundary)

theorem mem_simplex_of_fanInclusion_mem {x : P.vertices → ℝ} {t : Finset (F.WithFan X)}
    {s : Finset X} (hx : B.fanInclusion h x ∈ (B.fanPolygon h).simplex t)
    (hs : ∀ a, Sum.inl a ∈ t → a ∈ s) : x ∈ P.simplex s := by
  apply (B.fanInclusion_mem_simplex_iff h s).mp
  refine ⟨hx.1, hx.2.1, ?_⟩
  rintro ⟨a | i, hv⟩ ha
  · exact hx.2.2 _ (fun ht => ha (Finset.mem_map.mpr ⟨a, hs a ht, rfl⟩))
  · exact B.fanInclusion_apply_tip h x i

theorem eq_or_succ_of_inr_mem_fanFace {i k : Fin (F.J - 1)} (hi : Sum.inr i ∈ B.fanFace k) :
    i.val = k.val ∨ i.val = k.val + 1 := by
  unfold fanFace nextRim at hi
  split at hi <;> simp [Fin.ext_iff] at hi <;> omega

variable {φ : M → P.vertices → ℝ} {base : unitInterval → M}

theorem extendPolygonMark_mem_fanFace_iff
    (hcenter : ∀ a, φ a ∈ P.simplex {B.u} ↔ a = base 0)
    (hside : ∀ a, φ a ∈ P.simplex {B.u, B.v} ↔ a ∈ Set.range base)
    (hbase : ∀ z, φ (base z) = lineMap
      (P.vertex ⟨B.u, (edge_vertices (P.boundary_subset_edges h)).2.1⟩)
      (P.vertex ⟨B.v, (edge_vertices (P.boundary_subset_edges h)).2.2⟩) z.val)
    (k : Fin (F.J - 1)) (p : F.WithMarks M) :
    B.extendPolygonMark h φ p ∈ (B.fanPolygon h).simplex (B.fanFace k) ↔
      p ∈ Set.range (F.spokeMark base k.val) ∪ Set.range (F.spokeMark base (k.val + 1)) := by
  constructor
  · intro hp
    rcases p with a | ⟨i, z⟩
    · rcases F.rimIndex_cases k with ⟨j, hkj⟩ | rfl
      · have ha := (hcenter a).mp (B.mem_simplex_of_fanInclusion_mem h hp
          (by simp [fanFace, B.nextRim_of_succ hkj]))
        exact .inl ⟨0, by simp [spokeMark, ha]⟩
      · obtain ⟨w, rfl⟩ := (hside a).mp (B.mem_simplex_of_fanInclusion_mem h hp
          (by simp [fanFace]))
        have := F.lastRimIndex_spec
        have hlast : ¬ F.lastRimIndex.val + 1 < F.J - 1 := by omega
        exact .inr ⟨w, by simp [spokeMark, hlast]⟩
    · have hi := B.tip_mem_of_extendPolygonMark_mem_simplex h φ hp
      have hm := F.inr_mem_range_spokeMark base i z
      rcases B.eq_or_succ_of_inr_mem_fanFace hi with he | he
      · exact .inl (he ▸ hm)
      · exact .inr (he ▸ hm)
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact B.fanPolygonMark_mem_fanFace h (B.fanInclusion_base h hbase) k (.inl rfl) z
    · exact B.fanPolygonMark_mem_fanFace h (B.fanInclusion_base h hbase) k (.inr rfl) z

end Base

theorem leg_or_reverse_of_mem_spokes (A : Faces M) (k : Fin (F.J - 1)) {p q : F.WithMarks M}
    (hp : p ∈ Set.range (F.spokeMark base k.val) ∪ Set.range (F.spokeMark base (k.val + 1)))
    (hq : q ∈ Set.range (F.spokeMark base k.val) ∪ Set.range (F.spokeMark base (k.val + 1))) :
    ∃ D, F.Leg base A p q D ∨ F.Leg base A q p D := by
  rcases hp with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> rcases hq with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ⟨_, .inl (.fan _ _ (.inl rfl) (by omega) z w)⟩
  · exact ⟨_, .inl (.fan _ _ (.inr rfl) (by omega) z w)⟩
  · exact ⟨_, .inr (.fan _ _ (.inr rfl) (by omega) w z)⟩
  · exact ⟨_, .inl (.fan _ _ (.inl rfl) (by omega) z w)⟩

end FanCap

namespace Core

variable {b n : ℕ} (C : Core b (n + 1))

theorem cappedPolygonMark_mem_initialFanFace_iff (k : Fin (C.initialCap.J - 1))
    (p : C.CappedMark) :
    C.cappedPolygonMark p ∈
        C.cappedPolygon.simplex ((C.initialBase.fanFace k).map Function.Embedding.inl) ↔
      ∃ a, p = .inl a ∧ a ∈ Set.range (C.initialCap.spokeMark (C.mark 0) k.val) ∪
        Set.range (C.initialCap.spokeMark (C.mark 0) (k.val + 1)) := by
  have he := C.initialBase.extendPolygonMark_mem_fanFace_iff C.initialBase_mem_polygon_boundary
    (C.polygonMark_mem_center_iff (Nat.succ_pos n) 0)
    (C.polygonMark_mem_active_iff (Nat.succ_pos n) 0)
    (C.polygonMark_mark (Nat.succ_pos n) 0) k
  exact (C.finalBase.extendPolygonMark_mem_oldSimplex_iff C.finalBase_mem_fanPolygon_boundary
    C.initialFanPolygonMark (C.initialBase.fanFace k) p).trans
      (exists_congr fun a => and_congr_right fun _ => he a)

theorem cappedPolygonMark_mem_finalFanFace_iff (k : Fin (C.finalCap.J - 1)) (p : C.CappedMark) :
    C.cappedPolygonMark p ∈ C.cappedPolygon.simplex (C.finalBase.fanFace k) ↔
      p ∈ Set.range (C.finalCap.spokeMark C.finalMark k.val) ∪
        Set.range (C.finalCap.spokeMark C.finalMark (k.val + 1)) :=
  C.finalBase.extendPolygonMark_mem_fanFace_iff C.finalBase_mem_fanPolygon_boundary
    C.initialFanPolygonMark_mem_finalCenter_iff C.initialFanPolygonMark_mem_finalBase_iff
    C.initialFanPolygonMark_finalMark k p

variable {p q : C.CappedMark}

theorem cappedLeg_or_reverse_of_mem_face {f : Finset C.CappedVertex}
    (hf : f ∈ C.cappedPolygon.faces)
    (hp : C.cappedPolygonMark p ∈ C.cappedPolygon.simplex f)
    (hq : C.cappedPolygonMark q ∈ C.cappedPolygon.simplex f) :
    ∃ D, C.cappedFaces.leg p q D ∨ C.cappedFaces.leg q p D := by
  rcases (C.finalBase.mem_fanPolygon_faces_iff C.finalBase_mem_fanPolygon_boundary f).mp hf with
    ⟨k, rfl⟩ | hf
  · rw [C.cappedPolygonMark_mem_finalFanFace_iff] at hp hq
    exact C.finalCap.leg_or_reverse_of_mem_spokes C.finalMark C.initialFaces k hp hq
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hf
  rcases (C.initialBase.mem_fanPolygon_faces_iff C.initialBase_mem_polygon_boundary g).mp hg with
    ⟨k, rfl⟩ | hg
  · obtain ⟨a, rfl, ha⟩ := (C.cappedPolygonMark_mem_initialFanFace_iff k p).mp hp
    obtain ⟨c, rfl, hc⟩ := (C.cappedPolygonMark_mem_initialFanFace_iff k q).mp hq
    obtain ⟨D, hl | hl⟩ := C.initialCap.leg_or_reverse_of_mem_spokes (C.mark 0) C.faces k ha hc
    · exact ⟨D, .inl (FanCap.Leg.old hl)⟩
    · exact ⟨D, .inr (FanCap.Leg.old hl)⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hg
  change _ ∈ C.cappedPolygon.simplex
    ((s.map Function.Embedding.inl).map Function.Embedding.inl) at hp hq
  rw [Finset.map_map] at hp hq
  exact C.cappedLeg_or_reverse_of_mem_coreFace hs hp hq

theorem cappedTravel_of_mem_face {f : C.cappedPolygon.faces}
    (hp : C.cappedPolygonMark p ∈ C.cappedPolygon.simplex f.val)
    (hq : C.cappedPolygonMark q ∈ C.cappedPolygon.simplex f.val) :
    C.cappedFaces.Travel p q
      (dist (C.cappedPolygon.develop C.cappedPlacement (C.cappedPolygonMark p))
        (C.cappedPolygon.develop C.cappedPlacement (C.cappedPolygonMark q))) :=
  C.cappedPolygon_realizesMarks.travel_of_leg_or_reverse
    (C.cappedLeg_or_reverse_of_mem_face f.property hp hq)

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
