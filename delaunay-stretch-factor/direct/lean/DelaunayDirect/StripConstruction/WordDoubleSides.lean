import DelaunayDirect.StripConstruction.WordDoubleIncidence
import DelaunayDirect.StripConstruction.WordInterior
import DelaunayDirect.StripConstruction.WordBoundarySides

noncomputable section
namespace DelaunayDirect.StripConstruction.GroupWord

open Real
open scoped EuclideanGeometry

variable {p : GroupProfile} {n k : ℕ} {w : GroupWord p n k}
  {a b c : WordIndex n k} {t : WordIndex n k × WordIndex n k}
  {s : w.indexedHalf.Vertex × w.indexedHalf.Vertex} {o q : w.indexedHalf.Vertex}

theorem left_seam (w : GroupWord p n k) :
    w.indexedHalf.left (.fan 0) = w.indexedHalf.right (.fan 0) ∧
      w.indexedHalf.left .base = w.indexedHalf.right .base :=
  ⟨(w.indexedHalf.left_eq_right_iff _ _).mpr ⟨rfl, .inl rfl⟩,
   (w.indexedHalf.left_eq_right_iff _ _).mpr ⟨rfl, .inr rfl⟩⟩

theorem Incident.right_reverse_iff (h : w.Incident (a, b) c) (q : w.indexedHalf.Vertex) :
    w.DoubledIncident (w.indexedHalf.right b, w.indexedHalf.right a) q ↔
      (∃ d, w.Incident (b, a) d ∧ q = w.indexedHalf.right d) ∨
      ((a, b) = (.fan 0, .base) ∧ q = w.indexedHalf.left c) := by
  constructor
  · intro hq
    rcases (w.doubledIncident_iff _ _).mp hq with
      ⟨u, v, d, hd, he, rfl⟩ | ⟨u, v, d, hd, he, rfl⟩
    · simp only [Prod.mk.injEq, w.indexedHalf.right.injective.eq_iff] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inl ⟨d, hd, rfl⟩
    · obtain ⟨hab, huv⟩ := h.seam_of_right_eq_left (congrArg Prod.swap he)
      rw [huv, ← hab] at hd
      exact .inr ⟨hab, congrArg w.indexedHalf.left (hd.unique h)⟩
  · rintro (⟨d, hd, rfl⟩ | ⟨he, rfl⟩)
    · exact hd.right
    · cases he
      rw [h.unique w.seam_incidence.1]
      exact w.doubled_seam_incidence.2

theorem Incident.left_reverse_iff (h : w.Incident (a, b) c) (q : w.indexedHalf.Vertex) :
    w.DoubledIncident (w.indexedHalf.left a, w.indexedHalf.left b) q ↔
      (∃ d, w.Incident (b, a) d ∧ q = w.indexedHalf.left d) ∨
      ((a, b) = (.fan 0, .base) ∧ q = w.indexedHalf.right c) := by
  constructor
  · intro hq
    rcases (w.doubledIncident_iff _ _).mp hq with
      ⟨u, v, d, hd, he, rfl⟩ | ⟨u, v, d, hd, he, rfl⟩
    · obtain ⟨huv, hab⟩ := hd.seam_of_right_eq_left he.symm
      rw [huv, ← hab] at hd
      exact .inr ⟨hab, congrArg w.indexedHalf.right (hd.unique h)⟩
    · simp only [Prod.mk.injEq, w.indexedHalf.left.injective.eq_iff] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inl ⟨d, hd, rfl⟩
  · rintro (⟨d, hd, rfl⟩ | ⟨he, rfl⟩)
    · exact hd.left
    · cases he
      rw [h.unique w.seam_incidence.1, w.left_seam.1, w.left_seam.2]
      exact w.doubled_seam_incidence.1

theorem InteriorSums.doubled_seam_tie (hs : w.InteriorSums)
    (ho : w.DoubledIncident s o) (hq : w.DoubledIncident s.swap q)
    (he : s = (w.indexedHalf.right (.fan 0), w.indexedHalf.right .base) ∨
      s = (w.indexedHalf.right .base, w.indexedHalf.right (.fan 0))) :
    ∠ (w.indexedHalf.doubledPoint s.1) (w.indexedHalf.doubledPoint o)
        (w.indexedHalf.doubledPoint s.2) +
      ∠ (w.indexedHalf.doubledPoint s.2) (w.indexedHalf.doubledPoint q)
        (w.indexedHalf.doubledPoint s.1) = π := by
  obtain ⟨hr, hl⟩ := w.doubled_seam_incidence
  have ht := hs.seam_tie w.seam_incidence.1 w.seam_incidence.1
  rcases he with rfl | rfl
  · rw [ho.unique hr, hq.unique hl, IndexedHalf.doubledPoint_left]
    exact ht
  · rw [ho.unique hl, hq.unique hr, IndexedHalf.doubledPoint_left, add_comm]
    exact ht

theorem InteriorSums.doubled_incident_angle_sum_le (hs : w.InteriorSums)
    (ho : w.DoubledIncident s o) (hq : w.DoubledIncident s.swap q) :
    ∠ (w.indexedHalf.doubledPoint s.1) (w.indexedHalf.doubledPoint o)
        (w.indexedHalf.doubledPoint s.2) +
      ∠ (w.indexedHalf.doubledPoint s.2) (w.indexedHalf.doubledPoint q)
        (w.indexedHalf.doubledPoint s.1) ≤ π := by
  rcases (w.doubledIncident_iff s o).mp ho with
    ⟨a, b, c, h, rfl, rfl⟩ | ⟨a, b, c, h, rfl, rfl⟩
  · rcases (h.right_reverse_iff q).mp hq with ⟨d, hd, rfl⟩ | ⟨he, _⟩
    · have ht := hs.incident_angle_sum_le h hd
      simp only [IndexedHalf.doubledPoint_right]
      exact ht
    · cases he
      exact (hs.doubled_seam_tie ho hq (.inl rfl)).le
  · rcases (h.left_reverse_iff q).mp hq with ⟨d, hd, rfl⟩ | ⟨he, _⟩
    · have ht := hs.reflected_angle_sum_le h hd
      simp only [IndexedHalf.doubledPoint_left]
      exact ht
    · cases he
      exact (hs.doubled_seam_tie ho hq (.inr (Prod.ext w.left_seam.2 w.left_seam.1))).le

def DoubledBoundarySide (w : GroupWord p n k) (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex)
    (o : w.indexedHalf.Vertex) : Prop :=
  w.DoubledIncident s o ∧ ¬w.DoubledHasSide s.swap

theorem Incident.right_boundary_iff (h : w.Incident (a, b) c) :
    w.DoubledBoundarySide (w.indexedHalf.right a, w.indexedHalf.right b)
      (w.indexedHalf.right c) ↔ w.OuterSide (a, b) c := by
  rw [DoubledBoundarySide, and_iff_right h.right, w.outerSide_iff, BoundarySide, and_iff_right h]
  simp only [DoubledHasSide, Prod.swap_prod_mk, h.right_reverse_iff, exists_or]
  rw [exists_comm]
  simp [HasSide]

theorem Incident.left_boundary_iff (h : w.Incident (a, b) c) :
    w.DoubledBoundarySide (w.indexedHalf.left b, w.indexedHalf.left a)
      (w.indexedHalf.left c) ↔ w.OuterSide (a, b) c := by
  rw [DoubledBoundarySide, and_iff_right h.left, w.outerSide_iff, BoundarySide, and_iff_right h]
  simp only [DoubledHasSide, Prod.swap_prod_mk, h.left_reverse_iff, exists_or]
  rw [exists_comm]
  simp [HasSide]

theorem OuterSide.right (h : w.OuterSide t c) :
    w.DoubledBoundarySide (w.indexedHalf.right t.1, w.indexedHalf.right t.2)
      (w.indexedHalf.right c) := by
  obtain ⟨a, b⟩ := t
  exact h.boundary.1.right_boundary_iff.mpr h

theorem OuterSide.left (h : w.OuterSide t c) :
    w.DoubledBoundarySide (w.indexedHalf.left t.2, w.indexedHalf.left t.1)
      (w.indexedHalf.left c) := by
  obtain ⟨a, b⟩ := t
  exact h.boundary.1.left_boundary_iff.mpr h

theorem doubledBoundarySide_iff (w : GroupWord p n k)
    (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex) (o : w.indexedHalf.Vertex) :
    w.DoubledBoundarySide s o ↔
      (∃ a b c, w.OuterSide (a, b) c ∧ s = (w.indexedHalf.right a, w.indexedHalf.right b) ∧
        o = w.indexedHalf.right c) ∨
      (∃ a b c, w.OuterSide (a, b) c ∧ s = (w.indexedHalf.left b, w.indexedHalf.left a) ∧
        o = w.indexedHalf.left c) := by
  constructor
  · intro hb
    rcases (w.doubledIncident_iff s o).mp hb.1 with
      ⟨a, b, c, h, rfl, rfl⟩ | ⟨a, b, c, h, rfl, rfl⟩
    · exact .inl ⟨a, b, c, h.right_boundary_iff.mp hb, rfl, rfl⟩
    · exact .inr ⟨a, b, c, h.left_boundary_iff.mp hb, rfl, rfl⟩
  · rintro (⟨a, b, c, h, rfl, rfl⟩ | ⟨a, b, c, h, rfl, rfl⟩)
    · exact h.right
    · exact h.left

variable (w)

theorem doubled_boundaryEdge_iff_side (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex) :
    BoundaryEdge w.doubledFaces s ↔ w.DoubledHasSide s ∧ ¬w.DoubledHasSide s.swap := by
  constructor
  · rintro ⟨hu, hn⟩
    refine ⟨(w.doubledHasSide_iff s).mpr hu.exists, fun h => ?_⟩
    obtain ⟨f, hf, ht⟩ := (w.doubledHasSide_iff _).mp h
    exact hn f hf ht
  · rintro ⟨h, hn⟩
    exact ⟨h.existsUnique_face, fun f hf ht => hn ((w.doubledHasSide_iff _).mpr ⟨f, hf, ht⟩)⟩

theorem doubled_boundaryEdge_iff (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex) :
    BoundaryEdge w.doubledFaces s ↔ ∃ o, w.DoubledBoundarySide s o := by
  rw [w.doubled_boundaryEdge_iff_side]
  simp only [DoubledBoundarySide, exists_and_right, DoubledHasSide]

theorem doubled_boundaryEdge_iff_unique (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex) :
    BoundaryEdge w.doubledFaces s ↔ ∃! o, w.DoubledBoundarySide s o := by
  rw [w.doubled_boundaryEdge_iff]
  refine ⟨?_, ExistsUnique.exists⟩
  rintro ⟨o, ho⟩
  exact ⟨o, ho, fun _ hq => hq.1.unique ho.1⟩

theorem doubled_interior_iff (s : w.indexedHalf.Vertex × w.indexedHalf.Vertex) :
    w.indexedHalf.doubled.Adj s.1 s.2 ∧
      ¬BoundaryEdge w.doubledFaces s ∧ ¬BoundaryEdge w.doubledFaces s.swap ↔
    w.DoubledHasSide s ∧ w.DoubledHasSide s.swap := by
  rw [w.doubled_adj_iff_side, w.doubled_boundaryEdge_iff_side,
    w.doubled_boundaryEdge_iff_side, Prod.swap_swap]
  change (w.DoubledHasSide s ∨ w.DoubledHasSide s.swap) ∧ _ ↔ _
  tauto

variable {w}

theorem InteriorSums.doubled_interior (hs : w.InteriorSums)
    (ha : w.indexedHalf.doubled.Adj s.1 s.2)
    (hb : ¬BoundaryEdge w.doubledFaces s) (hr : ¬BoundaryEdge w.doubledFaces s.swap) :
    ∃! z : w.indexedHalf.Vertex × w.indexedHalf.Vertex,
      w.DoubledIncident s z.1 ∧ w.DoubledIncident s.swap z.2 ∧
      ∠ (w.indexedHalf.doubledPoint s.1) (w.indexedHalf.doubledPoint z.1)
          (w.indexedHalf.doubledPoint s.2) +
        ∠ (w.indexedHalf.doubledPoint s.2) (w.indexedHalf.doubledPoint z.2)
          (w.indexedHalf.doubledPoint s.1) ≤ π := by
  obtain ⟨⟨o, ho⟩, ⟨q, hq⟩⟩ := (w.doubled_interior_iff s).mp ⟨ha, hb, hr⟩
  refine ⟨(o, q), ⟨ho, hq, hs.doubled_incident_angle_sum_le ho hq⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, _⟩
  exact Prod.ext (hu.unique ho) (hv.unique hq)

end DelaunayDirect.StripConstruction.GroupWord
