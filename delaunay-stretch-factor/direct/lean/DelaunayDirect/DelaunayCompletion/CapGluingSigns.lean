module

public import DelaunayDirect.DelaunayCompletion.PositionedCapSigns

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Real
open scoped EuclideanGeometry

namespace IndexedFaces

variable {ι : Type*} {F G : Finset (ι × ι × ι)} {Q : ι → Pt} {x y z a b : ι}

def BoundaryAcute (F : Finset (ι × ι × ι)) (Q : ι → Pt) : Prop :=
  ∀ ⦃x y z⦄, Exposed F x y → Incident F x y z → ∠ (Q x) (Q z) (Q y) ∈ Set.Ioo 0 (π / 2)

theorem Incident.mono (h : Incident F x y z) (hs : F ⊆ G) : Incident G x y z :=
  h.imp (fun ht => hs ht) (Or.imp (fun ht => hs ht) (fun ht => hs ht))

theorem Exposed.exists_incident (e : Exposed F x y) : ∃ z, Incident F x y z :=
  exists_incident_iff.mpr e.unique.exists

theorem Exposed.no_reverse_incident (e : Exposed F x y) : ¬ Incident F y x z := by
  intro h
  obtain ⟨t, ht, he, _⟩ := h.stored
  exact e.no_reverse t ht he

theorem Exposed.incident_iff_of_subset (e : Exposed F x y) (hs : F ⊆ G)
    (hu : UniqueTraversals G) : Incident G x y z ↔ Incident F x y z := by
  refine ⟨fun hz => ?_, fun h => h.mono hs⟩
  obtain ⟨w, hw⟩ := e.exists_incident
  rwa [hz.unique (hw.mono hs) hu]

variable [DecidableEq ι]

theorem Incident.pair_mem (h : Incident F x y z) : {x, y} ∈ simplices F := by
  obtain ⟨t, ht, he, _⟩ := h.stored
  exact he.pair_mem ht

theorem FaceSigns.eq_of_pair_subset (s : FaceSigns F Q) (h : Incident F x y z)
    (e : Exposed F a b) (hs : ({x, y} : Finset ι) ⊆ {a, b}) : x = a ∧ y = b := by
  have hne : x ≠ y := fun he => ne_of_orient_ne_zero (s.incident_pos h).ne' (congrArg Q he)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton] at hs
  rcases hs with ⟨rfl | rfl, rfl | rfl⟩
  · exact (hne rfl).elim
  · exact ⟨rfl, rfl⟩
  · exact (e.no_reverse_incident h).elim
  · exact (hne rfl).elim

theorem incident_union_iff :
    Incident (F ∪ G) x y z ↔ Incident F x y z ∨ Incident G x y z := by
  simp only [Incident, Finset.mem_union]
  tauto

theorem UniqueTraversals.union (hF : UniqueTraversals F) (hG : UniqueTraversals G)
    (apart : ∀ ⦃x y z w⦄, Incident F x y z → Incident G x y w → False) :
    UniqueTraversals (F ∪ G) := by
  intro x y t u ht hu et eu
  rcases Finset.mem_union.mp ht with ht | ht <;> rcases Finset.mem_union.mp hu with hu | hu
  · exact hF ht hu et eu
  · obtain ⟨_, hz⟩ := et.incident ht
    obtain ⟨_, hw⟩ := eu.incident hu
    exact (apart hz hw).elim
  · obtain ⟨_, hz⟩ := eu.incident hu
    obtain ⟨_, hw⟩ := et.incident ht
    exact (apart hz hw).elim
  · exact hG ht hu et eu

theorem FaceSigns.union (s : FaceSigns F Q) (t : FaceSigns G Q)
    (apart : ∀ ⦃x y z w⦄, Incident F x y z → Incident G x y w → False)
    (cross : ∀ ⦃x y z w⦄, Incident F x y z → Incident G y x w →
      ∠ (Q x) (Q z) (Q y) + ∠ (Q y) (Q w) (Q x) ≤ π) :
    FaceSigns (F ∪ G) Q where
  unique := s.unique.union t.unique apart
  positive u hu := (Finset.mem_union.mp hu).elim (s.positive u) (t.positive u)
  fold := by
    intro x y z w hz hw
    rcases incident_union_iff.mp hz with hz | hz <;> rcases incident_union_iff.mp hw with hw | hw
    · exact s.fold hz hw
    · exact cross hz hw
    · rw [add_comm]
      exact cross hw hz
    · exact t.fold hz hw

end IndexedFaces

open IndexedFaces

namespace CapIndex

variable {ι : Type*} [DecidableEq ι] {G : Finset (ι × ι × ι)} {Q : ι → Pt}
  {m : ℕ} {f : ℕ → ι} {x y z w : ι}

theorem mixed_edge (hm : 0 < m) (hn : ∀ j ∈ fresh m, f j ∉ vertices G)
    (e : Exposed G (f 0) (f (2 * m))) (s : FaceSigns G Q)
    (h : Incident G x y z) (hp : {x, y} ∈ simplices (relabel (faces m) f)) :
    x = f 0 ∧ y = f (2 * m) :=
  s.eq_of_pair_subset h e (old_subface hm hn e (subset_vertices_of_mem_simplices h.pair_mem) hp)

theorem no_common_incident (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m)))
    (hn : ∀ j ∈ fresh m, f j ∉ vertices G) (e : Exposed G (f 0) (f (2 * m)))
    (s : FaceSigns G Q) (h : Incident G x y z) (hc : Incident (relabel (faces m) f) x y w) :
    False := by
  obtain ⟨rfl, rfl⟩ := mixed_edge hm hn e s h hc.pair_mem
  exact (relabel_faces_exposed hm hf).no_reverse_incident hc

end CapIndex

open CapIndex

namespace CapFamily.Positioned

variable {ι : Type*} [DecidableEq ι] {F G : Finset (ι × ι × ι)}
  {b : ℕ} {D : CapBoundary b} {h : ℝ} {m : ℤ → ℕ} {φ : ℤ → ℝ}
  {ha : D.Admissible h m φ} {f : ℤ → ℕ → ι} {Q : ι → Pt} {i : ℤ} {z w : ι}
  (place : Positioned ha f Q) (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
  (hi : i ∈ Finset.Ico (0 : ℤ) b)

include place c hi

section Attachment

variable (e : Exposed G (f i 0) (f i (2 * m i)))
  (hn : ∀ j ∈ fresh (m i), f i j ∉ vertices G)
  (s : FaceSigns G Q)
  (angle : ∀ ⦃v⦄, Incident G (f i 0) (f i (2 * m i)) v →
    ∠ (Q (f i 0)) (Q v) (Q (f i (2 * m i))) = D.ω i)

include e angle

theorem base_strict_fold
    (hz : Incident (G ∪ relabel (faces (m i)) (f i)) (f i 0) (f i (2 * m i)) z)
    (hw : Incident (G ∪ relabel (faces (m i)) (f i)) (f i (2 * m i)) (f i 0) w) :
    ∠ (Q (f i 0)) (Q z) (Q (f i (2 * m i))) + ∠ (Q (f i (2 * m i))) (Q w) (Q (f i 0)) < π := by
  have d := relabel_faces_exposed (c.pos i hi) (c.inj i hi)
  have old := (incident_union_iff.mp hz).resolve_right d.no_reverse_incident
  have cap := (incident_union_iff.mp hw).resolve_left e.no_reverse_incident
  rw [angle old, EuclideanGeometry.angle_comm]
  exact (place.cap_closing c hi cap).2

include hn s

theorem faceSigns_union_cap : FaceSigns (G ∪ relabel (faces (m i)) (f i)) Q := by
  refine s.union (place.cap_signs c hi) (fun _ _ _ _ => no_common_incident
    (c.pos i hi) (c.inj i hi) hn e s) ?_
  intro x y z w hz hw
  have hp := hw.pair_mem
  rw [Finset.pair_comm] at hp
  obtain ⟨rfl, rfl⟩ := mixed_edge (c.pos i hi) hn e s hz hp
  exact (place.base_strict_fold c hi e angle (hz.mono Finset.subset_union_left)
    (hw.mono Finset.subset_union_right)).le

theorem attach_cap_signs (acute : BoundaryAcute G Q) :
    FaceSigns (G ∪ relabel (faces (m i)) (f i)) Q ∧
      BoundaryAcute (G ∪ relabel (faces (m i)) (f i)) Q := by
  have glued := place.faceSigns_union_cap c hi e hn s angle
  refine ⟨glued, ?_⟩
  intro x y z side hz
  rcases (exposed_union_faces_iff (c.pos i hi) (c.inj i hi) hn e).mp side with
    ⟨old, _⟩ | ⟨a, ha, rfl, rfl⟩
  · exact acute old ((old.incident_iff_of_subset Finset.subset_union_left glued.unique).mp hz)
  · have step := (exposed_relabel_faces_iff (c.pos i hi) (c.inj i hi)).mpr
      (Or.inl ⟨a, ha, rfl, rfl⟩)
    have cap := (step.incident_iff_of_subset Finset.subset_union_right glued.unique).mp hz
    exact (place.cap_forward c hi ha cap).2

end Attachment

theorem attach_single_cap_signs (hm : m i = 1) (e : Exposed G (f i 0) (f i 2))
    (hn : f i 1 ∉ vertices G) (s : FaceSigns G Q) (acute : BoundaryAcute G Q)
    (hz : Incident G (f i 0) (f i 2) z)
    (hω : ∠ (Q (f i 0)) (Q z) (Q (f i 2)) = D.ω i) :
    let H := insert (f i 1, f i 2, f i 0) G
    FaceSigns H Q ∧ BoundaryAcute H Q ∧
      ∠ (Q (f i 0)) (Q z) (Q (f i 2)) + ∠ (Q (f i 2)) (Q (f i 1)) (Q (f i 0)) < π := by
  have hy : f i (2 * m i) = f i 2 := by rw [hm, Nat.mul_one]
  have e' : Exposed G (f i 0) (f i (2 * m i)) := by rwa [hy]
  have hn' : ∀ j ∈ fresh (m i), f i j ∉ vertices G := by simp [hm, single.2, hn]
  have hz' : Incident G (f i 0) (f i (2 * m i)) z := by rwa [hy]
  have angle : ∀ ⦃v⦄, Incident G (f i 0) (f i (2 * m i)) v →
      ∠ (Q (f i 0)) (Q v) (Q (f i (2 * m i))) = D.ω i := by
    intro v hv
    rw [hv.unique hz' s.unique, hy, hω]
  have hu : G ∪ relabel (faces (m i)) (f i) = insert (f i 1, f i 2, f i 0) G := by
    rw [hm, single.1, relabel, Finset.image_singleton, Finset.union_singleton]
    rfl
  have rev : Incident (G ∪ relabel (faces (m i)) (f i)) (f i (2 * m i)) (f i 0) (f i 1) := by
    rw [hu, hy]
    exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
  have strict := place.base_strict_fold c hi e' angle (hz'.mono Finset.subset_union_left) rev
  have both := place.attach_cap_signs c hi e' hn' s angle acute
  rw [hu] at both
  rw [hy] at strict
  exact ⟨both.1, both.2, strict⟩

theorem attach_pending_signs {T : Finset ℤ} (hT : T ⊆ Finset.Ico (0 : ℤ) b) (hiT : i ∉ T)
    (s : FaceSigns (capped F T m f) Q) (acute : BoundaryAcute (capped F T m f) Q)
    (angle : ∀ ⦃v⦄, Incident F (f i 0) (f i (2 * m i)) v →
      ∠ (Q (f i 0)) (Q v) (Q (f i (2 * m i))) = D.ω i) :
    FaceSigns (capped F (insert i T) m f) Q ∧ BoundaryAcute (capped F (insert i T) m f) Q := by
  obtain ⟨e, hn⟩ := c.pending hT hi hiT
  rw [capped_insert]
  refine place.attach_cap_signs c hi e hn s ?_ acute
  intro v hv
  exact angle (((c.exposed i hi).incident_iff_of_subset subset_capped s.unique).mp hv)

end CapFamily.Positioned
end DelaunayDirect.DelaunayCompletion
