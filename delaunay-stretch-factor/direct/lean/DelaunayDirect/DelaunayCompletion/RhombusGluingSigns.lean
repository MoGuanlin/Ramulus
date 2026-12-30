module

public import DelaunayDirect.DelaunayCompletion.CapFamilySigns

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open Real
open scoped EuclideanGeometry

variable {ι : Type*} {F : Finset (ι × ι × ι)} {Q : ι → Pt} {x y z w u v p q : ι}

def StrictFold (F : Finset (ι × ι × ι)) (Q : ι → Pt) (u v : ι) : Prop :=
  ∃ p q, Incident F u v p ∧ Incident F v u q ∧
    ∠ (Q u) (Q p) (Q v) + ∠ (Q v) (Q q) (Q u) < π

theorem StrictFold.angle_lt (d : StrictFold F Q u v) (unique : UniqueTraversals F)
    (hp : Incident F u v p) (hq : Incident F v u q) :
    ∠ (Q u) (Q p) (Q v) + ∠ (Q v) (Q q) (Q u) < π := by
  obtain ⟨i, j, hi, hj, lt⟩ := d
  rwa [hp.unique hi unique, hq.unique hj unique]

namespace RhombusAttachment

structure Positioned (x y z w : ι) (Q : ι → Pt) (R : Rhombus) : Prop where
  atX : Q x = R.X
  atY : Q y = R.Y
  atZ : Q z = R.Z
  atY' : Q w = R.Y'

variable [DecidableEq ι]

theorem path_incidents (x y z w : ι) :
    Incident (faces x y z w) x w y ∧ Incident (faces x y z w) w z y :=
  ⟨Or.inl (mem_faces.mpr (Or.inl rfl)), Or.inl (mem_faces.mpr (Or.inr rfl))⟩

theorem incident_faces_iff :
    Incident (faces x y z w) u v p ↔
      (((u = y ∧ v = x) ∨ (u = z ∧ v = y)) ∧ p = w) ∨
      (((u = x ∧ v = w) ∨ (u = w ∧ v = z)) ∧ p = y) ∨
      (u = y ∧ v = w ∧ p = z) ∨ (u = w ∧ v = y ∧ p = x) := by
  simp only [Incident, mem_faces, Prod.mk.injEq]
  tauto

variable (a : RhombusAttachment F x y z w)
include a

theorem uniqueTraversals_faces : UniqueTraversals (faces x y z w) := by
  intro u v t t'
  exact a.traverses_unique

theorem interior_cases (hp : Incident (faces x y z w) u v p)
    (hq : Incident (faces x y z w) v u q) :
    (u = y ∧ v = w ∧ p = z ∧ q = x) ∨ (u = w ∧ v = y ∧ p = x ∧ q = z) := by
  have hn : ¬ Exposed (faces x y z w) u v := fun e => e.no_reverse_incident hq
  rw [a.exposed_faces_iff] at hn
  obtain ⟨left, right⟩ := path_incidents x y z w
  rcases incident_faces_iff.mp hp with ⟨cut, _⟩ | ⟨side, _⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact (hn (cut.imp_right Or.inl)).elim
  · exact (hn (Or.inr (Or.inr side))).elim
  · exact Or.inl ⟨rfl, rfl, rfl, hq.unique left.rotate a.uniqueTraversals_faces⟩
  · exact Or.inr ⟨rfl, rfl, rfl, hq.unique right.rotate.rotate a.uniqueTraversals_faces⟩

theorem mixed_edge (s : FaceSigns F Q) (hp : Incident F u v p)
    (hs : {u, v} ∈ simplices (faces x y z w)) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = z) :=
  (a.old_subface (subset_vertices_of_mem_simplices hp.pair_mem) hs).imp
    (s.eq_of_pair_subset hp a.first) (s.eq_of_pair_subset hp a.second)

theorem no_common_incident (s : FaceSigns F Q) (hp : Incident F u v p)
    (hq : Incident (faces x y z w) u v q) : False := by
  have rev : Exposed (faces x y z w) v u := by
    rw [a.exposed_faces_iff]
    rcases a.mixed_edge s hp hq.pair_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  exact rev.no_reverse_incident hq

end RhombusAttachment

namespace RhombusAttachment.Positioned

variable {R : Rhombus} (place : Positioned x y z w Q R)
include place

theorem diagonal_lt :
    ∠ (Q y) (Q z) (Q w) + ∠ (Q w) (Q x) (Q y) < π := by
  rw [place.atX, place.atY, place.atZ, place.atY', EuclideanGeometry.angle_comm R.Y' R.X,
    add_comm]
  exact R.diagonal_strict_fold

variable [DecidableEq ι] (a : RhombusAttachment F x y z w)
include a

theorem diagonal_strict_fold (hp : Incident (faces x y z w) u v p)
    (hq : Incident (faces x y z w) v u q) :
    ∠ (Q u) (Q p) (Q v) + ∠ (Q v) (Q q) (Q u) < π := by
  rcases a.interior_cases hp hq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact place.diagonal_lt
  · rw [add_comm]
    exact place.diagonal_lt

theorem faceSigns : FaceSigns (faces x y z w) Q where
  unique := a.uniqueTraversals_faces
  positive t ht := by
    rcases mem_faces.mp ht with rfl | rfl
    · rw [place.atX, place.atY', place.atY]
      exact R.faces_pos.1
    · rw [place.atY', place.atZ, place.atY]
      exact R.faces_pos.2
  fold _ _ _ _ hp hq := (place.diagonal_strict_fold a hp hq).le

theorem strict_folds (acute : BoundaryAcute F Q) :
    let G := F ∪ faces x y z w
    StrictFold G Q x y ∧ StrictFold G Q y z ∧ StrictFold G Q y w := by
  obtain ⟨p, hp⟩ := a.first.exists_incident
  obtain ⟨q, hq⟩ := a.second.exists_incident
  have hp' := acute a.first hp
  have hq' := acute a.second hq
  rw [place.atX, place.atY] at hp'
  rw [place.atY, place.atZ] at hq'
  obtain ⟨first, second⟩ := R.attaching_strict_folds hp' hq'
  obtain ⟨left, right⟩ := path_incidents x y z w
  refine ⟨⟨p, w, hp.mono Finset.subset_union_left,
      left.rotate.rotate.mono Finset.subset_union_right, ?_⟩,
    ⟨q, w, hq.mono Finset.subset_union_left, right.rotate.mono Finset.subset_union_right, ?_⟩,
    ⟨z, x, right.rotate.rotate.mono Finset.subset_union_right,
      left.rotate.mono Finset.subset_union_right, place.diagonal_lt⟩⟩
  · rw [place.atX, place.atY, place.atY', EuclideanGeometry.angle_comm R.Y R.Y' R.X]
    exact first
  · rw [place.atY, place.atZ, place.atY', EuclideanGeometry.angle_comm R.Z R.Y' R.Y]
    exact second

theorem faceSigns_union_faces (s : FaceSigns F Q) (acute : BoundaryAcute F Q) :
    FaceSigns (F ∪ faces x y z w) Q := by
  have apart : ∀ ⦃u v p q⦄, Incident F u v p → Incident (faces x y z w) u v q → False :=
    fun _ _ _ _ => a.no_common_incident s
  have unique := s.unique.union a.uniqueTraversals_faces apart
  obtain ⟨first, second, _⟩ := place.strict_folds a acute
  refine s.union (place.faceSigns a) apart ?_
  intro u v p q hp hq
  have hs := hq.pair_mem
  rw [Finset.pair_comm] at hs
  have strict : StrictFold (F ∪ faces x y z w) Q u v := by
    rcases a.mixed_edge s hp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact first
    · exact second
  exact (strict.angle_lt unique (hp.mono Finset.subset_union_left)
    (hq.mono Finset.subset_union_right)).le

theorem attach_rhombus_signs (s : FaceSigns F Q) (acute : BoundaryAcute F Q) :
    FaceSigns (F ∪ faces x y z w) Q ∧ BoundaryAcute (F ∪ faces x y z w) Q := by
  have glued := place.faceSigns_union_faces a s acute
  obtain ⟨left, right⟩ := path_incidents x y z w
  refine ⟨glued, ?_⟩
  intro u v p side hp
  rcases a.exposed_union_faces_iff.mp side with ⟨old, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact acute old ((old.incident_iff_of_subset Finset.subset_union_left glued.unique).mp hp)
  · rw [hp.unique (left.mono Finset.subset_union_right) glued.unique,
      place.atX, place.atY, place.atY']
    exact R.boundary_acute.1
  · rw [hp.unique (right.mono Finset.subset_union_right) glued.unique,
      place.atY', place.atY, place.atZ]
    exact R.boundary_acute.2

end RhombusAttachment.Positioned

variable {M : ℕ} {h : ℝ} {β : ℤ → ℝ} {r : ℤ}

namespace LiftedBoundary

variable {V : ℤ → ι} {P : ι → Pt} (c : LiftedBoundary F M V P h β)
  (hi : Inversion β r (r + 1))

def rhombus : Rhombus where
  X := P (V r)
  Y := P (V (r + 1))
  Z := P (V (r + 2))
  h := h
  α := β r
  β := β (r + 1)
  step_pos := c.step_pos
  first := c.vector r
  second := by simpa only [show r + 1 + 1 = r + 2 by omega] using c.vector (r + 1)
  drop := (c.sorting.step hi).1

theorem positioned_rhombus [DecidableEq ι] (fresh : w ∉ vertices F) :
    RhombusAttachment.Positioned (V r) (V (r + 1)) (V (r + 2)) w
      (placeVertex r w V P) (c.rhombus hi) := by
  have a := c.boundary.attachment fresh r
  have keep := (c.attach_fresh hi fresh).1
  refine ⟨keep a.first.ends.1, keep a.first.ends.2, keep a.second.ends.2, ?_⟩
  rw [(c.rhombus hi).corner_eq]
  exact Function.update_self _ _ _

end LiftedBoundary

namespace ExchangeState

variable [DecidableEq ι] (s : ExchangeState ι) (c : LiftedBoundary s.faces M s.V s.P h β)
  (hi : Inversion β r (r + 1)) (fresh : w ∉ vertices s.faces)
include c hi fresh

theorem attach_strict_folds (acute : BoundaryAcute s.faces s.P) :
    let t := s.attach M r w
    StrictFold t.faces t.P (s.V r) (s.V (r + 1)) ∧
      StrictFold t.faces t.P (s.V (r + 1)) (s.V (r + 2)) ∧
      StrictFold t.faces t.P (s.V (r + 1)) w :=
  (c.positioned_rhombus hi fresh).strict_folds (c.boundary.attachment fresh r)
    (acute.of_eqOn (c.attach_fresh hi fresh).1)

theorem attach_signs (signs : FaceSigns s.faces s.P) (acute : BoundaryAcute s.faces s.P) :
    let t := s.attach M r w
    FaceSigns t.faces t.P ∧ BoundaryAcute t.faces t.P := by
  have keep := (c.attach_fresh hi fresh).1
  exact (c.positioned_rhombus hi fresh).attach_rhombus_signs (c.boundary.attachment fresh r)
    (signs.of_eqOn keep) (acute.of_eqOn keep)

end ExchangeState
end DelaunayDirect.DelaunayCompletion.IndexedFaces
