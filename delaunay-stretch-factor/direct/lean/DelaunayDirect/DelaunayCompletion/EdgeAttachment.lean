module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

variable {ι : Type*} {F : Finset (ι × ι × ι)} {f : ι × ι × ι} {x y z : ι}

def Traverses (f : ι × ι × ι) (x y : ι) : Prop :=
  (f.1 = x ∧ f.2.1 = y) ∨ (f.2.1 = x ∧ f.2.2 = y) ∨ (f.2.2 = x ∧ f.1 = y)

structure Exposed (F : Finset (ι × ι × ι)) (x y : ι) : Prop where
  unique : ∃! f, f ∈ F ∧ Traverses f x y
  no_reverse : ∀ f ∈ F, ¬ Traverses f y x

theorem Exposed.ne (h : Exposed F x y) : x ≠ y := by
  rintro rfl
  obtain ⟨f, hf, hs⟩ := h.unique.exists
  exact h.no_reverse f hf hs

variable [DecidableEq ι]

def corners (f : ι × ι × ι) : Finset ι := {f.1, f.2.1, f.2.2}

def vertices (F : Finset (ι × ι × ι)) : Finset ι := F.biUnion corners

def simplices (F : Finset (ι × ι × ι)) : Finset (Finset ι) :=
  F.biUnion fun f => (corners f).powerset

theorem Traverses.ends (h : Traverses f x y) : x ∈ corners f ∧ y ∈ corners f := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [corners]

theorem Exposed.ends (h : Exposed F x y) : x ∈ vertices F ∧ y ∈ vertices F := by
  obtain ⟨f, hf, hs⟩ := h.unique.exists
  exact ⟨Finset.mem_biUnion.mpr ⟨f, hf, hs.ends.1⟩, Finset.mem_biUnion.mpr ⟨f, hf, hs.ends.2⟩⟩

private theorem exposed_insert (hs : Traverses f x y) (hr : ¬ Traverses f y x)
    (hn : x ∉ vertices F ∨ y ∉ vertices F) : Exposed (insert f F) x y := by
  have only_face {g} (hg : g ∈ insert f F) (he : x ∈ corners g ∧ y ∈ corners g) : g = f := by
    refine (Finset.mem_insert.mp hg).resolve_right fun hg' => ?_
    rcases hn with hx | hy
    · exact hx (Finset.mem_biUnion.mpr ⟨g, hg', he.1⟩)
    · exact hy (Finset.mem_biUnion.mpr ⟨g, hg', he.2⟩)
  refine ⟨⟨f, ⟨Finset.mem_insert_self _ _, hs⟩, fun _ h => only_face h.1 h.2.ends⟩, ?_⟩
  intro g hg hrev
  exact hr (only_face hg hrev.ends.symm ▸ hrev)

theorem fresh_sides (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hn : z ∉ vertices F) :
    Exposed (insert (x, y, z) F) y z ∧ Exposed (insert (x, y, z) F) z x := by
  constructor
  · apply exposed_insert (Or.inr (Or.inl ⟨rfl, rfl⟩)) _ (Or.inr hn)
    simp [Traverses, hxy, hxz, hyz, hyz.symm]
  · apply exposed_insert (Or.inr (Or.inr ⟨rfl, rfl⟩)) _ (Or.inl hn)
    simp [Traverses, hxz, hxz.symm, hxy.symm, hyz]

structure Attachment (F : Finset (ι × ι × ι)) (x y z : ι) : Prop where
  exposed : Exposed F x y
  fresh : z ∉ vertices F

namespace Attachment

variable (h : Attachment F x y z)
include h

theorem distinct : x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  ⟨h.exposed.ne, fun e => h.fresh (e ▸ h.exposed.ends.1), fun e => h.fresh (e ▸ h.exposed.ends.2)⟩

theorem face_notMem : (y, x, z) ∉ F := by
  intro hf
  exact h.fresh (Finset.mem_biUnion.mpr ⟨_, hf, by simp [corners]⟩)

theorem new_sides : Exposed (insert (y, x, z) F) x z ∧ Exposed (insert (y, x, z) F) z y :=
  fresh_sides h.distinct.1.symm h.distinct.2.2 h.distinct.2.1 h.fresh

theorem vertices_insert : vertices (insert (y, x, z) F) = insert z (vertices F) := by
  have ⟨hx, hy⟩ := h.exposed.ends
  rw [vertices, Finset.biUnion_insert, ← vertices]
  ext t
  simp only [Finset.mem_union, corners, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem intersection :
    simplices F ∩ simplices {(y, x, z)} = ({x, y} : Finset ι).powerset := by
  ext s
  simp only [simplices, Finset.singleton_biUnion, Finset.mem_inter, Finset.mem_biUnion,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨f, hf, hs⟩, ht⟩ t hts
    have htz : t ≠ z := by
      rintro rfl
      exact h.fresh (Finset.mem_biUnion.mpr ⟨_, hf, hs hts⟩)
    simpa [corners, htz, or_comm] using ht hts
  · intro hs
    obtain ⟨f, hf, he⟩ := h.exposed.unique.exists
    refine ⟨⟨f, hf, hs.trans ?_⟩, hs.trans ?_⟩
    · exact Finset.insert_subset he.ends.1 (Finset.singleton_subset_iff.mpr he.ends.2)
    · simp [Finset.insert_subset_iff, corners]

end Attachment

inductive EdgeShellable : Finset (ι × ι × ι) → Prop where
  | triangle {x y z : ι} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      EdgeShellable {(x, y, z)}
  | attach {F : Finset (ι × ι × ι)} {x y z : ι} (prev : EdgeShellable F)
      (step : Attachment F x y z) : EdgeShellable (insert (y, x, z) F)

end DelaunayDirect.DelaunayCompletion.IndexedFaces
