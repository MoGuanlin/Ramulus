module

public import DelaunayDirect.DelaunayCompletion.FaceNeighborhood
import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open Function Set

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt} {x y : ι}

def vertexLink (F : Finset (ι × ι × ι)) (x : ι) : Finset ι :=
  (vertices F).filter fun y => (x, y) ∈ directedSides F

theorem mem_vertexLink : y ∈ vertexLink F x ↔ ∃ z, Incident F x y z := by
  rw [vertexLink, Finset.mem_filter, mem_directedSides, ← exists_incident_iff]
  exact and_iff_right_of_imp fun ⟨_, inc⟩ => inc.mem_vertices.2.1

theorem vertexLink_nonempty : (vertexLink F x).Nonempty ↔ x ∈ vertices F := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨_, inc⟩ := mem_vertexLink.mp hy
    exact inc.mem_vertices.1
  · intro hx
    obtain ⟨y, hy⟩ := exists_directedSide_of_vertex hx
    exact ⟨y, mem_vertexLink.mpr (exists_incident_iff.mpr (mem_directedSides.mp hy))⟩

theorem mem_vertexLink_iff_predecessor (unique : UniqueTraversals F)
    (inside : basisVertex x ∉ sideRealization (Exposed F)) :
    y ∈ vertexLink F x ↔ ∃ z, Incident F x z y := by
  rw [mem_vertexLink]
  constructor
  · rintro ⟨z, inc⟩
    obtain ⟨w, rev⟩ := inc.exists_reverse unique
      (fun ex => inside ⟨x, y, ex, left_mem_segment ℝ _ _⟩)
    exact ⟨w, rev.rotate⟩
  · rintro ⟨z, inc⟩
    exact inc.rotate.rotate.exists_reverse unique
      (fun ex => inside ⟨y, x, ex, right_mem_segment ℝ _ _⟩)

theorem link_permutation (unique : UniqueTraversals F)
    (inside : basisVertex x ∉ sideRealization (Exposed F)) :
    ∃ σ : Equiv.Perm (vertexLink F x), ∀ y z, σ y = z ↔ Incident F x y z := by
  have next (y : vertexLink F x) : ∃ z : vertexLink F x, Incident F x y z := by
    obtain ⟨z, inc⟩ := mem_vertexLink.mp y.property
    exact ⟨⟨z, (mem_vertexLink_iff_predecessor unique inside).mpr ⟨_, inc⟩⟩, inc⟩
  choose f hf using next
  have graph (y z : vertexLink F x) : f y = z ↔ Incident F x y z :=
    ⟨fun eq => eq ▸ hf y, fun inc => Subtype.ext ((hf y).unique inc unique)⟩
  have bij : Bijective f := by
    constructor
    · intro y w eq
      exact Subtype.ext ((hf y).rotate.rotate.unique
        ((graph w (f y)).mp eq.symm).rotate.rotate unique)
    · intro z
      obtain ⟨y, inc⟩ := (mem_vertexLink_iff_predecessor unique inside).mp z.property
      exact ⟨⟨y, mem_vertexLink.mpr ⟨_, inc⟩⟩, (graph _ _).mpr inc⟩
  exact ⟨Equiv.ofBijective f bij, graph⟩

structure LinkCycle (F : Finset (ι × ι × ι)) (x : ι) (n : ℕ) (V : ℕ → ι) : Prop where
  count_pos : 0 < n
  periodic : ∀ i, V (i + n) = V i
  simple : InjOn V (Iio n)
  face : ∀ i, Incident F x (V i) (V (i + 1))

variable {n : ℕ} {V : ℕ → ι}

omit [DecidableEq ι] in
theorem LinkCycle.closes (c : LinkCycle F x n V) : V n = V 0 := by
  simpa only [zero_add] using c.periodic 0

theorem LinkCycle.count_le (c : LinkCycle F x n V) : n ≤ (vertexLink F x).card := by
  rw [← Finset.card_range n, ← Finset.card_image_of_injOn
    (f := V) (s := Finset.range n) (by simpa using c.simple)]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact mem_vertexLink.mpr ⟨_, c.face i⟩

theorem FaceSigns.linkCycle_at (s : FaceSigns F P)
    (inside : basisVertex x ∉ sideRealization (Exposed F)) (hy : y ∈ vertexLink F x) :
    ∃ n V, V 0 = y ∧ LinkCycle F x n V := by
  obtain ⟨σ, graph⟩ := link_permutation s.unique inside
  let a : vertexLink F x := ⟨y, hy⟩
  refine ⟨minimalPeriod σ a, fun i => σ^[i] a, rfl,
    minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts a), ?_, ?_, ?_⟩
  · intro i
    exact congrArg Subtype.val iterate_add_minimalPeriod_eq
  · intro i hi j hj eq
    exact iterate_injOn_Iio_minimalPeriod hi hj (Subtype.ext eq)
  · intro i
    exact (graph _ _).mp (iterate_succ_apply' σ i a).symm

theorem FaceSigns.exists_linkCycle (s : FaceSigns F P) (hx : x ∈ vertices F)
    (inside : basisVertex x ∉ sideRealization (Exposed F)) :
    ∃ n V, LinkCycle F x n V := by
  obtain ⟨_, hy⟩ := vertexLink_nonempty.mpr hx
  obtain ⟨n, V, _, c⟩ := s.linkCycle_at inside hy
  exact ⟨n, V, c⟩

end DelaunayDirect.DelaunayCompletion.IndexedFaces
