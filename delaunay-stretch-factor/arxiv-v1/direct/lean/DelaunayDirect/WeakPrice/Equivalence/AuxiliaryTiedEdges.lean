module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTiedBoundary
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryBudget
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Real SimpleGraph

variable {n : ℕ} (D : AuxiliaryDevelopment (n + 1)) (j : Fin (n + 1))
  (h : D.exitAngle j + D.entryAngle j = π)

@[simp] theorem map_tiedBoundary_boundarySide (z : (D.tiedDevelopment j h).boundary.Vertex) :
    Sym2.map (D.tiedBoundary j h) ((D.tiedDevelopment j h).boundary.boundarySide z) =
      D.boundary.boundarySide (D.tiedBoundary j h z) := by
  rw [BoundaryLists.boundarySide, Sym2.map_mk, D.tiedBoundary_add_one]
  rfl

@[simp] theorem map_tiedBoundary_joiningSide (k : Fin n) :
    Sym2.map (D.tiedBoundary j h) ((D.tiedDevelopment j h).boundary.joiningSide k) =
      D.boundary.joiningSide (j.succAbove k) := by
  rw [BoundaryLists.joiningSide, Sym2.map_mk, D.tiedBoundary_joinLower, D.tiedBoundary_joinUpper]
  rfl

theorem image_edges_tiedBoundary :
    (D.tiedDevelopment j h).boundary.edges.image (Sym2.map (D.tiedBoundary j h)) =
      D.boundary.edges.erase (D.boundary.joiningSide j) := by
  ext a
  rw [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases ((D.tiedDevelopment j h).boundary.mem_edges_iff b).mp hb with ⟨z, rfl⟩ | ⟨k, rfl⟩
    · rw [D.map_tiedBoundary_boundarySide]
      exact ⟨D.boundary.boundarySide_ne_joiningSide _ _, D.boundary.boundarySide_mem_edges _⟩
    · rw [D.map_tiedBoundary_joiningSide]
      exact ⟨D.boundary.joiningSide_injective.ne (Fin.succAbove_ne j k),
        D.boundary.joiningSide_mem_edges _⟩
  · rintro ⟨hne, ha⟩
    rcases (D.boundary.mem_edges_iff a).mp ha with ⟨z, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨x, rfl⟩ := (D.tiedBoundary j h).surjective z
      exact ⟨_, (D.tiedDevelopment j h).boundary.boundarySide_mem_edges x,
        D.map_tiedBoundary_boundarySide j h x⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (show i ≠ j from
        fun he => hne (congrArg D.boundary.joiningSide he))
      exact ⟨_, (D.tiedDevelopment j h).boundary.joiningSide_mem_edges k,
        D.map_tiedBoundary_joiningSide j h k⟩

theorem tiedDevelopment_mem_edges_iff (a : Sym2 (D.tiedDevelopment j h).boundary.Vertex) :
    a ∈ (D.tiedDevelopment j h).boundary.edges ↔
      Sym2.map (D.tiedBoundary j h) a ∈ D.boundary.edges ∧
      Sym2.map (D.tiedBoundary j h) a ≠ D.boundary.joiningSide j := by
  rw [← (Sym2.map.injective (D.tiedBoundary j h).injective).mem_finset_image,
    D.image_edges_tiedBoundary, Finset.mem_erase, and_comm]

theorem tiedDevelopment_adj_iff (x y : (D.tiedDevelopment j h).boundary.Vertex) :
    (D.tiedDevelopment j h).boundary.H.Adj x y ↔
      D.boundary.H.Adj (D.tiedBoundary j h x) (D.tiedBoundary j h y) ∧
      s(D.tiedBoundary j h x, D.tiedBoundary j h y) ≠ D.boundary.joiningSide j := by
  rw [BoundaryLists.adj_iff, D.tiedDevelopment_mem_edges_iff, Sym2.map_mk, D.boundary.adj_iff]

theorem tiedDevelopment_sideAdmissible_iff (f : D.boundary.Vertex → ℝ) :
    (D.tiedDevelopment j h).boundary.SideAdmissible (D.tiedDevelopment j h).develop
      (f ∘ D.tiedBoundary j h) ↔
    ∀ ⦃x y⦄, D.boundary.H.Adj x y → s(x, y) ≠ D.boundary.joiningSide j →
      |f x - f y| ≤ dist (D.develop x) (D.develop y) := by
  constructor
  · intro hf x y hxy hne
    obtain ⟨u, rfl⟩ := (D.tiedBoundary j h).surjective x
    obtain ⟨v, rfl⟩ := (D.tiedBoundary j h).surjective y
    rw [D.develop_tiedBoundary, D.develop_tiedBoundary]
    exact hf ((D.tiedDevelopment_adj_iff j h u v).mpr ⟨hxy, hne⟩)
  · intro hf x y hxy
    obtain ⟨ha, hne⟩ := (D.tiedDevelopment_adj_iff j h x y).mp hxy
    simpa only [Function.comp_apply, D.develop_tiedBoundary] using hf ha hne

theorem sideAdmissible_tiedBoundary_iff (f : D.boundary.Vertex → ℝ) :
    D.boundary.SideAdmissible D.develop f ↔
      (D.tiedDevelopment j h).boundary.SideAdmissible (D.tiedDevelopment j h).develop
        (f ∘ D.tiedBoundary j h) ∧
      |f (D.boundary.joinLower j) - f (D.boundary.joinUpper j)| ≤
        dist (D.separator j).L (D.separator j).U := by
  rw [D.tiedDevelopment_sideAdmissible_iff, ← D.develop_joinLower, ← D.develop_joinUpper]
  refine ⟨fun hf => ⟨fun _ _ ha _ => hf ha, hf (D.boundary.adj_join j)⟩, ?_⟩
  rintro ⟨hf, hj⟩ x y ha
  rcases eq_or_ne s(x, y) (D.boundary.joiningSide j) with he | hne
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hj
    · rwa [abs_sub_comm, dist_comm]
  · exact hf ha hne

theorem sideAdmissible_tiedBoundary {f : D.boundary.Vertex → ℝ}
    (hf : D.boundary.SideAdmissible D.develop f) :
    (D.tiedDevelopment j h).boundary.SideAdmissible (D.tiedDevelopment j h).develop
      (f ∘ D.tiedBoundary j h) :=
  ((D.sideAdmissible_tiedBoundary_iff j h f).mp hf).1

theorem d_H_le_tiedDevelopment (x y : (D.tiedDevelopment j h).boundary.Vertex) :
    D.boundary.d_H D.develop (D.tiedBoundary j h x) (D.tiedBoundary j h y) ≤
      (D.tiedDevelopment j h).boundary.d_H (D.tiedDevelopment j h).develop x y := by
  rw [D.boundary.d_H_le_iff_labels]
  exact fun _ hf => (D.sideAdmissible_tiedBoundary j h hf).le_d_H x y

theorem tiedDevelopment_chargeAt_of_ne (M : ℕ) {i : Fin (n + 1)} (hi : i ≠ j) :
    (D.tiedDevelopment j h).boundary.chargeAt M i =
      D.boundary.chargeAt M (j.succ.succAbove i) := by
  rw [BoundaryLists.chargeAt, D.tiedDevelopment_lowerSteps_of_ne j h hi,
    D.tiedDevelopment_upperSteps_of_ne j h hi]
  rfl

theorem charge_tiedDevelopment_add_le (M : ℕ) :
    (D.tiedDevelopment j h).boundary.charge M + 4 * M ≤ D.boundary.charge M :=
  D.boundary.charge_add_le_of_merge (D.tiedDevelopment j h).boundary M j
    (D.tiedDevelopment_lowerSteps j h) (D.tiedDevelopment_upperSteps j h)
    fun _ hi => (D.tiedDevelopment_chargeAt_of_ne j h M hi).le

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
