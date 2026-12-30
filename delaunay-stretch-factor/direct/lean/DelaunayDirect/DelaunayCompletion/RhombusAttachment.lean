module

public import DelaunayDirect.DelaunayCompletion.CapIncidence
public import Mathlib.Data.Set.Card

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

variable {ι : Type*} {F : Finset (ι × ι × ι)}
  {x y z w a b : ι} {s : Finset ι} {t u : ι × ι × ι}

def Paired (F : Finset (ι × ι × ι)) (a b : ι) : Prop :=
  (∃! t, t ∈ F ∧ Traverses t a b) ∧ (∃! t, t ∈ F ∧ Traverses t b a)

theorem Paired.not_exposed (p : Paired F a b) : ¬ Exposed F a b ∧ ¬ Exposed F b a := by
  obtain ⟨t, ht, he⟩ := p.1.exists
  obtain ⟨u, hu, hr⟩ := p.2.exists
  exact ⟨fun e => e.no_reverse u hu hr, fun e => e.no_reverse t ht he⟩

variable [DecidableEq ι]

theorem Exposed.paired_union {G : Finset (ι × ι × ι)} (e : Exposed F a b) (d : Exposed G b a) :
    Paired (F ∪ G) a b :=
  ⟨e.unique_union d, by rw [Finset.union_comm]; exact d.unique_union e⟩

structure RhombusAttachment (F : Finset (ι × ι × ι)) (x y z w : ι) : Prop where
  first : Exposed F x y
  second : Exposed F y z
  fresh : w ∉ vertices F

namespace RhombusAttachment

def faces (x y z w : ι) : Finset (ι × ι × ι) := {(x, w, y), (w, z, y)}

theorem mem_faces : t ∈ faces x y z w ↔ t = (x, w, y) ∨ t = (w, z, y) := by
  rw [faces, Finset.mem_insert, Finset.mem_singleton]

theorem face_has_fresh (ht : t ∈ faces x y z w) : w ∈ corners t := by
  rcases mem_faces.mp ht with rfl | rfl <;> simp [corners]

theorem vertices_faces (x y z w : ι) : vertices (faces x y z w) = {x, y, z, w} := by
  ext i
  simp only [vertices, faces, Finset.biUnion_insert, Finset.singleton_biUnion,
    Finset.mem_union, corners, Finset.mem_insert, Finset.mem_singleton]
  tauto

variable (h : RhombusAttachment F x y z w)
include h

theorem ends_ne : x ≠ z := by
  rintro rfl
  exact h.first.asymm h.second

theorem fresh_ne : x ≠ w ∧ y ≠ w ∧ z ≠ w :=
  ⟨fun e => h.fresh (e ▸ h.first.ends.1), fun e => h.fresh (e ▸ h.first.ends.2),
    fun e => h.fresh (e ▸ h.second.ends.2)⟩

theorem disjoint_faces : Disjoint F (faces x y z w) :=
  Finset.disjoint_left.mpr fun _ ht hu =>
    h.fresh (corners_subset_vertices ht (face_has_fresh hu))

theorem retain_faces : F ⊂ F ∪ faces x y z w := by
  have ht : (x, w, y) ∈ faces x y z w := mem_faces.mpr (Or.inl rfl)
  exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
    ⟨_, Finset.mem_union_right _ ht, fun hu => Finset.disjoint_left.mp h.disjoint_faces hu ht⟩

theorem card_union_faces : (F ∪ faces x y z w).card = F.card + 2 := by
  rw [Finset.card_union_of_disjoint h.disjoint_faces, faces, Finset.card_pair]
  exact fun e => h.fresh_ne.1 (Prod.mk.inj e).1

theorem vertices_union_faces : vertices (F ∪ faces x y z w) = insert w (vertices F) := by
  have ⟨hx, hy⟩ := h.first.ends
  have hz := h.second.ends.2
  rw [vertices_union, vertices_faces]
  ext i
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem card_vertices_union_faces :
    (vertices (F ∪ faces x y z w)).card = (vertices F).card + 1 := by
  rw [h.vertices_union_faces, Finset.card_insert_of_notMem h.fresh]

theorem old_subface (hs : s ⊆ vertices F) (ht : s ∈ simplices (faces x y z w)) :
    s ⊆ {x, y} ∨ s ⊆ {y, z} := by
  have hw : w ∉ s := fun hw => h.fresh (hs hw)
  obtain ⟨t, ht, hst⟩ := mem_simplices.mp ht
  rcases mem_faces.mp ht with rfl | rfl
  · left
    intro i hi
    have hn : i ≠ w := fun e => hw (e ▸ hi)
    simpa [corners, hn] using hst hi
  · right
    intro i hi
    have hn : i ≠ w := fun e => hw (e ▸ hi)
    simpa [corners, hn, or_comm] using hst hi

theorem old_simplex_iff (hs : s ⊆ vertices F) :
    s ∈ simplices (F ∪ faces x y z w) ↔ s ∈ simplices F := by
  rw [simplices_union, Finset.mem_union]
  exact or_iff_left_of_imp fun ht =>
    (h.old_subface hs ht).elim h.first.subface_mem h.second.subface_mem

theorem simplices_inter_faces :
    simplices F ∩ simplices (faces x y z w) =
      ({x, y} : Finset ι).powerset ∪ ({y, z} : Finset ι).powerset := by
  ext s
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_powerset]
  refine ⟨fun p => h.old_subface (subset_vertices_of_mem_simplices p.1) p.2, ?_⟩
  rintro (hs | hs)
  · exact ⟨h.first.subface_mem hs, mem_simplices.mpr
      ⟨_, mem_faces.mpr (Or.inl rfl), hs.trans (by simp [Finset.insert_subset_iff, corners])⟩⟩
  · exact ⟨h.second.subface_mem hs, mem_simplices.mpr
      ⟨_, mem_faces.mpr (Or.inr rfl), hs.trans (by simp [Finset.insert_subset_iff, corners])⟩⟩

theorem realization_inter_faces :
    realization F ∩ realization (faces x y z w) = twoSides x y z := by
  rw [realization_inter, h.simplices_inter_faces, twoSides, ← simplex_pair, ← simplex_pair]
  ext p
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_union, Finset.mem_powerset, Set.mem_union]
  constructor
  · rintro ⟨s, hs | hs, hp⟩
    · exact Or.inl (simplex_mono hs hp)
    · exact Or.inr (simplex_mono hs hp)
  · rintro (hp | hp)
    · exact ⟨_, Or.inl (Finset.Subset.refl _), hp⟩
    · exact ⟨_, Or.inr (Finset.Subset.refl _), hp⟩

theorem realization_inter_diagonal :
    realization {(x, w, y)} ∩ realization {(w, z, y)} =
      segment ℝ (basisVertex y) (basisVertex w) := by
  rw [realization_singleton, realization_singleton, simplex_inter, ← simplex_pair]
  congr 1
  ext i
  have hxz := h.ends_ne
  simp only [corners, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem traverses_unique (ht : t ∈ faces x y z w) (hu : u ∈ faces x y z w)
    (et : Traverses t a b) (eu : Traverses u a b) : t = u := by
  have hxy := h.first.ne
  have hyz := h.second.ne
  have hxz := h.ends_ne
  obtain ⟨hxw, hyw, hzw⟩ := h.fresh_ne
  rcases mem_faces.mp ht with rfl | rfl <;> rcases mem_faces.mp hu with rfl | rfl <;>
    first | rfl | (simp only [Traverses] at et eu; grind)

theorem exposed_faces_iff :
    Exposed (faces x y z w) a b ↔
      (a = y ∧ b = x) ∨ (a = z ∧ b = y) ∨ (a = x ∧ b = w) ∨ (a = w ∧ b = z) := by
  have e : Exposed (faces x y z w) a b ↔
      (∃ t ∈ faces x y z w, Traverses t a b) ∧ ¬ ∃ t ∈ faces x y z w, Traverses t b a := by
    constructor
    · exact fun d => ⟨d.unique.exists, fun ⟨t, ht, he⟩ => d.no_reverse t ht he⟩
    · rintro ⟨⟨t, ht, et⟩, hn⟩
      exact ⟨⟨t, ⟨ht, et⟩, fun _ p => h.traverses_unique p.1 ht p.2 et⟩,
        fun u hu eu => hn ⟨u, hu, eu⟩⟩
  have hxy := h.first.ne
  have hyz := h.second.ne
  have hxz := h.ends_ne
  obtain ⟨hxw, hyw, hzw⟩ := h.fresh_ne
  rw [e]
  simp only [faces, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left, Traverses]
  grind

theorem paired_first : Paired (F ∪ faces x y z w) x y :=
  h.first.paired_union (h.exposed_faces_iff.mpr (Or.inl ⟨rfl, rfl⟩))

theorem paired_second : Paired (F ∪ faces x y z w) y z :=
  h.second.paired_union (h.exposed_faces_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem paired_diagonal : Paired (F ∪ faces x y z w) y w := by
  have unique {t : ι × ι × ι} {a b : ι} (ht : t ∈ faces x y z w)
      (et : Traverses t a b) (hw : a = w ∨ b = w) :
      ∃! u, u ∈ F ∪ faces x y z w ∧ Traverses u a b := by
    refine ⟨t, ⟨Finset.mem_union_right _ ht, et⟩, fun u p => h.traverses_unique ?_ ht p.2 et⟩
    apply (Finset.mem_union.mp p.1).resolve_left
    intro hu
    apply h.fresh
    apply corners_subset_vertices hu
    rcases hw with rfl | rfl
    · exact p.2.ends.1
    · exact p.2.ends.2
  exact ⟨unique (mem_faces.mpr (Or.inr rfl)) (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inr rfl),
    unique (mem_faces.mpr (Or.inl rfl)) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inl rfl)⟩

theorem old_exposed (e : Exposed F a b) (h₁ : (a, b) ≠ (x, y)) (h₂ : (a, b) ≠ (y, z)) :
    Exposed (F ∪ faces x y z w) a b := by
  apply e.union_of_pair_notMem
  intro hs
  rcases h.old_subface e.pair_subset hs with hs | hs
  · exact h₁ (e.eq_of_pair_subset h.first hs)
  · exact h₂ (e.eq_of_pair_subset h.second hs)

theorem new_sides :
    Exposed (F ∪ faces x y z w) x w ∧ Exposed (F ∪ faces x y z w) w z := by
  rw [Finset.union_comm]
  constructor
  · apply Exposed.union_of_pair_notMem (h.exposed_faces_iff.mpr (by simp))
    exact fun hp => h.fresh (subset_vertices_of_mem_simplices hp (by simp))
  · apply Exposed.union_of_pair_notMem (h.exposed_faces_iff.mpr (by simp))
    exact fun hp => h.fresh (subset_vertices_of_mem_simplices hp (by simp))

theorem exposed_union_faces_iff :
    Exposed (F ∪ faces x y z w) a b ↔
      (Exposed F a b ∧ (a, b) ≠ (x, y) ∧ (a, b) ≠ (y, z)) ∨
        (a = x ∧ b = w) ∨ (a = w ∧ b = z) := by
  constructor
  · intro e
    obtain ⟨hxy, hyx⟩ := h.paired_first.not_exposed
    obtain ⟨hyz, hzy⟩ := h.paired_second.not_exposed
    rcases e.union_cases with ho | hn
    · refine Or.inl ⟨ho, ?_, ?_⟩
      · intro he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact hxy e
      · intro he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact hyz e
    · rcases h.exposed_faces_iff.mp hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hr
      · exact (hyx e).elim
      · exact (hzy e).elim
      · exact Or.inr hr
  · rintro (⟨ho, h₁, h₂⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.old_exposed ho h₁ h₂
    · exact h.new_sides.1
    · exact h.new_sides.2

theorem sideRealization_union_faces :
    sideRealization (Exposed (F ∪ faces x y z w)) =
      sideRealization (fun a b => Exposed F a b ∧ (a, b) ≠ (x, y) ∧ (a, b) ≠ (y, z)) ∪
        twoSides x w z := by
  ext p
  simp only [sideRealization, Set.mem_ofPred_eq, h.exposed_union_faces_iff, twoSides, Set.mem_union]
  constructor
  · rintro ⟨a, b, ho | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hp⟩
    · exact Or.inl ⟨a, b, ho, hp⟩
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  · rintro (⟨a, b, ho, hp⟩ | hp | hp)
    · exact ⟨a, b, Or.inl ho, hp⟩
    · exact ⟨x, w, Or.inr (Or.inl ⟨rfl, rfl⟩), hp⟩
    · exact ⟨w, z, Or.inr (Or.inr ⟨rfl, rfl⟩), hp⟩

def stepPerm (x y z w : ι) : Equiv.Perm (ι × ι) :=
  (Equiv.swap (x, y) (x, w)).trans (Equiv.swap (y, z) (w, z))

theorem stepPerm_first : stepPerm x y z w (x, y) = (x, w) := by
  simp [stepPerm, Equiv.swap_apply_def, h.first.ne, h.fresh_ne.1]

theorem stepPerm_second : stepPerm x y z w (y, z) = (w, z) := by
  simp [stepPerm, Equiv.swap_apply_def, h.first.ne.symm]

theorem stepPerm_other (e : Exposed F a b) (h₁ : (a, b) ≠ (x, y)) (h₂ : (a, b) ≠ (y, z)) :
    stepPerm x y z w (a, b) = (a, b) := by
  have h₃ : (a, b) ≠ (x, w) := fun he => h.fresh ((Prod.mk.inj he).2 ▸ e.ends.2)
  have h₄ : (a, b) ≠ (w, z) := fun he => h.fresh ((Prod.mk.inj he).1 ▸ e.ends.1)
  rw [stepPerm, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₃,
    Equiv.swap_apply_of_ne_of_ne h₂ h₄]

theorem stepPerm_bijOn :
    Set.BijOn (stepPerm x y z w) {p | Exposed F p.1 p.2}
      {p | Exposed (F ∪ faces x y z w) p.1 p.2} := by
  refine ⟨?_, (stepPerm x y z w).injective.injOn, ?_⟩
  · rintro ⟨a, b⟩ (e : Exposed F a b)
    by_cases h₁ : (a, b) = (x, y)
    · rw [h₁, h.stepPerm_first]
      exact h.new_sides.1
    by_cases h₂ : (a, b) = (y, z)
    · rw [h₂, h.stepPerm_second]
      exact h.new_sides.2
    rw [h.stepPerm_other e h₁ h₂]
    exact h.old_exposed e h₁ h₂
  · rintro ⟨a, b⟩ (e : Exposed (F ∪ faces x y z w) a b)
    rcases h.exposed_union_faces_iff.mp e with ⟨ho, h₁, h₂⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(a, b), ho, h.stepPerm_other ho h₁ h₂⟩
    · exact ⟨(x, y), h.first, by rw [h.stepPerm_first, ha, hb]⟩
    · exact ⟨(y, z), h.second, by rw [h.stepPerm_second, ha, hb]⟩

theorem ncard_exposed :
    {p : ι × ι | Exposed (F ∪ faces x y z w) p.1 p.2}.ncard =
      {p : ι × ι | Exposed F p.1 p.2}.ncard :=
  h.stepPerm_bijOn.ncard_eq.symm

end RhombusAttachment
end DelaunayDirect.DelaunayCompletion.IndexedFaces
