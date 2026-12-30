module

public import DelaunayDirect.DelaunayCompletion.CapIncidence
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open IndexedFaces CapIndex

variable {ι κ : Type*}

def CapFamily.base (m : κ → ℕ) (f : κ → ℕ → ι) (i : κ) : ι × ι :=
  (f i 0, f i (2 * m i))

variable [DecidableEq ι]

structure CapFamily (F : Finset (ι × ι × ι)) (S : Finset κ)
    (m : κ → ℕ) (f : κ → ℕ → ι) : Prop where
  pos : ∀ i ∈ S, 0 < m i
  inj : ∀ i ∈ S, Set.InjOn (f i) (Set.Icc 0 (2 * m i))
  exposed : ∀ i ∈ S, Exposed F (f i 0) (f i (2 * m i))
  distinct : Set.InjOn (CapFamily.base m f) S
  outside : ∀ i ∈ S, Disjoint (vertices F) ((fresh (m i)).image (f i))
  separate : (S : Set κ).PairwiseDisjoint fun i => (fresh (m i)).image (f i)

namespace CapFamily

def capped (F : Finset (ι × ι × ι)) (T : Finset κ) (m : κ → ℕ) (f : κ → ℕ → ι) :=
  F ∪ T.biUnion fun i => relabel (faces (m i)) (f i)

variable {F : Finset (ι × ι × ι)} {S T U : Finset κ} {m : κ → ℕ} {f : κ → ℕ → ι}
  {i : κ} {x y : ι}

@[simp] theorem capped_empty : capped F ∅ m f = F := by simp [capped]

theorem capped_insert [DecidableEq κ] :
    capped F (insert i T) m f = capped F T m f ∪ relabel (faces (m i)) (f i) := by
  rw [capped, Finset.biUnion_insert, ← Finset.union_assoc, Finset.union_right_comm, capped]

theorem subset_capped : F ⊆ capped F T m f := Finset.subset_union_left

theorem capped_mono (h : T ⊆ U) : capped F T m f ⊆ capped F U m f :=
  Finset.union_subset_union (Finset.Subset.refl F) (Finset.biUnion_subset_biUnion_of_subset_left _ h)

variable (c : CapFamily F S m f)
include c

theorem fresh_old (hi : i ∈ S) (s : ℕ) (hs : s ∈ fresh (m i)) : f i s ∉ vertices F :=
  fun hv => Finset.disjoint_left.mp (c.outside i hi) hv (Finset.mem_image_of_mem _ hs)

theorem forward_ne_old (hi : i ∈ S) {s : ℕ} (hs : s < 2 * m i) (e : Exposed F x y) :
    (f i s, f i (s + 1)) ≠ (x, y) := by
  intro heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rcases (forward_side hs).fresh_or_closing (c.pos i hi) with hl | hr | hb
  · exact c.fresh_old hi _ hl e.ends.1
  · exact c.fresh_old hi _ hr e.ends.2
  · exact hs.ne hb.1

theorem pending (hT : T ⊆ S) (hi : i ∈ S) (hiT : i ∉ T) :
    Exposed (capped F T m f) (f i 0) (f i (2 * m i)) ∧
      ∀ s ∈ fresh (m i), f i s ∉ vertices (capped F T m f) := by
  classical
  induction T using Finset.induction_on generalizing i with
  | empty =>
    rw [capped_empty]
    exact ⟨c.exposed i hi, c.fresh_old hi⟩
  | insert j T hjT ih =>
    obtain ⟨hj, hT'⟩ := Finset.insert_subset_iff.mp hT
    rw [Finset.mem_insert, not_or] at hiT
    obtain ⟨ei, hfi⟩ := ih hT' hi hiT.2
    obtain ⟨ej, hfj⟩ := ih hT' hj hjT
    rw [capped_insert]
    refine ⟨old_exposed_union_faces (c.pos j hj) hfj ej ei
      (fun h => hiT.1 (c.distinct hi hj h)), ?_⟩
    rw [vertices_union_faces (c.pos j hj) ej]
    intro s hs hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hfi s hs hv
    · exact Finset.disjoint_left.mp (c.separate hi hj hiT.1) (Finset.mem_image_of_mem _ hs) hv

theorem paired_of_mem (hT : T ⊆ S) (hi : i ∈ T) :
    (∃! t, t ∈ capped F T m f ∧ Traverses t (f i 0) (f i (2 * m i))) ∧
    (∃! t, t ∈ capped F T m f ∧ Traverses t (f i (2 * m i)) (f i 0)) := by
  classical
  have hU := (Finset.erase_subset i T).trans hT
  obtain ⟨e, _⟩ := c.pending hU (hT hi) (Finset.notMem_erase i T)
  rw [← Finset.insert_erase hi, capped_insert]
  exact paired_base (c.pos i (hT hi)) (c.inj i (hT hi)) e

@[elab_as_elim] theorem attach_induction [DecidableEq κ]
    {P : ∀ U : Finset κ, U ⊆ S → Prop} (start : P ∅ (Finset.empty_subset S))
    (step : ∀ i U (hi : i ∈ S) (hU : U ⊆ S), i ∉ U →
      Exposed (capped F U m f) (f i 0) (f i (2 * m i)) →
      (∀ s ∈ fresh (m i), f i s ∉ vertices (capped F U m f)) →
      P U hU → P (insert i U) (Finset.insert_subset hi hU))
    (T : Finset κ) (hT : T ⊆ S) : P T hT := by
  induction T using Finset.induction_on with
  | empty => exact start
  | insert i U hiU ih =>
    obtain ⟨hi, hU⟩ := Finset.insert_subset_iff.mp hT
    obtain ⟨e, hn⟩ := c.pending hU hi hiU
    exact step i U hi hU hiU e hn (ih hU)

theorem vertices_capped (hT : T ⊆ S) :
    vertices (capped F T m f) =
      vertices F ∪ T.biUnion (fun i => (fresh (m i)).image (f i)) := by
  classical
  induction T, hT using c.attach_induction with
  | start => simp
  | step i U hi _ _ e _ ih =>
    rw [capped_insert, vertices_union_faces (c.pos i hi) e, ih, Finset.biUnion_insert,
      ← Finset.union_assoc, Finset.union_right_comm]

theorem old_simplex_capped_iff (hT : T ⊆ S) {a : Finset ι} (ha : a ⊆ vertices F) :
    a ∈ simplices (capped F T m f) ↔ a ∈ simplices F := by
  classical
  induction T, hT using c.attach_induction with
  | start => simp
  | step i U hi _ _ e hn ih =>
    rw [capped_insert]
    have hu : a ⊆ vertices (capped F U m f) := by
      rw [capped, vertices_union]
      exact ha.trans Finset.subset_union_left
    exact (old_simplex_iff (c.pos i hi) hn e hu).trans ih

theorem exposed_capped_iff (hT : T ⊆ S) :
    Exposed (capped F T m f) x y ↔
      (Exposed F x y ∧ (x, y) ∉ T.image (base m f)) ∨
        ∃ i ∈ T, ∃ s < 2 * m i, x = f i s ∧ y = f i (s + 1) := by
  classical
  induction T, hT using c.attach_induction with
  | start => simp
  | step i U hi hU _ e hn ih =>
    have keep : (∃ j ∈ U, ∃ s < 2 * m j, x = f j s ∧ y = f j (s + 1)) →
        (x, y) ≠ (f i 0, f i (2 * m i)) := by
      rintro ⟨j, hj, s, hs, rfl, rfl⟩
      exact c.forward_ne_old (hU hj) hs (c.exposed i hi)
    rw [capped_insert, exposed_union_faces_iff (c.pos i hi) (c.inj i hi) hn e, ih,
      Finset.image_insert, Finset.mem_insert, not_or, Finset.exists_mem_insert, or_and_right,
      and_iff_left_of_imp keep, and_right_comm, and_assoc, or_assoc]
    exact or_congr Iff.rfl or_comm

theorem card_capped (hT : T ⊆ S) :
    (capped F T m f).card = F.card + ∑ i ∈ T, (2 * m i - 1) := by
  classical
  induction T, hT using c.attach_induction with
  | start => simp
  | step i U hi _ hiU _ hn ih =>
    rw [capped_insert, card_union_faces (c.pos i hi) (c.inj i hi) hn, ih, Finset.sum_insert hiU,
      add_assoc, add_comm (2 * m i - 1)]

theorem card_vertices_capped (hT : T ⊆ S) :
    (vertices (capped F T m f)).card = (vertices F).card + ∑ i ∈ T, (2 * m i - 1) := by
  classical
  induction T, hT using c.attach_induction with
  | start => simp
  | step i U hi _ hiU e hn ih =>
    rw [capped_insert, card_vertices_union_faces (c.pos i hi) (c.inj i hi) hn e, ih,
      Finset.sum_insert hiU, add_assoc, add_comm (2 * m i - 1)]

theorem vertex_increment (hT : T ⊆ S) :
    ∑ i ∈ T, (2 * m i - 1) = 2 * ∑ i ∈ T, m i - T.card := by
  rw [Finset.sum_tsub_distrib, ← Finset.mul_sum, ← Finset.card_eq_sum_ones]
  intro i hi
  have := c.pos i (hT hi)
  omega

theorem exposed_all_iff (cover : ∀ x y, Exposed F x y → (x, y) ∈ S.image (base m f)) :
    Exposed (capped F S m f) x y ↔
      ∃ i ∈ S, ∃ s < 2 * m i, x = f i s ∧ y = f i (s + 1) := by
  rw [c.exposed_capped_iff (Finset.Subset.refl S)]
  exact or_iff_right_of_imp fun h => (h.2 (cover x y h.1)).elim

omit c in
theorem one_period {b : ℕ} {m : ℤ → ℕ} {f : ℤ → ℕ → ι}
    (h : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
    (cover : ∀ x y, Exposed F x y → (x, y) ∈ (Finset.Ico (0 : ℤ) b).image (base m f)) :
    let I := Finset.Ico (0 : ℤ) b
    (∀ x y, Exposed (capped F I m f) x y ↔
      ∃ i ∈ I, ∃ s < 2 * m i, x = f i s ∧ y = f i (s + 1)) ∧
    (vertices (capped F I m f)).card = (vertices F).card + (2 * ∑ i ∈ I, m i - b) := by
  intro I
  refine ⟨fun _ _ => h.exposed_all_iff cover, ?_⟩
  rw [h.card_vertices_capped (Finset.Subset.refl I), h.vertex_increment (Finset.Subset.refl I)]
  simp [I, Int.card_Ico]

end CapFamily
end DelaunayDirect.DelaunayCompletion
