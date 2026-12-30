module

public import DelaunayDirect.DelaunayCompletion.ExchangeCircuit

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open IndexedFaces CapIndex

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)}
  {b : ℕ} {V : ℤ → ι} {m : ℤ → ℕ} {i : ℤ} {s : ℕ}
  {D : CapBoundary b} {h : ℝ} {φ : ℤ → ℝ} {f : ℤ → ℕ → ι} {P Q R : ι → Pt}

namespace CapFamily

section Allocation

variable (e : ℕ ↪ {x // x ∉ vertices F})

def label (V : ℤ → ι) (m : ℤ → ℕ) (i : ℤ) (s : ℕ) : ι :=
  if s = 0 then V i else if s < 2 * m i then (e (slot m (i, s))).val else V (i + 1)

theorem base_label (V : ℤ → ι) (hm : 0 < m i) :
    base m (label e V m) i = (V i, V (i + 1)) := by
  simp [base, label, hm.ne']

theorem label_fresh (V : ℤ → ι) (hs : s ∈ fresh (m i)) :
    label e V m i s = (e (slot m (i, s))).val := by
  obtain ⟨h₀, hlt⟩ := Finset.mem_Ioo.mp hs
  rw [label, ite_eq_right h₀.ne', ite_eq_left hlt]

theorem label_injOn (m : ℤ → ℕ) (side : Exposed F (V i) (V (i + 1))) :
    Set.InjOn (label e V m i) (Set.Icc 0 (2 * m i)) := by
  rintro s ⟨_, hs⟩ t ⟨_, ht⟩ he
  have hx (r : ℕ) : (e r).val ≠ V i := fun h => (e r).property (h.symm ▸ side.ends.1)
  have hy (r : ℕ) : (e r).val ≠ V (i + 1) := fun h => (e r).property (h.symm ▸ side.ends.2)
  unfold label at he
  split_ifs at he
  · omega
  · exact (hx _ he.symm).elim
  · exact (side.ne he).elim
  · exact (hx _ he).elim
  · exact Nat.add_left_cancel (e.injective (Subtype.ext he))
  · exact (hy _ he).elim
  · exact (side.ne he.symm).elim
  · exact (hy _ he.symm).elim
  · omega

theorem label_family (old : CyclicBoundary F b V)
    (pos : ∀ i ∈ Finset.Ico (0 : ℤ) b, 0 < m i) :
    CapFamily F (Finset.Ico (0 : ℤ) b) m (label e V m) := by
  have ends := fun i hi => base_label e V (pos i hi)
  refine ⟨pos, fun i _ => label_injOn e m (old.exposed i), ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hx, hy⟩ := Prod.mk.inj (ends i hi)
    rw [hx, hy]
    exact old.exposed i
  · intro i hi j hj he
    exact old.sides.injOn hi hj ((ends i hi).symm.trans (he.trans (ends j hj)))
  · intro i hi
    apply disjoint_fresh
    intro s hs
    rw [label_fresh e V hs]
    exact (e _).property
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hxj
    rw [label_fresh e V ht, label_fresh e V hs] at he
    have hp := mem_stepIndices.mpr ⟨hi, (Finset.mem_Ioo.mp hs).2⟩
    have hq := mem_stepIndices.mpr ⟨hj, (Finset.mem_Ioo.mp ht).2⟩
    have hslot := e.injective (Subtype.ext he.symm)
    exact hij (Prod.mk.inj ((slot_bijOn b m).injOn hp hq hslot)).1

end Allocation

theorem exists_labels [Infinite ι] (old : CyclicBoundary F b V)
    (pos : ∀ i ∈ Finset.Ico (0 : ℤ) b, 0 < m i) :
    ∃ f, CapFamily F (Finset.Ico (0 : ℤ) b) m f ∧
      ∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1)) := by
  let e : ℕ ↪ {x // x ∉ vertices F} := (vertices F).finite_toSet.infinite_compl.natEmbedding _
  exact ⟨label e V m, label_family e old pos, fun i hi => base_label e V (pos i hi)⟩

theorem extend_slots {κ α : Type*} {S : Finset κ} {m : κ → ℕ} {f : κ → ℕ → ι}
    (c : CapFamily F S m f) (P : ι → α) (g : ∀ i, i ∈ S → ℕ → α)
    (ends : ∀ i (hi : i ∈ S), g i hi 0 = P (f i 0) ∧ g i hi (2 * m i) = P (f i (2 * m i))) :
    ∃ Q : ι → α, Set.EqOn Q P (vertices F) ∧
      ∀ i (hi : i ∈ S), ∀ s ≤ 2 * m i, Q (f i s) = g i hi s := by
  let T := {p : κ × ℕ // p.1 ∈ S ∧ p.2 ∈ fresh (m p.1)}
  let index : T → ι := fun p => f p.val.1 p.val.2
  let value : T → α := fun p => g p.val.1 p.property.1 p.val.2
  have inj : Function.Injective index := by
    rintro ⟨⟨i, s⟩, hi, hs⟩ ⟨⟨j, t⟩, hj, ht⟩ he
    obtain ⟨hij, hst⟩ := c.eq_of_fresh_slot hi hj hs (Finset.mem_Ioo.mp ht).2.le he
    exact Subtype.ext (Prod.ext hij hst)
  let Q := Function.extend index value P
  have keep : Set.EqOn Q P (vertices F) := by
    intro x hx
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨p, rfl⟩
    exact c.fresh_old p.property.1 _ p.property.2 hx
  refine ⟨Q, keep, fun i hi s hs => ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | h₀
  · exact (keep (c.exposed i hi).ends.1).trans (ends i hi).1.symm
  rcases hs.eq_or_lt with rfl | hlt
  · exact (keep (c.exposed i hi).ends.2).trans (ends i hi).2.symm
  · exact inj.extend_apply value P ⟨(i, s), hi, Finset.mem_Ioo.mpr ⟨h₀, hlt⟩⟩

section Placement

variable (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
  (ends : ∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1)))
  (ha : D.Admissible h m φ)
  (vec : ∀ i ∈ Finset.Ico (0 : ℤ) b, P (V (i + 1)) - P (V i) = D.L i • unitDir (D.α i))
include c ends

theorem positioned_iff (keep : Set.EqOn Q P (vertices F)) :
    Positioned ha f Q ↔ ∀ i (hi : i ∈ Finset.Ico (0 : ℤ) b), ∀ s ≤ 2 * m i,
      Q (f i s) = (ha.straightCap i (P (V i)) (P (V (i + 1))) (vec i hi)).path s := by
  have old (i : ℤ) (hi : i ∈ Finset.Ico (0 : ℤ) b) :
      Q (f i 0) = P (V i) ∧ Q (f i (2 * m i)) = P (V (i + 1)) := by
    obtain ⟨hx, hy⟩ := Prod.mk.inj (ends i hi)
    rw [keep (c.exposed i hi).ends.1, keep (c.exposed i hi).ends.2, hx, hy]
    exact ⟨rfl, rfl⟩
  have baseVec (i : ℤ) (hi : i ∈ Finset.Ico (0 : ℤ) b) :
      Q (f i (2 * m i)) - Q (f i 0) = D.L i • unitDir (D.α i) := by
    rw [(old i hi).1, (old i hi).2, vec i hi]
  have same (i : ℤ) (hi : i ∈ Finset.Ico (0 : ℤ) b) :
      ha.straightCap i (Q (f i 0)) (Q (f i (2 * m i))) (baseVec i hi) =
        ha.straightCap i (P (V i)) (P (V (i + 1))) (vec i hi) := by
    congr 1
    · exact (old i hi).1
    · exact (old i hi).2
  constructor
  · intro place i hi s hs
    rw [← same i hi]
    exact place.path i hi s hs
  · intro path
    refine ⟨baseVec, fun i hi s hs => ?_⟩
    rw [same i hi]
    exact path i hi s hs

include vec in
theorem exists_positioned :
    ∃ Q, Set.EqOn Q P (vertices F) ∧ Positioned ha f Q := by
  let C := fun i hi => ha.straightCap i (P (V i)) (P (V (i + 1))) (vec i hi)
  have endpoints (i : ℤ) (hi : i ∈ Finset.Ico (0 : ℤ) b) :
      (C i hi).path 0 = P (f i 0) ∧ (C i hi).path (2 * m i) = P (f i (2 * m i)) := by
    obtain ⟨hx, hy⟩ := Prod.mk.inj (ends i hi)
    rw [hx, hy]
    exact ⟨(C i hi).path_endpoints.1, (C i hi).path_endpoints.2.2⟩
  obtain ⟨Q, keep, path⟩ := c.extend_slots P (fun i hi => (C i hi).path) endpoints
  exact ⟨Q, keep, (c.positioned_iff ends ha vec keep).mpr path⟩

include vec in
theorem positioned_unique (hq : Set.EqOn Q P (vertices F)) (q : Positioned ha f Q)
    (hr : Set.EqOn R P (vertices F)) (r : Positioned ha f R) :
    Set.EqOn Q R (vertices (capped F (Finset.Ico (0 : ℤ) b) m f)) := by
  rw [c.vertices_capped (Finset.Subset.refl _)]
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (hq hx).trans (hr hx).symm
  obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  have hle := (Finset.mem_Ioo.mp hs).2.le
  exact ((c.positioned_iff ends ha vec hq).mp q i hi s hle).trans
    ((c.positioned_iff ends ha vec hr).mp r i hi s hle).symm

end Placement
end CapFamily

open CapFamily SortingRun

namespace IndexedFaces

theorem SortedBoundary.of_eqOn {M : ℕ} {β : ℤ → ℝ} {rs : List ℤ} {t : ExchangeState ι}
    (sorted : SortedBoundary F Q b M h β rs t) (keep : Set.EqOn Q P (vertices F)) :
    SortedBoundary F P b M h β rs t :=
  { sorted with
    retains := { sorted.retains with positions := sorted.retains.positions.trans keep } }

namespace DiskCircuit

variable [Infinite ι] (d : DiskCircuit F b V) (ha : D.Admissible h m φ)
  (vec : ∀ i ∈ Finset.Ico (0 : ℤ) b, P (V (i + 1)) - P (V i) = D.L i • unitDir (D.α i))
include d ha vec

theorem exists_positioned_family :
    ∃ f Q, CapFamily F (Finset.Ico (0 : ℤ) b) m f ∧
      (∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1))) ∧
      Set.EqOn Q P (vertices F) ∧ Positioned ha f Q := by
  obtain ⟨f, c, ends⟩ := exists_labels d.boundary (fun i _ => (ha.side i).count_pos)
  obtain ⟨Q, keep, place⟩ := c.exists_positioned ends ha vec
  exact ⟨f, Q, c, ends, keep, place⟩

theorem scan_sorted_disk :
    let M := start m b
    let β := initialArg b m D.α φ
    let rs := scanSlots M β (M * (M - 1))
    ∃ f Q ws, CapFamily F (Finset.Ico (0 : ℤ) b) m f ∧
      (∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1))) ∧
      Set.EqOn Q P (vertices F) ∧ Positioned ha f Q ∧
      let s := cappedState F b m f Q
      let t := s.run M rs ws
      FreshIndices s.faces rs ws ∧ DiskCircuit t.faces M t.V ∧ SortedBoundary F P b M h β rs t := by
  intro M β rs
  obtain ⟨f, Q, c, ends, keep, place⟩ := d.exists_positioned_family ha vec
  obtain ⟨ws, fresh, disk, sorted⟩ := place.scan_sorted_disk c d ends
  exact ⟨f, Q, ws, c, ends, keep, place, fresh, disk, sorted.of_eqOn keep⟩

end DiskCircuit
end IndexedFaces
end DelaunayDirect.DelaunayCompletion
