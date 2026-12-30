import DelaunayDirect.StripConstruction.WordIncidence

namespace DelaunayDirect.StripConstruction

abbrev IndexedFace (V : Type*) := (V × V) × V

variable {V : Type*}

def IndexedFace.Traverses (f : IndexedFace V) (s : V × V) : Prop :=
  s = f.1 ∨ s = (f.1.2, f.2) ∨ s = (f.2, f.1.1)

def BoundaryEdge (F : Set (IndexedFace V)) (s : V × V) : Prop :=
  (∃! f, f ∈ F ∧ IndexedFace.Traverses f s) ∧
    ∀ f ∈ F, ¬IndexedFace.Traverses f s.swap

structure BoundaryAttachment (S : Set V) (F : Set (IndexedFace V)) (e : V × V) (v : V) : Prop where
  first_mem : e.1 ∈ S
  second_mem : e.2 ∈ S
  distinct : e.1 ≠ e.2
  boundary : BoundaryEdge F e.swap
  fresh : v ∉ S

inductive DiskAssembly : Set V → Set (IndexedFace V) → Prop
  | triangle {a b v : V} (hab : a ≠ b) (hbv : b ≠ v) (hva : v ≠ a) :
      DiskAssembly {a, b, v} {((a, b), v)}
  | attach {S F e v} (old : DiskAssembly S F) (step : BoundaryAttachment S F e v) :
      DiskAssembly (insert v S) (insert (e, v) F)

namespace WordIndex

variable {n k : ℕ} {e s : WordIndex n k × WordIndex n k} {v : WordIndex n k}

theorem traverses_iff :
    IndexedFace.Traverses (e, v) s ↔ ∃ o, CyclicSide e v s o := by
  simp [IndexedFace.Traverses, CyclicSide, exists_or]

def prefixVertices (r : ℕ) : Set (WordIndex n k) := {u | u.rank < r}

theorem prefixVertices_succ (v : WordIndex n k) :
    prefixVertices (v.rank + 1) = insert v (prefixVertices v.rank) := by
  ext u
  rw [Set.mem_insert_iff, ← rank_injective.eq_iff]
  change u.rank < v.rank + 1 ↔ u.rank = v.rank ∨ u.rank < v.rank
  omega

theorem prefixVertices_card (n k : ℕ) :
    prefixVertices (Fintype.card (WordIndex n k)) = (Set.univ : Set (WordIndex n k)) := by
  rw [card, Set.eq_univ_iff_forall]
  exact fun u => u.rank_lt

end WordIndex

namespace GroupWord

open WordIndex

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)
  {e d : WordIndex n k × WordIndex n k} {v u : WordIndex n k}

def halfFaces : Set (IndexedFace (WordIndex n k)) := {f | w.HalfFace f.1 f.2}

def prefixFaces (r : ℕ) : Set (IndexedFace (WordIndex n k)) :=
  {f | w.HalfFace f.1 f.2 ∧ f.2.rank < r}

theorem prefixFaces_card : w.prefixFaces (Fintype.card (WordIndex n k)) = w.halfFaces := by
  rw [card]
  exact Set.ext fun f => and_iff_left f.2.rank_lt

theorem prefixVertices_three :
    prefixVertices 3 = ({.fan 0, .base, .fan w.firstFan.succ} : Set (WordIndex n k)) := by
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← rank_injective.eq_iff]
  change u.rank < 3 ↔ u.rank = 1 ∨ u.rank = 0 ∨ u.rank = 2
  omega

theorem prefixFaces_three :
    w.prefixFaces 3 = {((.fan 0, .base), .fan w.firstFan.succ)} := by
  ext ⟨e, v⟩
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hf, hv⟩
    have hr : v.rank = 2 := le_antisymm (Nat.le_of_lt_succ hv) hf.rank_ge_two
    exact Prod.ext (hf.seam_iff.mpr hr) (rank_injective hr)
  · intro he
    rw [he]
    exact ⟨w.first_face, Nat.lt_succ_self 2⟩

variable {w}

theorem HalfFace.eq_of_rank_eq (hf : w.HalfFace e v) (hg : w.HalfFace d u)
    (hr : v.rank = u.rank) : (e, v) = (d, u) := by
  obtain rfl := rank_injective hr
  exact Prod.ext (hf.unique hg) rfl

theorem existsUnique_face_at_rank (w : GroupWord p n k) {r : ℕ} (hr : 2 ≤ r)
    (hc : r < Fintype.card (WordIndex n k)) :
    ∃! f : IndexedFace (WordIndex n k), f ∈ w.halfFaces ∧ f.2.rank = r := by
  rw [card] at hc
  obtain ⟨v, hv⟩ := (chronology n k).surjective ⟨r, hc⟩
  have h : v.rank = r := congrArg Fin.val hv
  have hns : ¬(v = .fan 0 ∨ v = .base) := by
    rintro (rfl | rfl) <;> simp only [rank, Fin.val_zero] at h <;> omega
  obtain ⟨a, b, ha⟩ := w.exists_attachment v hns
  refine ⟨(_, v), ⟨ha.oriented, h⟩, ?_⟩
  rintro ⟨d, u⟩ ⟨hd, hu⟩
  exact HalfFace.eq_of_rank_eq hd ha.oriented (hu.trans h.symm)

theorem HalfFace.prefixFaces_succ (hf : w.HalfFace e v) :
    w.prefixFaces (v.rank + 1) = insert (e, v) (w.prefixFaces v.rank) := by
  ext ⟨d, u⟩
  rw [Set.mem_insert_iff]
  change w.HalfFace d u ∧ u.rank < v.rank + 1 ↔
    (d, u) = (e, v) ∨ w.HalfFace d u ∧ u.rank < v.rank
  constructor
  · rintro ⟨hd, hu⟩
    rcases (Nat.le_of_lt_succ hu).eq_or_lt with he | hl
    · exact .inl (hd.eq_of_rank_eq hf he)
    · exact .inr ⟨hd, hl⟩
  · rintro (he | ⟨hd, hu⟩)
    · cases he
      exact ⟨hf, Nat.lt_succ_self _⟩
    · exact ⟨hd, Nat.lt_succ_of_lt hu⟩

theorem HalfFace.eq_of_traverses {s : WordIndex n k × WordIndex n k}
    (hf : w.HalfFace e v) (hs : IndexedFace.Traverses (e, v) s)
    (hg : w.HalfFace d u) (ht : IndexedFace.Traverses (d, u) s) : (e, v) = (d, u) := by
  obtain ⟨_, ho⟩ := traverses_iff.mp hs
  obtain ⟨_, hq⟩ := traverses_iff.mp ht
  obtain ⟨he, hv, _⟩ := hf.side_unique ho hg hq
  exact Prod.ext he hv

theorem HalfFace.prefix_boundary (hf : w.HalfFace e v) (hr : 3 ≤ v.rank) :
    BoundaryEdge (w.prefixFaces v.rank) e.swap := by
  have hne : e ≠ (.fan 0, .base) := fun he => (Nat.ne_of_gt hr) (hf.seam_iff.mp he)
  obtain ⟨u, ⟨hu, d, hd, hn⟩, _⟩ := hf.previous hne
  have hs : IndexedFace.Traverses (d, u) e.swap := .inr hn
  refine ⟨⟨(d, u), ⟨⟨hd, hu.le⟩, hs⟩, ?_⟩, ?_⟩
  · rintro ⟨a, x⟩ ⟨⟨ha, _⟩, ht⟩
    exact HalfFace.eq_of_traverses ha ht hd hs
  · rintro ⟨a, x⟩ ⟨ha, hx⟩ ht
    have he := HalfFace.eq_of_traverses ha ht hf (.inl rfl)
    exact hx.ne (congrArg (fun f => f.2.rank) he)

theorem HalfFace.boundaryAttachment (hf : w.HalfFace e v) (hr : 3 ≤ v.rank) :
    BoundaryAttachment (prefixVertices v.rank) (w.prefixFaces v.rank) e v :=
  ⟨hf.fresh.1, hf.fresh.2, hf.sides.1.ne, hf.prefix_boundary hr, lt_irrefl v.rank⟩

variable (w)

theorem boundaryEdge_iff (s : WordIndex n k × WordIndex n k) :
    BoundaryEdge w.halfFaces s ↔ ∃ o, w.BoundarySide s o := by
  constructor
  · rintro ⟨⟨⟨e, v⟩, ⟨hf, ht⟩, _⟩, hn⟩
    obtain ⟨o, ho⟩ := traverses_iff.mp ht
    refine ⟨o, ⟨e, v, hf, ho⟩, ?_⟩
    rintro ⟨q, d, u, hd, hq⟩
    exact hn (d, u) hd (traverses_iff.mpr ⟨q, hq⟩)
  · rintro ⟨o, ⟨e, v, hf, ho⟩, hn⟩
    have ht := traverses_iff.mpr ⟨o, ho⟩
    refine ⟨⟨(e, v), ⟨hf, ht⟩, ?_⟩, ?_⟩
    · rintro ⟨d, u⟩ ⟨hd, hu⟩
      exact HalfFace.eq_of_traverses hd hu hf ht
    · rintro ⟨d, u⟩ hd hu
      obtain ⟨q, hq⟩ := traverses_iff.mp hu
      exact hn ⟨q, d, u, hd, hq⟩

section Induction

variable (P : Set (WordIndex n k) → Set (IndexedFace (WordIndex n k)) → Prop)
    (first : P {.fan 0, .base, .fan w.firstFan.succ} {((.fan 0, .base), .fan w.firstFan.succ)})
    (step : ∀ {e v}, w.HalfFace e v → 3 ≤ v.rank →
      BoundaryAttachment (prefixVertices v.rank) (w.prefixFaces v.rank) e v →
      P (prefixVertices v.rank) (w.prefixFaces v.rank) →
      P (insert v (prefixVertices v.rank)) (insert (e, v) (w.prefixFaces v.rank)))

include first step

theorem prefixDisk_induction {r : ℕ} (hr : 3 ≤ r) (hc : r ≤ Fintype.card (WordIndex n k)) :
    P (prefixVertices r) (w.prefixFaces r) := by
  induction r, hr using Nat.le_induction with
  | base => rwa [w.prefixVertices_three, w.prefixFaces_three]
  | succ r hr ih =>
    obtain ⟨⟨e, v⟩, ⟨hf, hv⟩, _⟩ := w.existsUnique_face_at_rank (by omega : 2 ≤ r) hc
    change w.HalfFace e v at hf
    change v.rank = r at hv
    subst r
    rw [prefixVertices_succ, hf.prefixFaces_succ]
    exact step hf hr (hf.boundaryAttachment hr) (ih (Nat.le_of_succ_le hc))

theorem halfDisk_induction : P Set.univ w.halfFaces := by
  have hc : 3 ≤ Fintype.card (WordIndex n k) := by
    rw [card]
    exact (WordIndex.fan w.firstFan.succ : WordIndex n k).rank_lt
  simpa only [prefixVertices_card, w.prefixFaces_card] using
    w.prefixDisk_induction P first step hc le_rfl

end Induction

theorem firstDisk :
    DiskAssembly ({.fan 0, .base, .fan w.firstFan.succ} : Set (WordIndex n k))
      {((.fan 0, .base), .fan w.firstFan.succ)} := by
  obtain ⟨hab, hbv, hva⟩ := w.first_face.sides
  exact .triangle hab.ne hbv.ne hva.ne

theorem prefixDisk {r : ℕ} (hr : 3 ≤ r) (hc : r ≤ Fintype.card (WordIndex n k)) :
    DiskAssembly (prefixVertices r) (w.prefixFaces r) :=
  w.prefixDisk_induction DiskAssembly w.firstDisk (fun _ _ h ih => ih.attach h) hr hc

theorem halfDisk : DiskAssembly Set.univ w.halfFaces :=
  w.halfDisk_induction DiskAssembly w.firstDisk (fun _ _ h ih => ih.attach h)

theorem halfFaces_ncard : w.halfFaces.ncard = n + k * (3 * n) := by
  have count : w.halfFaces.ncard + 2 = (Set.univ : Set (WordIndex n k)).ncard := by
    apply w.halfDisk_induction (fun S F => F.ncard + 2 = S.ncard)
    · rw [Set.ncard_singleton]
      obtain ⟨hab, hbv, hva⟩ := w.first_face.sides
      exact (Set.ncard_eq_three.mpr ⟨_, _, _, hab.ne, hva.symm.ne, hbv.ne, rfl⟩).symm
    · intro d u _ _ step ih
      have hf : (d, u) ∉ w.prefixFaces u.rank := fun h => (lt_irrefl u.rank) h.2
      rw [Set.ncard_insert_of_notMem hf, Set.ncard_insert_of_notMem step.fresh]
      omega
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card, offset] at count
  omega

end GroupWord
end DelaunayDirect.StripConstruction
