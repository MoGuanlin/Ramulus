import DelaunayDirect.StripConstruction.WordHalfDisk

noncomputable section
namespace DelaunayDirect.StripConstruction

variable {V W : Type*}

namespace IndexedFace

def map (i : V ↪ W) : IndexedFace V ↪ IndexedFace W := (i.prodMap i).prodMap i

def mapRev (i : V ↪ W) : IndexedFace V ↪ IndexedFace W :=
  ((Equiv.prodComm V V).toEmbedding.trans (i.prodMap i)).prodMap i

theorem map_apply (i : V ↪ W) (f : IndexedFace V) :
    map i f = ((i f.1.1, i f.1.2), i f.2) := rfl

theorem mapRev_apply (i : V ↪ W) (f : IndexedFace V) :
    mapRev i f = ((i f.1.2, i f.1.1), i f.2) := rfl

theorem traverses_map (i : V ↪ W) (f : IndexedFace V) (s : V × V) :
    Traverses (map i f) (i s.1, i s.2) ↔ Traverses f s := by
  simp only [map_apply, Traverses, Prod.ext_iff, i.injective.eq_iff]

theorem traverses_mapRev (i : V ↪ W) (f : IndexedFace V) (s : V × V) :
    Traverses (mapRev i f) (i s.2, i s.1) ↔ Traverses f s := by
  simp only [mapRev_apply, Traverses, Prod.ext_iff, i.injective.eq_iff]
  tauto

theorem Traverses.mem_range {i : V ↪ W} {f : IndexedFace V} {s : W × W}
    (h : Traverses (map i f) s) : s.1 ∈ Set.range i ∧ s.2 ∈ Set.range i := by
  rcases h with rfl | rfl | rfl <;> exact ⟨Set.mem_range_self _, Set.mem_range_self _⟩

end IndexedFace

namespace BoundaryEdge

open IndexedFace

variable {F : Set (IndexedFace V)} {s : V × V}

private theorem transport (h : BoundaryEdge F s) (g : IndexedFace V → IndexedFace W)
    (t : W × W) (pos : ∀ f, Traverses (g f) t ↔ Traverses f s)
    (neg : ∀ f, Traverses (g f) t.swap ↔ Traverses f s.swap) :
    BoundaryEdge (g '' F) t := by
  obtain ⟨⟨f, ⟨hf, ht⟩, hu⟩, hn⟩ := h
  refine ⟨⟨g f, ⟨Set.mem_image_of_mem g hf, (pos f).mpr ht⟩, ?_⟩, ?_⟩
  · rintro _ ⟨⟨d, hd, rfl⟩, hs⟩
    exact congrArg g (hu d ⟨hd, (pos d).mp hs⟩)
  · rintro _ ⟨d, hd, rfl⟩ hs
    exact hn d hd ((neg d).mp hs)

theorem map (h : BoundaryEdge F s) (i : V ↪ W) :
    BoundaryEdge (IndexedFace.map i '' F) (i s.1, i s.2) :=
  h.transport _ _ (fun f => traverses_map i f s) (fun f => traverses_map i f s.swap)

theorem mapRev (h : BoundaryEdge F s) (i : V ↪ W) :
    BoundaryEdge (IndexedFace.mapRev i '' F) (i s.2, i s.1) :=
  h.transport _ _ (fun f => traverses_mapRev i f s) (fun f => traverses_mapRev i f s.swap)

theorem union_image_left (h : BoundaryEdge F s) (i : W ↪ V) (G : Set (IndexedFace W))
    (hs : ¬(s.1 ∈ Set.range i ∧ s.2 ∈ Set.range i)) :
    BoundaryEdge (IndexedFace.map i '' G ∪ F) s := by
  obtain ⟨⟨f, ⟨hf, ht⟩, hu⟩, hn⟩ := h
  refine ⟨⟨f, ⟨.inr hf, ht⟩, ?_⟩, ?_⟩
  · rintro d ⟨⟨a, _, rfl⟩ | hd, hd'⟩
    · exact (hs hd'.mem_range).elim
    · exact hu d ⟨hd, hd'⟩
  · rintro d (⟨a, _, rfl⟩ | hd) hd'
    · exact hs hd'.mem_range.symm
    · exact hn d hd hd'

end BoundaryEdge

theorem BoundaryAttachment.map {S : Set V} {F : Set (IndexedFace V)} {e : V × V} {v : V}
    (h : BoundaryAttachment S F e v) (i : V ↪ W) :
    BoundaryAttachment (i '' S) (IndexedFace.map i '' F) (i e.1, i e.2) (i v) := by
  refine ⟨Set.mem_image_of_mem i h.first_mem, Set.mem_image_of_mem i h.second_mem,
    i.injective.ne h.distinct, h.boundary.map i, ?_⟩
  rintro ⟨u, hu, he⟩
  exact h.fresh (i.injective he ▸ hu)

theorem DiskAssembly.map {S : Set V} {F : Set (IndexedFace V)}
    (h : DiskAssembly S F) (i : V ↪ W) :
    DiskAssembly (i '' S) (IndexedFace.map i '' F) := by
  induction h with
  | triangle hab hbv hva =>
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, Set.image_singleton]
    exact .triangle (i.injective.ne hab) (i.injective.ne hbv) (i.injective.ne hva)
  | attach _ step ih =>
    rw [Set.image_insert_eq, Set.image_insert_eq]
    exact ih.attach (step.map i)

namespace IndexedHalf

variable (H : IndexedHalf V)

theorem left_mem_range_right_iff (u : V) : H.left u ∈ Set.range H.right ↔ H.OnSeam u := by
  constructor
  · rintro ⟨v, he⟩
    exact ((H.left_eq_right_iff u v).mp he.symm).2
  · exact fun hu => ⟨u, ((H.left_eq_right_iff u u).mpr ⟨rfl, hu⟩).symm⟩

theorem range_right_inter_left :
    Set.range H.right ∩ Set.range H.left = {H.right H.top, H.right H.base} := by
  ext u
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, he⟩⟩
    obtain ⟨rfl, hs⟩ := (H.left_eq_right_iff b a).mp he
    exact hs.imp (congrArg H.right) (congrArg H.right)
  · rintro (rfl | rfl)
    · exact ⟨⟨_, rfl⟩, _, (H.left_eq_right_iff _ _).mpr ⟨rfl, .inl rfl⟩⟩
    · exact ⟨⟨_, rfl⟩, _, (H.left_eq_right_iff _ _).mpr ⟨rfl, .inr rfl⟩⟩

theorem range_right_union_left : Set.range H.right ∪ Set.range H.left = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  rintro (u | ⟨v, hv⟩)
  · exact .inl ⟨u, rfl⟩
  · exact .inr ⟨v, by simp [left, hv]⟩

theorem vertex_card_add_two [Finite V] : Nat.card H.Vertex + 2 = 2 * Nat.card V := by
  have h := Set.ncard_union_add_ncard_inter (Set.range H.right) (Set.range H.left)
  rw [H.range_right_union_left, H.range_right_inter_left, Set.ncard_univ,
    Set.ncard_pair (H.right.injective.ne H.seam.ne),
    Set.ncard_range_of_injective H.right.injective,
    Set.ncard_range_of_injective H.left.injective, ← two_mul] at h
  exact h

end IndexedHalf

namespace GroupWord

open WordIndex

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)
  {e : WordIndex n k × WordIndex n k} {v : WordIndex n k}

def rightFaces : Set (IndexedFace w.indexedHalf.Vertex) :=
  IndexedFace.map w.indexedHalf.right '' w.halfFaces

def leftFaces : Set (IndexedFace w.indexedHalf.Vertex) :=
  IndexedFace.mapRev w.indexedHalf.left '' w.halfFaces

def doubledFaces : Set (IndexedFace w.indexedHalf.Vertex) := w.rightFaces ∪ w.leftFaces

theorem rightDisk : DiskAssembly (Set.range w.indexedHalf.right) w.rightFaces := by
  simpa only [rightFaces, Set.image_univ] using w.halfDisk.map w.indexedHalf.right

theorem onSeam_iff_rank_lt_two (u : WordIndex n k) : w.indexedHalf.OnSeam u ↔ u.rank < 2 := by
  change u = .fan 0 ∨ u = .base ↔ _
  rw [← rank_injective.eq_iff, ← rank_injective.eq_iff]
  change u.rank = 1 ∨ u.rank = 0 ↔ _
  omega

variable {w}

theorem HalfFace.left_notMem_right (hf : w.HalfFace e v) :
    w.indexedHalf.left v ∉ Set.range w.indexedHalf.right := by
  rw [w.indexedHalf.left_mem_range_right_iff, w.onSeam_iff_rank_lt_two]
  exact not_lt.mpr hf.rank_ge_two

theorem HalfFace.left_incoming (hf : w.HalfFace e v) (hr : 3 ≤ v.rank) :
    ¬(w.indexedHalf.left e.1 ∈ Set.range w.indexedHalf.right ∧
      w.indexedHalf.left e.2 ∈ Set.range w.indexedHalf.right) := by
  simp only [w.indexedHalf.left_mem_range_right_iff, w.onSeam_iff_rank_lt_two]
  have := hf.rank_eq
  omega

variable (w)

theorem firstLeftAttachment :
    BoundaryAttachment (Set.range w.indexedHalf.right) w.rightFaces
      (w.indexedHalf.left .base, w.indexedHalf.left (.fan 0))
      (w.indexedHalf.left (.fan w.firstFan.succ)) := by
  have h := (w.boundaryEdge_iff (.fan 0, .base)).mpr ⟨_, w.seam_incidence⟩
  rw [(w.indexedHalf.left_eq_right_iff .base .base).mpr ⟨rfl, .inr rfl⟩,
    (w.indexedHalf.left_eq_right_iff (.fan 0) (.fan 0)).mpr ⟨rfl, .inl rfl⟩]
  exact ⟨Set.mem_range_self _, Set.mem_range_self _,
    w.indexedHalf.right.injective.ne w.halfGraph_seam.symm.ne,
    h.map w.indexedHalf.right, w.first_face.left_notMem_right⟩

variable {w}

theorem HalfFace.leftAttachment (hf : w.HalfFace e v) (hr : 3 ≤ v.rank)
    (step : BoundaryAttachment (prefixVertices v.rank) (w.prefixFaces v.rank) e v) :
    BoundaryAttachment (Set.range w.indexedHalf.right ∪ w.indexedHalf.left '' prefixVertices v.rank)
      (w.rightFaces ∪ IndexedFace.mapRev w.indexedHalf.left '' w.prefixFaces v.rank)
      (w.indexedHalf.left e.2, w.indexedHalf.left e.1) (w.indexedHalf.left v) := by
  refine ⟨.inr (Set.mem_image_of_mem _ step.second_mem),
    .inr (Set.mem_image_of_mem _ step.first_mem),
    w.indexedHalf.left.injective.ne step.distinct.symm,
    (step.boundary.mapRev w.indexedHalf.left).union_image_left w.indexedHalf.right
      w.halfFaces (hf.left_incoming hr), ?_⟩
  rintro (h | ⟨u, hu, he⟩)
  · exact hf.left_notMem_right h
  · exact step.fresh (w.indexedHalf.left.injective he ▸ hu)

variable (w)

theorem doubledDisk : DiskAssembly Set.univ w.doubledFaces := by
  let H := w.indexedHalf
  let P := fun S F => DiskAssembly (Set.range H.right ∪ H.left '' S)
    (w.rightFaces ∪ IndexedFace.mapRev H.left '' F)
  suffices h : P Set.univ w.halfFaces by
    unfold P at h
    rw [Set.image_univ, H.range_right_union_left] at h
    exact h
  apply w.halfDisk_induction P
  · unfold P
    have ht := (H.left_mem_range_right_iff (.fan 0)).mpr (.inl rfl)
    have hb := (H.left_mem_range_right_iff .base).mpr (.inr rfl)
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, Set.image_singleton,
      Set.union_insert, Set.insert_eq_of_mem (Set.mem_union_left _ ht),
      Set.union_insert, Set.insert_eq_of_mem (Set.mem_union_left _ hb),
      Set.union_singleton, Set.union_singleton]
    exact w.rightDisk.attach w.firstLeftAttachment
  · intro e v hf hr step ih
    unfold P
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.union_insert, Set.union_insert]
    exact DiskAssembly.attach ih (hf.leftAttachment hr step)

theorem faces_disjoint : Disjoint w.rightFaces w.leftFaces := by
  rw [Set.disjoint_left]
  rintro _ ⟨f, _, rfl⟩ ⟨⟨e, v⟩, hf, he⟩
  exact HalfFace.left_notMem_right hf ⟨f.2, congrArg Prod.snd he.symm⟩

theorem doubledFaces_ncard : w.doubledFaces.ncard = 2 * (n + k * (3 * n)) := by
  rw [doubledFaces, Set.ncard_union_eq w.faces_disjoint, rightFaces, leftFaces,
    Set.ncard_image_of_injective _ (IndexedFace.map w.indexedHalf.right).injective,
    Set.ncard_image_of_injective _ (IndexedFace.mapRev w.indexedHalf.left).injective,
    w.halfFaces_ncard, two_mul]

theorem doubledVertex_card : Nat.card w.indexedHalf.Vertex = 2 * (n + k * (3 * n) + 1) := by
  have h := w.indexedHalf.vertex_card_add_two
  rw [Nat.card_eq_fintype_card (α := WordIndex n k), card, offset] at h
  omega

end GroupWord
end DelaunayDirect.StripConstruction
