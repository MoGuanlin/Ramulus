import DelaunayDirect.StripConstruction.WordTerminalMetric
import DelaunayDirect.DelaunayCompletion.IsometricCompletion

noncomputable section
namespace DelaunayDirect.LowerBridge

open StripConstruction DelaunayCompletion DelaunayCompletion.IndexedFaces
open scoped Classical

section Triangle

variable {ι : Type*} [DecidableEq ι] {a b c : ι}

private theorem triangleCircuit (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ W, DiskCircuit {(a, b, c)} 3 W := by
  have sides (x y : ι) : Exposed {(a, b, c)} x y ↔
      (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) := by
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := h.unique.exists
      rw [Finset.mem_singleton.mp ht] at he
      simpa only [Traverses, eq_comm] using he
    · intro h
      refine ⟨⟨_, ⟨Finset.mem_singleton_self _, ?_⟩, fun _ ht => Finset.mem_singleton.mp ht.1⟩, ?_⟩
      · simpa only [Traverses, eq_comm] using h
      · intro t ht
        rw [Finset.mem_singleton.mp ht]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [Traverses, hab, hbc, hca, hab.symm, hbc.symm, hca.symm]
  let W (i : ℤ) := if i % 3 = 0 then a else if i % 3 = 1 then b else c
  have slots {i : ℤ} (hi : i ∈ (Finset.Ico (0 : ℤ) (↑(3 : ℕ)) : Set ℤ)) :
      i = 0 ∨ i = 1 ∨ i = 2 := by
    have := Finset.mem_Ico.mp hi
    omega
  have simple : Set.InjOn W (Finset.Ico (0 : ℤ) (↑(3 : ℕ))) := by
    intro i hi j hj he
    rcases slots hi with rfl | rfl | rfl <;> rcases slots hj with rfl | rfl | rfl <;>
      simp [W, hab, hbc, hca, hab.symm, hbc.symm, hca.symm] at he ⊢
  refine ⟨W, ⟨by decide, ?_, ?_, simple.left_prodMk, ?_⟩, simple, le_rfl, ?_⟩
  · intro i
    simp [W, Int.add_emod_right]
  · intro i hi
    change Exposed _ (W i) (W (i + 1))
    rw [sides]
    rcases slots hi with rfl | rfl | rfl <;> norm_num [W]
  · rintro ⟨x, y⟩ hx
    rcases (sides x y).mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  · suffices sideRealization (Exposed {(a, b, c)}) = triangleSides a b c by
      rw [this]
      exact triangle_disk hab hca.symm hbc
    ext p
    simp [sideRealization, sides, triangleSides, or_and_right, exists_or, or_assoc]

private theorem attachTriangle {K : Finset (ι × ι × ι)} {m : ℕ} {W : ℤ → ι}
    (d : DiskCircuit K m W) (e : Exposed K b a) (hc : c ∉ vertices K) :
    ∃ n U, DiskCircuit (insert (c, a, b) K) n U := by
  let f (j : ℕ) := if j = 0 then b else if j = 1 then c else a
  have hbc : b ≠ c := fun h => hc (h ▸ e.ends.1)
  have hac : a ≠ c := fun h => hc (h ▸ e.ends.2)
  have inj : Set.InjOn f (Set.Icc 0 (2 * 1)) := by
    rintro i ⟨_, hi⟩ j ⟨_, hj⟩ he
    interval_cases i <;> interval_cases j <;>
      simp [f, e.ne, e.ne.symm, hbc, hbc.symm, hac, hac.symm] at he ⊢
  obtain ⟨_, _, _, hd⟩ := d.attach_cap (f := f) (m := 1) e Nat.one_pos inj
    (by simp [CapIndex.single.2, f, hc])
  rw [CapIndex.single.1, relabel, Finset.image_singleton, Finset.union_singleton] at hd
  exact ⟨_, _, hd⟩

end Triangle

variable {V : Type*}

def encode : IndexedFace V ↪ (V ⊕ ℕ) × (V ⊕ ℕ) × (V ⊕ ℕ) where
  toFun t := (.inl t.2, .inl t.1.1, .inl t.1.2)
  inj' := by
    rintro ⟨⟨a, b⟩, c⟩ ⟨⟨x, y⟩, z⟩ h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h ⊢
    exact ⟨h.2, h.1⟩

theorem encode_apply (t : IndexedFace V) :
    encode t = (.inl t.2, .inl t.1.1, .inl t.1.2) := rfl

theorem traverses_encode (t : IndexedFace V) (x y : V) :
    Traverses (encode t) (.inl x) (.inl y) ↔ t.Traverses (x, y) := by
  simp only [encode_apply, Traverses, Sum.inl.injEq,
    IndexedFace.Traverses, Prod.ext_iff, eq_comm]
  tauto

variable [Finite V] {F : Set (IndexedFace V)} {S : Set V}

def faces (F : Set (IndexedFace V)) := (Set.toFinite F).toFinset.map encode

theorem mem_faces {t : (V ⊕ ℕ) × (V ⊕ ℕ) × (V ⊕ ℕ)} :
    t ∈ faces F ↔ ∃ f ∈ F, encode f = t := by
  simp only [faces, Finset.mem_map, Set.Finite.mem_toFinset]

theorem encode_mem {t : IndexedFace V} : encode t ∈ faces F ↔ t ∈ F := by
  simp [mem_faces, encode.injective.eq_iff]

theorem exposed_iff {x y : V} :
    Exposed (faces F) (.inl x) (.inl y) ↔ BoundaryEdge F (x, y) := by
  constructor
  · intro h
    obtain ⟨_, ⟨ht, he⟩, hu⟩ := h.unique
    obtain ⟨t, htF, rfl⟩ := mem_faces.mp ht
    refine ⟨⟨t, ⟨htF, (traverses_encode ..).mp he⟩, ?_⟩, ?_⟩
    · rintro u ⟨huF, hs⟩
      exact encode.injective (hu _ ⟨encode_mem.mpr huF, (traverses_encode ..).mpr hs⟩)
    · intro u huF hs
      exact h.no_reverse _ (encode_mem.mpr huF) ((traverses_encode ..).mpr hs)
  · rintro ⟨⟨t, ⟨ht, he⟩, hu⟩, hn⟩
    refine ⟨⟨_, ⟨encode_mem.mpr ht, (traverses_encode ..).mpr he⟩, ?_⟩, ?_⟩
    · rintro _ ⟨hg, hs⟩
      obtain ⟨g, hgF, rfl⟩ := mem_faces.mp hg
      exact congrArg encode (hu g ⟨hgF, (traverses_encode ..).mp hs⟩)
    · intro _ hg hs
      obtain ⟨g, hgF, rfl⟩ := mem_faces.mp hg
      exact hn g hgF ((traverses_encode ..).mp hs)

private theorem faces_insert (t : IndexedFace V) :
    faces (insert t F) = insert (encode t) (faces F) := by
  rw [faces, Set.Finite.toFinset_insert, Finset.map_insert]
  rfl

theorem assembly_vertices (d : DiskAssembly S F) :
    (vertices (faces F) : Set (V ⊕ ℕ)) = Sum.inl '' S := by
  induction d with
  | triangle =>
    ext i
    simp [vertices, faces, corners, encode_apply, or_comm, or_assoc]
  | @attach S F e v _ step ih =>
    rw [faces_insert, vertices, Finset.biUnion_insert, Finset.coe_union, ← vertices, ih,
      Set.image_insert_eq]
    have ha := Set.mem_image_of_mem (Sum.inl (β := ℕ)) step.first_mem
    have hb := Set.mem_image_of_mem (Sum.inl (β := ℕ)) step.second_mem
    simp [corners, encode_apply, Set.insert_union, Set.singleton_union,
      Set.insert_eq_of_mem ha, Set.insert_eq_of_mem hb]

theorem assembly_circuit (d : DiskAssembly S F) :
    ∃ n W, DiskCircuit (faces F) n W := by
  induction d with
  | triangle hab hbc hca =>
    rw [faces, Set.Finite.toFinset_singleton, Finset.map_singleton]
    exact ⟨3, triangleCircuit (Sum.inl_injective.ne hca) (Sum.inl_injective.ne hab)
      (Sum.inl_injective.ne hbc)⟩
  | @attach S F e v old step ih =>
    obtain ⟨n, W, hd⟩ := ih
    rw [faces_insert]
    apply attachTriangle hd (exposed_iff.mpr step.boundary)
    rw [← Finset.mem_coe, assembly_vertices old]
    simpa using step.fresh

end DelaunayDirect.LowerBridge
