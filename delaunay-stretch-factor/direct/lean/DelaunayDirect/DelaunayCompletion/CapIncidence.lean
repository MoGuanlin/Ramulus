module

public import DelaunayDirect.DelaunayCompletion.CapAttachment

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

namespace IndexedFaces

variable {ι κ : Type*} {F G : Finset (ι × ι × ι)} {x y a b : ι} {t : ι × ι × ι}

theorem Exposed.asymm (h : Exposed F x y) : ¬ Exposed F y x := by
  intro h'
  obtain ⟨u, hu, he⟩ := h'.unique.exists
  exact h.no_reverse u hu he

theorem Exposed.of_subset (h : Exposed G x y) (hs : F ⊆ G) (ht : t ∈ F)
    (he : Traverses t x y) : Exposed F x y :=
  ⟨⟨t, ⟨ht, he⟩, fun _ hu => h.unique.unique ⟨hs hu.1, hu.2⟩ ⟨hs ht, he⟩⟩,
    fun u hu => h.no_reverse u (hs hu)⟩

variable [DecidableEq ι]

theorem Exposed.union_cases (h : Exposed (F ∪ G) x y) : Exposed F x y ∨ Exposed G x y := by
  obtain ⟨t, ht, he⟩ := h.unique.exists
  rcases Finset.mem_union.mp ht with hf | hg
  · exact Or.inl (h.of_subset Finset.subset_union_left hf he)
  · exact Or.inr (h.of_subset Finset.subset_union_right hg he)

theorem Traverses.pair_mem (he : Traverses t x y) (ht : t ∈ F) : {x, y} ∈ simplices F :=
  mem_simplices.mpr ⟨t, ht, Finset.insert_subset he.ends.1
    (Finset.singleton_subset_iff.mpr he.ends.2)⟩

theorem Exposed.union_of_pair_notMem (h : Exposed F x y) (hn : {x, y} ∉ simplices G) :
    Exposed (F ∪ G) x y := by
  obtain ⟨u, ⟨hu, he⟩, huniq⟩ := h.unique
  refine ⟨⟨u, ⟨Finset.mem_union_left _ hu, he⟩, ?_⟩, ?_⟩
  · rintro v ⟨hv, hs⟩
    exact huniq v ⟨(Finset.mem_union.mp hv).resolve_right (fun hg => hn (hs.pair_mem hg)), hs⟩
  · intro v hv hs
    rcases Finset.mem_union.mp hv with hf | hg
    · exact h.no_reverse v hf hs
    · exact hn (Finset.pair_comm y x ▸ hs.pair_mem hg)

theorem Exposed.eq_of_pair_subset (h : Exposed F x y) (e : Exposed F a b)
    (hs : ({x, y} : Finset ι) ⊆ {a, b}) : (x, y) = (a, b) := by
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton] at hs
  rcases hs with ⟨rfl | rfl, rfl | rfl⟩
  · exact (h.ne rfl).elim
  · rfl
  · exact (h.asymm e).elim
  · exact (h.ne rfl).elim

theorem exposed_relabel_iff [DecidableEq κ] {f : ι → κ} {u v : κ}
    (hf : Set.InjOn f (vertices F)) :
    Exposed (relabel F f) u v ↔ ∃ x y, Exposed F x y ∧ u = f x ∧ v = f y := by
  constructor
  · intro h
    have hends := h.ends
    rw [vertices_relabel] at hends
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hends.1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hends.2
    obtain ⟨_, ⟨hmem, he⟩, hu⟩ := h.unique
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨x, y, ⟨⟨t, ⟨ht, (traverses_relabelFace_iff hf ht hx hy).mp he⟩, ?_⟩, ?_⟩, rfl, rfl⟩
    · rintro s ⟨hs, hse⟩
      exact relabelFace_injOn hf hs ht (hu _ ⟨Finset.mem_image_of_mem _ hs,
        (traverses_relabelFace_iff hf hs hx hy).mpr hse⟩)
    · intro s hs hse
      exact h.no_reverse _ (Finset.mem_image_of_mem _ hs)
        ((traverses_relabelFace_iff hf hs hy hx).mpr hse)
  · rintro ⟨x, y, h, rfl, rfl⟩
    exact h.relabel hf

def sideRealization (R : ι → ι → Prop) : Set (ι → ℝ) :=
  {w | ∃ x y, R x y ∧ w ∈ segment ℝ (basisVertex x) (basisVertex y)}

end IndexedFaces

namespace CapIndex
open IndexedFaces

variable {m a b c : ℕ} {t u : ℕ × ℕ × ℕ}

theorem side_of_traverses (ht : t ∈ faces m) (he : Traverses t a b) :
    ∃ c, Side m a b c ∧ (t = (a, b, c) ∨ t = (b, c, a) ∨ t = (c, a, b)) := by
  obtain ⟨i, j, k⟩ := t
  simp only [Traverses] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨k, Or.inl ht, Or.inl rfl⟩
  · exact ⟨i, Or.inr (Or.inr ht), Or.inr (Or.inr rfl)⟩
  · exact ⟨j, Or.inr (Or.inl ht), Or.inr (Or.inl rfl)⟩

theorem Side.traverses (h : Side m a b c) : ∃ t ∈ faces m, Traverses t a b := by
  rcases h with ht | ht | ht
  · exact ⟨_, ht, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · exact ⟨_, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem traverses_unique (hm : 0 < m) (ht : t ∈ faces m) (hu : u ∈ faces m)
    (he : Traverses t a b) (he' : Traverses u a b) : t = u := by
  obtain ⟨c, hc, htc⟩ := side_of_traverses ht he
  obtain ⟨d, hd, hud⟩ := side_of_traverses hu he'
  obtain rfl := hc.unique hm hd
  rcases htc with rfl | rfl | rfl <;>
    obtain ⟨h₁, h₂⟩ := no_rotation hm ht <;>
    rcases hud with rfl | rfl | rfl <;>
    first | rfl | exact (h₁ hu).elim | exact (h₂ hu).elim

theorem exposed_iff_unpaired_side (hm : 0 < m) :
    Exposed (faces m) a b ↔ ∃ c, Side m a b c ∧ ¬ ∃ d, Side m b a d := by
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := h.unique.exists
    obtain ⟨c, hc, _⟩ := side_of_traverses ht he
    refine ⟨c, hc, ?_⟩
    rintro ⟨d, hd⟩
    obtain ⟨u, hu, hs⟩ := hd.traverses
    exact h.no_reverse u hu hs
  · rintro ⟨c, hc, hn⟩
    obtain ⟨t, ht, he⟩ := hc.traverses
    refine ⟨⟨t, ⟨ht, he⟩, fun _ h => traverses_unique hm h.1 ht h.2 he⟩, ?_⟩
    intro u hu hs
    obtain ⟨d, hd, _⟩ := side_of_traverses hu hs
    exact hn ⟨d, hd⟩

theorem exposed_faces_iff (hm : 0 < m) :
    Exposed (faces m) a b ↔ (a < 2 * m ∧ b = a + 1) ∨ (a = 2 * m ∧ b = 0) := by
  simp only [exposed_iff_unpaired_side hm, boundary_iff hm, exists_or]
  simp

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {f : ℕ → ι} {x y : ι}
  (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m)))
  (hn : ∀ i ∈ fresh m, f i ∉ vertices F) (e : Exposed F (f 0) (f (2 * m)))

include hm hf in
theorem exposed_relabel_faces_iff :
    Exposed (relabel (faces m) f) x y ↔
      (∃ s < 2 * m, x = f s ∧ y = f (s + 1)) ∨ (x = f (2 * m) ∧ y = f 0) := by
  rw [exposed_relabel_iff (injOn_faces hm hf)]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩
    rcases (exposed_faces_iff hm).mp h with ⟨ha, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨a, ha, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨s, hs, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨s, _, (exposed_faces_iff hm).mpr (Or.inl ⟨hs, rfl⟩), rfl, rfl⟩
    · exact ⟨_, _, (faces_stage hm).exposed, rfl, rfl⟩

include hm hf e in
theorem base_not_exposed :
    ¬ Exposed (F ∪ relabel (faces m) f) (f 0) (f (2 * m)) ∧
    ¬ Exposed (F ∪ relabel (faces m) f) (f (2 * m)) (f 0) := by
  obtain ⟨hxy, hyx⟩ := paired_base hm hf e
  obtain ⟨t, ht, hs⟩ := hxy.exists
  obtain ⟨u, hu, hr⟩ := hyx.exists
  exact ⟨fun h => h.no_reverse u hu hr, fun h => h.no_reverse t ht hs⟩

include hm hn e in
theorem old_exposed_union_faces (h : Exposed F x y) (hne : (x, y) ≠ (f 0, f (2 * m))) :
    Exposed (F ∪ relabel (faces m) f) x y := by
  apply h.union_of_pair_notMem
  intro hs
  exact hne (h.eq_of_pair_subset e (old_subface hm hn e h.pair_subset hs))

include hm hf hn in
theorem forward_exposed_union_faces {s : ℕ} (hs : s < 2 * m) :
    Exposed (F ∪ relabel (faces m) f) (f s) (f (s + 1)) := by
  rw [Finset.union_comm]
  apply Exposed.union_of_pair_notMem ((exposed_relabel_faces_iff hm hf).mpr
    (Or.inl ⟨s, hs, rfl, rfl⟩))
  intro hp
  have h := subset_vertices_of_mem_simplices hp
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h
  rcases (forward_side hs).fresh_or_closing hm with hl | hr | hb
  · exact hn s hl h.1
  · exact hn (s + 1) hr h.2
  · exact hs.ne hb.1

include hm hf hn e in
theorem exposed_union_faces_iff :
    Exposed (F ∪ relabel (faces m) f) x y ↔
      (Exposed F x y ∧ (x, y) ≠ (f 0, f (2 * m))) ∨
      ∃ s < 2 * m, x = f s ∧ y = f (s + 1) := by
  constructor
  · intro h
    obtain ⟨hxy, hyx⟩ := base_not_exposed hm hf e
    rcases h.union_cases with ho | hc
    · refine Or.inl ⟨ho, fun heq => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hxy h
    · rcases (exposed_relabel_faces_iff hm hf).mp hc with hs | ⟨rfl, rfl⟩
      · exact Or.inr hs
      · exact (hyx h).elim
  · rintro (⟨ho, hne⟩ | ⟨s, hs, rfl, rfl⟩)
    · exact old_exposed_union_faces hm hn e ho hne
    · exact forward_exposed_union_faces hm hf hn hs

theorem exposed_union_single_iff (hf : Set.InjOn f (Set.Icc 0 2)) (hn : f 1 ∉ vertices F)
    (e : Exposed F (f 0) (f 2)) :
    Exposed (insert (f 1, f 2, f 0) F) x y ↔
      (Exposed F x y ∧ (x, y) ≠ (f 0, f 2)) ∨
      (x = f 0 ∧ y = f 1) ∨ (x = f 1 ∧ y = f 2) := by
  have hn' : ∀ i ∈ fresh 1, f i ∉ vertices F := by simp [single.2, hn]
  have h := exposed_union_faces_iff (x := x) (y := y) Nat.one_pos hf hn' e
  rw [single.1, relabel, Finset.image_singleton, Finset.union_singleton, Nat.mul_one] at h
  refine h.trans (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨s, hs, hx, hy⟩
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro (h₀ | h₁)
    · exact ⟨0, by decide, h₀⟩
    · exact ⟨1, by decide, h₁⟩

include hm hf hn e in
theorem sideRealization_union_faces :
    sideRealization (Exposed (F ∪ relabel (faces m) f)) =
      sideRealization (fun x y => Exposed F x y ∧ (x, y) ≠ (f 0, f (2 * m))) ∪
        labeledPath f 0 (2 * m) := by
  ext w
  simp only [sideRealization, Set.mem_ofPred_eq, exposed_union_faces_iff hm hf hn e,
    Set.mem_union, mem_labeledPath]
  constructor
  · rintro ⟨x, y, h | ⟨s, hs, rfl, rfl⟩, hw⟩
    · exact Or.inl ⟨x, y, h, hw⟩
    · exact Or.inr ⟨s, ⟨Nat.zero_le _, hs⟩, hw⟩
  · rintro (⟨x, y, h, hw⟩ | ⟨s, hs, hw⟩)
    · exact ⟨x, y, Or.inl h, hw⟩
    · exact ⟨_, _, Or.inr ⟨s, hs.2, rfl, rfl⟩, hw⟩

end CapIndex

open CapIndex IndexedFaces

theorem IndexedFaces.DiskAtEdge.attach_cap_exposed {ι : Type*} [DecidableEq ι]
    {F : Finset (ι × ι × ι)} {m : ℕ} {f : ℕ → ι} {B : Set (ι → ℝ)}
    (d : DiskAtEdge F (f 0) (f (2 * m)) B) (hm : 0 < m)
    (hf : Set.InjOn f (Set.Icc 0 (2 * m))) (hn : ∀ i ∈ fresh m, f i ∉ vertices F)
    (hrim : B = sideRealization (fun x y => Exposed F x y ∧ (x, y) ≠ (f 0, f (2 * m)))) :
    IsDiskWithBoundary (realization (F ∪ IndexedFaces.relabel (faces m) f))
      (sideRealization (Exposed (F ∪ IndexedFaces.relabel (faces m) f))) := by
  rw [sideRealization_union_faces hm hf hn d.exposed, ← hrim]
  exact d.attach_cap hm hf hn

end DelaunayDirect.DelaunayCompletion
