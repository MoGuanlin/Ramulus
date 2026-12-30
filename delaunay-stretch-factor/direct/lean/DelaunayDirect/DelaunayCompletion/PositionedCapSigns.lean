module

public import DelaunayDirect.DelaunayCompletion.CapArguments

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Real
open scoped EuclideanGeometry

namespace IndexedFaces

variable {ι κ : Type*} {F : Finset (ι × ι × ι)} {t : ι × ι × ι} {x y z w : ι}

def Incident (F : Finset (ι × ι × ι)) (x y z : ι) : Prop :=
  (x, y, z) ∈ F ∨ (y, z, x) ∈ F ∨ (z, x, y) ∈ F

theorem Incident.rotate (h : Incident F x y z) : Incident F y z x := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem Traverses.incident (he : Traverses t x y) (ht : t ∈ F) : ∃ z, Incident F x y z := by
  obtain ⟨a, b, c⟩ := t
  have h : Incident F a b c := Or.inl ht
  simp only [Traverses] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨c, h⟩
  · exact ⟨a, h.rotate⟩
  · exact ⟨b, h.rotate.rotate⟩

theorem Incident.stored (h : Incident F x y z) :
    ∃ t ∈ F, Traverses t x y ∧ (t = (x, y, z) ∨ t = (y, z, x) ∨ t = (z, x, y)) := by
  rcases h with h | h | h
  · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  · exact ⟨_, h, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl rfl)⟩
  · exact ⟨_, h, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr rfl)⟩

theorem exists_incident_iff : (∃ z, Incident F x y z) ↔ ∃ t ∈ F, Traverses t x y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨t, ht, he, _⟩ := hz.stored
    exact ⟨t, ht, he⟩
  · rintro ⟨t, ht, he⟩
    exact he.incident ht

def UniqueTraversals (F : Finset (ι × ι × ι)) : Prop :=
  ∀ ⦃x y t u⦄, t ∈ F → u ∈ F → Traverses t x y → Traverses u x y → t = u

theorem Incident.unique_face (h : Incident F x y z) (hu : UniqueTraversals F) :
    ∃! t, t ∈ F ∧ Traverses t x y := by
  obtain ⟨t, ht, he, _⟩ := h.stored
  exact ⟨t, ⟨ht, he⟩, fun _ hs => hu hs.1 ht hs.2 he⟩

theorem Incident.unique (h : Incident F x y z) (h' : Incident F x y w)
    (hu : UniqueTraversals F) : z = w := by
  obtain ⟨t, ht, he, hr⟩ := h.stored
  obtain ⟨u, htu, heu, hr'⟩ := h'.stored
  obtain rfl := hu ht htu he heu
  rcases hr with rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hr' <;> grind

structure FaceSigns (F : Finset (ι × ι × ι)) (Q : ι → Pt) : Prop where
  unique : UniqueTraversals F
  positive : ∀ t ∈ F, 0 < orient (Q t.1) (Q t.2.1) (Q t.2.2)
  fold : ∀ ⦃x y z w⦄, Incident F x y z → Incident F y x w →
    ∠ (Q x) (Q z) (Q y) + ∠ (Q y) (Q w) (Q x) ≤ π

theorem FaceSigns.incident_pos {Q : ι → Pt} (s : FaceSigns F Q) (h : Incident F x y z) :
    0 < orient (Q x) (Q y) (Q z) := by
  rcases h with h | h | h
  · exact s.positive _ h
  · rw [orient_cyclic]
    exact s.positive _ h
  · rw [← orient_cyclic]
    exact s.positive _ h

variable [DecidableEq κ] {f : ι → κ} {u v p : κ}

theorem Incident.relabel (h : Incident F x y z) (f : ι → κ) :
    Incident (relabel F f) (f x) (f y) (f z) := by
  rcases h with h | h | h
  · exact Or.inl (Finset.mem_image_of_mem (relabelFace f) h)
  · exact Or.inr (Or.inl (Finset.mem_image_of_mem (relabelFace f) h))
  · exact Or.inr (Or.inr (Finset.mem_image_of_mem (relabelFace f) h))

theorem incident_relabel_iff :
    Incident (relabel F f) u v p ↔ ∃ x y z, Incident F x y z ∧ u = f x ∧ v = f y ∧ p = f z := by
  constructor
  · rintro (h | h | h) <;> obtain ⟨⟨a, b, c⟩, ht, he⟩ := Finset.mem_image.mp h <;>
      simp only [relabelFace, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl, rfl⟩ := he
    · exact ⟨a, b, c, Or.inl ht, rfl, rfl, rfl⟩
    · exact ⟨c, a, b, Or.inr (Or.inl ht), rfl, rfl, rfl⟩
    · exact ⟨b, c, a, Or.inr (Or.inr ht), rfl, rfl, rfl⟩
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    exact h.relabel f

variable [DecidableEq ι]

theorem Incident.mem_vertices (h : Incident F x y z) :
    x ∈ vertices F ∧ y ∈ vertices F ∧ z ∈ vertices F := by
  rcases h with h | h | h
  · exact face_vertices h
  · obtain ⟨hy, hz, hx⟩ := face_vertices h
    exact ⟨hx, hy, hz⟩
  · obtain ⟨hz, hx, hy⟩ := face_vertices h
    exact ⟨hx, hy, hz⟩

theorem incident_relabel_ends_iff (hf : Set.InjOn f (vertices F))
    (hx : x ∈ vertices F) (hy : y ∈ vertices F) :
    Incident (relabel F f) (f x) (f y) p ↔ ∃ z, Incident F x y z ∧ p = f z := by
  constructor
  · intro h
    obtain ⟨a, b, c, hc, ha, hb, rfl⟩ := incident_relabel_iff.mp h
    obtain ⟨ha', hb', _⟩ := hc.mem_vertices
    obtain rfl := hf hx ha' ha
    obtain rfl := hf hy hb' hb
    exact ⟨c, hc, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz.relabel f

theorem incident_relabel_map_iff (hf : Set.InjOn f (vertices F))
    (hx : x ∈ vertices F) (hy : y ∈ vertices F) (hz : z ∈ vertices F) :
    Incident (relabel F f) (f x) (f y) (f z) ↔ Incident F x y z := by
  refine ⟨fun h => ?_, fun h => h.relabel f⟩
  obtain ⟨w, hw, he⟩ := (incident_relabel_ends_iff hf hx hy).mp h
  rwa [hf hz hw.mem_vertices.2.2 he]

theorem UniqueTraversals.relabel (h : UniqueTraversals F) (hf : Set.InjOn f (vertices F)) :
    UniqueTraversals (relabel F f) := by
  intro u v s t hs ht he he'
  obtain ⟨p, hp⟩ := he.incident hs
  obtain ⟨x, y, z, hz, rfl, rfl, _⟩ := incident_relabel_iff.mp hp
  obtain ⟨hx, hy, _⟩ := hz.mem_vertices
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
  exact congrArg (relabelFace f) (h ha hb ((traverses_relabelFace_iff hf ha hx hy).mp he)
    ((traverses_relabelFace_iff hf hb hx hy).mp he'))

end IndexedFaces

open IndexedFaces

namespace CapIndex

variable {ι : Type*} {f : ℕ → ι} {m a b c d : ℕ}
  (hm : 0 < m) (hf : Set.InjOn f (Set.Icc 0 (2 * m)))

def Diagonal (m : ℕ) (f : ℕ → ι) (x y : ι) : Prop :=
  ∃ k ∈ Set.Ico 1 m,
    (x = f (aSlot m (k + 1)) ∧ y = f (bSlot m k)) ∨
    (y = f (aSlot m (k + 1)) ∧ x = f (bSlot m k))

include hm hf

theorem diagonal_iff (h : Side m a b c) (h' : Side m b a d) :
    Diagonal m f (f a) (f b) ↔ a + b + 1 = 2 * m := by
  constructor
  · rintro ⟨k, ⟨hk, hkm⟩, he⟩
    have ha : a ∈ Set.Icc 0 (2 * m) := ⟨Nat.zero_le _, (used_iff hm).mp ⟨_, _, h⟩⟩
    have hb : b ∈ Set.Icc 0 (2 * m) := ⟨Nat.zero_le _, (used_iff hm).mp ⟨_, _, h'⟩⟩
    have hl : aSlot m (k + 1) ∈ Set.Icc 0 (2 * m) := ⟨Nat.zero_le _, by unfold aSlot; omega⟩
    have hr : bSlot m k ∈ Set.Icc 0 (2 * m) := ⟨Nat.zero_le _, by unfold bSlot; omega⟩
    simp only [hf.eq_iff ha hl, hf.eq_iff hb hr, hf.eq_iff hb hl, hf.eq_iff ha hr] at he
    unfold aSlot bSlot at he
    omega
  · intro he
    have gap : a + 1 < b ∨ b + 1 < a := by
      rw [side_iff hm] at h h'
      omega
    rcases gap with hab | hba
    · refine ⟨b - m, ⟨by omega, by omega⟩, Or.inl ?_⟩
      unfold aSlot bSlot
      exact ⟨congrArg f (by omega), congrArg f (by omega)⟩
    · refine ⟨a - m, ⟨by omega, by omega⟩, Or.inr ?_⟩
      unfold aSlot bSlot
      exact ⟨congrArg f (by omega), congrArg f (by omega)⟩

variable [DecidableEq ι] {z : ι}

theorem uniqueTraversals_relabel_faces : UniqueTraversals (relabel (faces m) f) := by
  have hu : UniqueTraversals (faces m) := by
    intro x y t u
    exact traverses_unique hm
  exact hu.relabel (injOn_faces hm hf)

theorem incident_relabel_side_iff (h : Side m a b c) :
    Incident (relabel (faces m) f) (f a) (f b) z ↔ z = f c := by
  have hc := Incident.relabel (F := faces m) (x := a) (y := b) (z := c) h f
  exact ⟨fun hz => hz.unique hc (uniqueTraversals_relabel_faces hm hf), fun he => he.symm ▸ hc⟩

end CapIndex

open CapIndex

namespace CapFamily.Positioned

variable {ι : Type*} {b : ℕ} {D : CapBoundary b} {h : ℝ} {m : ℤ → ℕ} {φ : ℤ → ℝ}
  {ha : D.Admissible h m φ} {f : ℤ → ℕ → ι} {Q : ι → Pt} {i : ℤ} {a : ℕ}
  (place : Positioned ha f Q)
include place

theorem path_vertex (hi : i ∈ Finset.Ico (0 : ℤ) b) (ha' : a ∈ vertices (faces (m i))) :
    Q (f i a) = (ha.straightCap i _ _ (place.base_vector i hi)).path a := by
  rw [(faces_stage (ha.side i).count_pos).slots, Finset.mem_Icc] at ha'
  exact place.path i hi a ha'.2

variable [DecidableEq ι] {F : Finset (ι × ι × ι)} {x y z w : ι}
  (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)

theorem cap_face_pos (hi : i ∈ Finset.Ico (0 : ℤ) b) {t : ι × ι × ι}
    (ht : t ∈ relabel (faces (m i)) (f i)) :
    0 < orient (Q t.1) (Q t.2.1) (Q t.2.2) := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hu₁, hu₂, hu₃⟩ := face_vertices hu
  rw [relabelFace, place.path_vertex hi hu₁, place.path_vertex hi hu₂, place.path_vertex hi hu₃]
  exact (ha.straightCap i _ _ (place.base_vector i hi)).indexed_face_pos hu

include c

theorem cap_fold (hi : i ∈ Finset.Ico (0 : ℤ) b)
    (hxy : Incident (relabel (faces (m i)) (f i)) x y z)
    (hyx : Incident (relabel (faces (m i)) (f i)) y x w) :
    let θ := ∠ (Q x) (Q z) (Q y) + ∠ (Q y) (Q w) (Q x)
    θ ≤ π ∧ (θ = π ↔ Diagonal (m i) (f i) x y) := by
  obtain ⟨r, s, t, ht, rfl, rfl, rfl⟩ := incident_relabel_iff.mp hxy
  obtain ⟨hr, hs, ht'⟩ := ht.mem_vertices
  have inj := injOn_faces (c.pos i hi) (c.inj i hi)
  obtain ⟨u, hu, rfl⟩ := (incident_relabel_ends_iff inj hs hr).mp hyx
  dsimp only
  rw [place.path_vertex hi hr, place.path_vertex hi hs, place.path_vertex hi ht',
    place.path_vertex hi hu.mem_vertices.2.2, diagonal_iff (c.pos i hi) (c.inj i hi) ht hu]
  exact (ha.straightCap i _ _ (place.base_vector i hi)).indexed_fold ht hu

theorem cap_signs (hi : i ∈ Finset.Ico (0 : ℤ) b) :
    FaceSigns (relabel (faces (m i)) (f i)) Q where
  unique := uniqueTraversals_relabel_faces (c.pos i hi) (c.inj i hi)
  positive _ ht := place.cap_face_pos hi ht
  fold _ _ _ _ hxy hyx := (place.cap_fold c hi hxy hyx).1

theorem cap_closing (hi : i ∈ Finset.Ico (0 : ℤ) b)
    (hz : Incident (relabel (faces (m i)) (f i)) (f i (2 * m i)) (f i 0) z) :
    Q z = (ha.straightCap i _ _ (place.base_vector i hi)).B (m i - 1) ∧
      D.ω i + ∠ (Q (f i 0)) (Q z) (Q (f i (2 * m i))) < π := by
  have side := closing_side (c.pos i hi)
  obtain rfl := (incident_relabel_side_iff (c.pos i hi) (c.inj i hi) side).mp hz
  have hz' := (Incident.mem_vertices (F := faces (m i)) side).2.2
  let C := ha.straightCap i _ _ (place.base_vector i hi)
  have hc := C.indexed_closing side
  rw [C.path_endpoints.1, C.path_endpoints.2.2] at hc
  rw [place.path_vertex hi hz']
  exact hc

theorem cap_forward (hi : i ∈ Finset.Ico (0 : ℤ) b) (hs : a < 2 * m i)
    (hz : Incident (relabel (faces (m i)) (f i)) (f i a) (f i (a + 1)) z) :
    Q z = (ha.straightCap i _ _ (place.base_vector i hi)).pathOpposite a ∧
      ∠ (Q (f i a)) (Q z) (Q (f i (a + 1))) ∈ Set.Ioo 0 (π / 2) := by
  have side := forward_side hs
  obtain rfl := (incident_relabel_side_iff (c.pos i hi) (c.inj i hi) side).mp hz
  have ⟨hx, hy, hz⟩ := Incident.mem_vertices (F := faces (m i)) side
  rw [place.path_vertex hi hx, place.path_vertex hi hy, place.path_vertex hi hz]
  exact (ha.straightCap i _ _ (place.base_vector i hi)).indexed_forward side

end CapFamily.Positioned
end DelaunayDirect.DelaunayCompletion
