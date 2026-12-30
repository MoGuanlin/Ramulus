import DelaunayDirect.LowerBridge.Assembly

noncomputable section
namespace DelaunayDirect.LowerBridge

open StripConstruction DelaunayCompletion DelaunayCompletion.IndexedFaces
open scoped Classical

variable {V : Type*} [Finite V] {G : SimpleGraph V} {P : V → Pt}
  {F : Set (IndexedFace V)} {b : ℕ} {U O : ℤ → V} {L α ω : ℤ → ℝ}

def position (P : V → Pt) : V ⊕ ℕ → Pt := Sum.elim P (fun _ => 0)

theorem old_index (a : DiskAssembly Set.univ F) {x : V ⊕ ℕ}
    (hx : x ∈ vertices (faces F)) : ∃ i, Sum.inl i = x := by
  rw [← Finset.mem_coe, assembly_vertices a, Set.image_univ] at hx
  exact hx

theorem incident_iff {x y z : V} :
    Incident (faces F) (.inl x) (.inl y) (.inl z) ↔ ∃ t ∈ F, t.Cyclic (x, y) z := by
  change encode ((y, z), x) ∈ faces F ∨ encode ((z, x), y) ∈ faces F ∨
    encode ((x, y), z) ∈ faces F ↔ _
  rw [encode_mem, encode_mem, encode_mem]
  constructor
  · rintro (h | h | h)
    · exact ⟨_, h, .inr (.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨_, h, .inr (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨⟨a, b⟩, c⟩, ht, hs⟩
    simp only [IndexedFace.Cyclic, Prod.mk.injEq] at hs
    rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact .inr (.inr ht)
    · exact .inr (.inl ht)
    · exact .inl ht

variable (d : IsLiftedDisk G P F b U O L α ω)

def capBoundary : CapBoundary b where
  L := L
  α := α
  ω := ω
  period_pos := lt_of_lt_of_le (by decide : 0 < 3) d.lifts.sides
  length_periodic := d.lifts.length_period
  angle_periodic := d.lifts.weight_period
  turn := d.lifts.turn
  length_pos := d.lifts.pos
  acute := d.lifts.acute
  drop := d.lifts.ordered

include d

theorem diskCircuit : DiskCircuit (faces F) b (Sum.inl ∘ U) := by
  obtain ⟨_, _, hd⟩ := assembly_circuit d.assembly
  have slot {i : ℤ} (hi : i ∈ (Finset.Ico (0 : ℤ) b : Set ℤ)) :
      ∃ j : Fin b, (j.val : ℤ) = i := by
    obtain ⟨_, _⟩ := Finset.mem_Ico.mp hi
    exact ⟨⟨i.toNat, by omega⟩, by simp; omega⟩
  have simple : Set.InjOn (Sum.inl (β := ℕ) ∘ U) (Finset.Ico (0 : ℤ) b) := by
    intro i hi j hj he
    obtain ⟨k, rfl⟩ := slot hi
    obtain ⟨l, rfl⟩ := slot hj
    rw [show k = l from d.vertices.1 (Sum.inl.inj he)]
  refine ⟨⟨(capBoundary d).period_pos, d.vertex_period.comp _, ?_, simple.left_prodMk, ?_⟩,
    simple, d.lifts.sides, hd.disk⟩
  · intro i hi
    obtain ⟨j, rfl⟩ := slot hi
    apply exposed_iff.mpr
    exact (d.boundary _ _).mpr ⟨j, ⟨rfl, rfl⟩, fun _ h => d.vertices.1 h.1⟩
  · rintro ⟨x, y⟩ h
    change Exposed (faces F) x y at h
    obtain ⟨u, rfl⟩ := old_index d.assembly h.ends.1
    obtain ⟨v, rfl⟩ := old_index d.assembly h.ends.2
    obtain ⟨j, ⟨rfl, rfl⟩, _⟩ := (d.boundary u v).mp (exposed_iff.mp h)
    exact ⟨j.val, Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩, rfl⟩

theorem faceSigns : FaceSigns (faces F) (position P) where
  unique := by
    intro x y t u ht hu htx hux
    obtain ⟨a, rfl⟩ := old_index d.assembly (corners_subset_vertices ht htx.ends.1)
    obtain ⟨b, rfl⟩ := old_index d.assembly (corners_subset_vertices ht htx.ends.2)
    obtain ⟨f, hf, rfl⟩ := mem_faces.mp ht
    obtain ⟨g, hg, rfl⟩ := mem_faces.mp hu
    obtain ⟨_, ho⟩ := IndexedFace.traverses_iff_cyclic.mp ((traverses_encode ..).mp htx)
    obtain ⟨_, hq⟩ := IndexedFace.traverses_iff_cyclic.mp ((traverses_encode ..).mp hux)
    exact congrArg encode (d.unique hf ho hg hq).1
  positive := by
    intro t ht
    obtain ⟨f, hf, rfl⟩ := mem_faces.mp ht
    change 0 < orient (P f.2) (P f.1.1) (P f.1.2)
    rw [← orient_cyclic]
    exact d.positive f hf
  fold := by
    intro x y z w hz hw
    obtain ⟨a, rfl⟩ := old_index d.assembly hz.mem_vertices.1
    obtain ⟨b, rfl⟩ := old_index d.assembly hz.mem_vertices.2.1
    obtain ⟨c, rfl⟩ := old_index d.assembly hz.mem_vertices.2.2
    obtain ⟨e, rfl⟩ := old_index d.assembly hw.mem_vertices.2.2
    exact d.interior (s := (a, b)) (incident_iff.mp hz) (incident_iff.mp hw)

theorem boundaryAngles :
    BoundaryAngles (faces F) (Sum.inl ∘ U) (position P) (capBoundary d) := by
  apply BoundaryAngles.of_witnesses (faceSigns d).unique
  intro i _
  exact ⟨Sum.inl (O i), incident_iff.mpr (d.incident i).exists, d.lifts.angle i⟩

omit [Finite V] in
theorem boundaryVector (i : ℤ) :
    position P (.inl (U (i + 1))) - position P (.inl (U i)) =
      (capBoundary d).L i • unitDir ((capBoundary d).α i) := by
  refine (d.lifts.vector i).trans ?_
  change ray (L i) (α i) = L i • unitDir (α i)
  ext j
  fin_cases j <;> simp [ray, unitDir]

end DelaunayDirect.LowerBridge
