import DelaunayDirect.RetentionBridge.Noncrossing
import DelaunayDirect.RetentionBridge.Persistence
import DelaunayDirect.RetentionBridge.Replacement

namespace DelaunayDirect.RetentionBridge

open Filter Topology DelaunayCompletion

variable {S : Finset Pt} (D : DelaunayTriangulation S) (w : S → Pt) (index : S ↪ ℕ)

private theorem exists_incident_triple {i j : S} (hij : D.graph.Adj i j) :
    ∃ T ∈ D.triangles, ∃ k : S, T.vertices = {i.val, j.val, k.val} := by
  obtain ⟨hne, T, hT, hi, hj⟩ := hij
  obtain ⟨v, hv, hnot⟩ : ∃ v ∈ T.vertices, v ∉ ({i.val, j.val} : Finset Pt) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [T.card_vertices]
    exact Finset.card_le_two.trans_lt (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have hcard : ({i.val, j.val, v} : Finset Pt).card = 3 :=
    Finset.card_eq_three.mpr
      ⟨_, _, _, Subtype.val_injective.ne hne, Ne.symm hnot.1, Ne.symm hnot.2, rfl⟩
  refine ⟨T, hT, ⟨v, D.vertices_subset T hT hv⟩, Eq.symm ?_⟩
  exact Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hv)))
    (by rw [T.card_vertices, hcard])

theorem eventually_retained_of_triangles_retained
    (triangles_retained : ∀ T ∈ D.triangles, ∀ a b c : S,
      T.vertices = {a.val, b.val, c.val} →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), EmptyTriple (motion Subtype.val w index τ) a b c) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i j : S, D.graph.Adj i j →
      ∃ k : S, EmptyTriple (motion Subtype.val w index τ) i j k := by
  simp only [eventually_all]
  intro i j hij
  obtain ⟨T, hT, k, he⟩ := exists_incident_triple D hij
  exact (triangles_retained T hT i j k he).mono fun _ hk => ⟨k, hk⟩

theorem eventually_no_emptyTriple_of_meets_interior {i j : S} {T : Triangle}
    (hT : T ∈ D.triangles) (hmeet : ¬Disjoint (segment ℝ i.val j.val) (interior T.region))
    (strict : ∀ᶠ τ in 𝓝[>] (0 : ℝ), StrictTests (motion Subtype.val w index τ))
    (retained : ∀ a b c : S, T.vertices = {a.val, b.val, c.val} →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), EmptyTriple (motion Subtype.val w index τ) a b c) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ k : S, ¬EmptyTriple (motion Subtype.val w index τ) i j k := by
  obtain ⟨u, v, x, _, _, _, he⟩ := Finset.card_eq_three.mp T.card_vertices
  have hs := D.vertices_subset T hT
  rw [he, Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hs
  let a : S := ⟨u, hs.1⟩
  let b : S := ⟨v, hs.2.1⟩
  let c : S := ⟨x, hs.2.2⟩
  have hn := T.noncollinear
  unfold Triangle.region at hmeet
  rw [he, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hn hmeet
  have hpersist := (tendsto_motion Subtype.val w index).eventually
    (eventually_segment_meets_interior (p := Subtype.val) (i := i) (j := j)
      (a := a) (b := b) (c := c) hn hmeet)
  filter_upwards [strict, retained a b c he, hpersist] with τ hp habc hcross
  exact fun _ hijk => hcross (segment_disjoint_interior_of_emptyTriples hp hijk habc)

theorem eventually_exactReplacement_of_triangles_retained
    (strict : ∀ᶠ τ in 𝓝[>] (0 : ℝ), StrictTests (motion Subtype.val w index τ))
    (triangles_retained : ∀ T ∈ D.triangles, ∀ a b c : S,
      T.vertices = {a.val, b.val, c.val} →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), EmptyTriple (motion Subtype.val w index τ) a b c) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i j k : S,
      EmptyTriple (motion Subtype.val w index τ) i j k → ExactReplacement D i j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : ∀ T ∈ D.triangles, Disjoint (segment ℝ i.val j.val) (interior T.region)
  · exact Eventually.of_forall fun _ _ _ => exactReplacement_of_disjoint_interiors D i j h
  push Not at h
  obtain ⟨T, hT, hmeet⟩ := h
  have hexcl := eventually_no_emptyTriple_of_meets_interior D w index hT hmeet strict
    (triangles_retained T hT)
  exact hexcl.mono fun _ hno k hk => (hno k hk).elim

end DelaunayDirect.RetentionBridge
