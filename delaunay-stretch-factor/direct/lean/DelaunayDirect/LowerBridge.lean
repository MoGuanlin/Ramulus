import DelaunayDirect.LowerBridge.LiftedDisk
import DelaunayDirect.Interfaces

noncomputable section
namespace DelaunayDirect.LowerBridge

open StripConstruction DelaunayCompletion DelaunayCompletion.IndexedFaces
open scoped Classical

private theorem corners_iff {ι : Type*} [DecidableEq ι] {x y : ι} (hne : x ≠ y)
    (t : ι × ι × ι) :
    x ∈ corners t ∧ y ∈ corners t ↔ Traverses t x y ∨ Traverses t y x := by
  simp only [corners, Finset.mem_insert, Finset.mem_singleton, Traverses]
  grind

variable {V : Type*} {G : SimpleGraph V} {P : V → Pt}
  {F : Set (IndexedFace V)} {b : ℕ} {U O : ℤ → V} {L α ω : ℤ → ℝ}

def graphIso [Finite V] (d : IsLiftedDisk G P F b U O L α ω) :
    G ≃g faceGraph (faces F) := by
  let i (x : V) : vertices (faces F) := ⟨.inl x, by
    rw [← Finset.mem_coe, assembly_vertices d.assembly]
    exact Set.mem_image_of_mem _ (Set.mem_univ x)⟩
  have inj : Function.Injective i := fun _ _ h => Sum.inl.inj (congrArg Subtype.val h)
  have surj : Function.Surjective i := by
    intro j
    obtain ⟨x, hx⟩ := old_index d.assembly j.property
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨Equiv.ofBijective i ⟨inj, surj⟩, ?_⟩
  intro x y
  change (faceGraph (faces F)).Adj (i x) (i y) ↔ G.Adj x y
  constructor
  · rintro ⟨hn, t, ht, hx, hy⟩
    obtain ⟨f, hf, rfl⟩ := mem_faces.mp ht
    have h := (corners_iff (fun e => hn (Subtype.ext e)) _).mp ⟨hx, hy⟩
    exact (d.edges x y).mpr ⟨f, hf,
      h.imp (traverses_encode ..).mp (traverses_encode ..).mp⟩
  · intro h
    obtain ⟨f, hf, hs⟩ := (d.edges x y).mp h
    refine ⟨inj.ne h.ne, _, encode_mem.mpr hf, ?_⟩
    exact (corners_iff (Sum.inl_injective.ne h.ne) _).mpr
      (hs.imp (traverses_encode ..).mpr (traverses_encode ..).mpr)

private theorem costs_subset {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (P : V → Pt) (Q : W → Pt) (he : ∀ i, Q (e i) = P i) (a z : V) :
    Set.range (fun p : G.Walk a z => walkCost (fun i j => dist (P i) (P j)) p) ⊆
      Set.range (fun p : H.Walk (e a) (e z) => walkCost (fun i j => dist (Q i) (Q j)) p) := by
  rintro _ ⟨p, rfl⟩
  refine ⟨p.map e.toHom, ?_⟩
  dsimp only
  induction p with
  | nil => rfl
  | @cons i j k h p ih =>
    rw [SimpleGraph.Walk.map_cons, walkCost_cons, walkCost_cons, ih]
    exact congrArg (· + _) (congrArg₂ dist (he i) (he j))

theorem core_distance [Finite V] (d : IsLiftedDisk G P F b U O L α ω) (a z : V) :
    d_K (position P) (graphIso d a) (graphIso d z) =
      pathDist G (fun i j => dist (P i) (P j)) a z := by
  let e := graphIso d
  let Q (i : vertices (faces F)) := position P i.val
  have he (i : V) : Q (e i) = P i := rfl
  have hs (j : vertices (faces F)) : P (e.symm j) = Q j := by
    rw [← he, RelIso.apply_symm_apply]
  apply congrArg sInf
  refine Set.Subset.antisymm ?_ (costs_subset e P Q he a z)
  have back := costs_subset e.symm Q P hs (e a) (e z)
  rw [RelIso.symm_apply_apply, RelIso.symm_apply_apply] at back
  exact back

theorem complete_liftedDisk (d : IsLiftedDisk G P F b U O L α ω) :
    ∃ (S : Finset Pt) (D : DelaunayTriangulation S) (j : G ↪g D.graph),
      (∀ a, (j a).val = P a) ∧
      ∀ a z, d_D D (j a) (j z) = pathDist G (fun i k => dist (P i) (P k)) a z := by
  let _ : Finite V := Finite.of_surjective _ d.vertices.2
  obtain ⟨_, _, _, _, S, D, e, h⟩ := (diskCircuit d).isometric_completion
    (fun i _ => boundaryVector d i) (faceSigns d) (boundaryAngles d)
  refine ⟨S, D, e.comp (graphIso d).toEmbedding, fun a => h.position (graphIso d a), ?_⟩
  exact fun a z => (h.distance _ _).trans (core_distance d a z)

theorem coreLowerContract (M : MatchingRootBounds) (h : MatchAngleBounds M)
    (hs : (GroupProfile.ofMatch M).SumBounds) : Interfaces.LowerContract M where
  exists_core ε hε := by
    obtain ⟨_, _, w, hd, _, hne, hr⟩ := GroupWord.exists_indexedCore_ofMatch M h hs hε
    obtain ⟨S, D, j, hp, hc⟩ := complete_liftedDisk hd
    refine ⟨S, D, j w.leftTerminal, j w.rightTerminal, ?_, ?_⟩
    · intro he
      exact hne ((hp _).symm.trans ((congrArg Subtype.val he).trans (hp _)))
    · rw [hc]
      change _ < _ / dist (j w.leftTerminal).val (j w.rightTerminal).val
      rw [hp, hp]
      exact hr

end DelaunayDirect.LowerBridge
