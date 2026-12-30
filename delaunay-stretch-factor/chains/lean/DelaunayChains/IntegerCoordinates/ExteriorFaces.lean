import DelaunayChains.IntegerCoordinates.ExteriorGraph

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Finset
open scoped Classical

variable {X : Finset Pt} (DX : DelaunayTriangulation X)
  {T : Triangle} {e : Sym2 X} {u v : X} {f : Triangle ⊕ Sym2 X}

def exteriorFaces : Finset (Triangle ⊕ Sym2 X) :=
  DX.triangles.disjSum (boundaryEdges X)

@[simp] theorem inl_mem_exteriorFaces : Sum.inl T ∈ exteriorFaces DX ↔ T ∈ DX.triangles :=
  inl_mem_disjSum

@[simp] theorem inr_mem_exteriorFaces : Sum.inr e ∈ exteriorFaces DX ↔ e ∈ boundaryEdges X :=
  inr_mem_disjSum

def exteriorFaceVertices : Triangle ⊕ Sym2 X → Finset (Option X)
  | .inl T => (T.vertices.subtype (· ∈ X)).map Function.Embedding.some
  | .inr e => e.toFinset.insertNone

@[simp] theorem none_notMem_exteriorFaceVertices_inl :
    none ∉ exteriorFaceVertices (X := X) (.inl T) := by
  simp [exteriorFaceVertices, mem_map]

@[simp] theorem some_mem_exteriorFaceVertices_inl :
    some u ∈ exteriorFaceVertices (.inl T) ↔ u.val ∈ T.vertices :=
  (mem_map' Function.Embedding.some).trans mem_subtype

@[simp] theorem none_mem_exteriorFaceVertices_inr :
    none ∈ exteriorFaceVertices (.inr e) := none_mem_insertNone

@[simp] theorem some_mem_exteriorFaceVertices_inr :
    some u ∈ exteriorFaceVertices (.inr e) ↔ u ∈ e :=
  some_mem_insertNone.trans Sym2.mem_toFinset

theorem card_exteriorFaceVertices (hf : f ∈ exteriorFaces DX) :
    (exteriorFaceVertices f).card = 3 := by
  rcases f with T | e
  · have hs := DX.vertices_subset T ((inl_mem_exteriorFaces DX).mp hf)
    rw [exteriorFaceVertices, card_map, card_subtype, filter_eq_self.mpr (fun _ h => hs h),
      T.card_vertices]
  have he : e ∈ (boundaryGraph X).edgeFinset := (inr_mem_exteriorFaces DX).mp hf
  rw [exteriorFaceVertices, card_insertNone,
    Sym2.card_toFinset_of_not_isDiag e (SimpleGraph.not_isDiag_of_mem_edgeFinset he)]

theorem exteriorFaceVertices_injOn :
    Set.InjOn exteriorFaceVertices (exteriorFaces DX : Set (Triangle ⊕ Sym2 X)) := by
  rintro (T | e) hf (U | d) hg heq
  · have h (a : X) : a.val ∈ T.vertices ↔ a.val ∈ U.vertices := by
      simpa only [some_mem_exteriorFaceVertices_inl] using Finset.ext_iff.mp heq (some a)
    have ht := DX.vertices_subset T ((inl_mem_exteriorFaces DX).mp hf)
    have hu := DX.vertices_subset U ((inl_mem_exteriorFaces DX).mp hg)
    exact congrArg Sum.inl (vertices_injective (Subset.antisymm
      (fun p hp => (h ⟨p, ht hp⟩).mp hp) (fun p hp => (h ⟨p, hu hp⟩).mpr hp)))
  · exact (none_notMem_exteriorFaceVertices_inl
      (heq.symm ▸ none_mem_exteriorFaceVertices_inr (e := d))).elim
  · exact (none_notMem_exteriorFaceVertices_inl
      (heq ▸ none_mem_exteriorFaceVertices_inr (e := e))).elim
  refine congrArg Sum.inr (Sym2.ext fun a => ?_)
  simpa only [some_mem_exteriorFaceVertices_inr] using Finset.ext_iff.mp heq (some a)

theorem exteriorGraph_adj_of_mem_face (hf : f ∈ exteriorFaces DX) {a b : Option X}
    (ha : a ∈ exteriorFaceVertices f) (hb : b ∈ exteriorFaceVertices f) (hne : a ≠ b) :
    (exteriorGraph DX).Adj a b := by
  rcases f with T | e
  · rcases a with _ | u
    · exact (none_notMem_exteriorFaceVertices_inl ha).elim
    rcases b with _ | v
    · exact (none_notMem_exteriorFaceVertices_inl hb).elim
    exact (exteriorGraph_adj_some_some DX).mpr ⟨fun h => hne (congrArg some h), T,
      (inl_mem_exteriorFaces DX).mp hf, some_mem_exteriorFaceVertices_inl.mp ha,
      some_mem_exteriorFaceVertices_inl.mp hb⟩
  have he := (inr_mem_exteriorFaces DX).mp hf
  cases a <;> cases b
  · exact (hne rfl).elim
  · exact hullSite_of_mem_boundaryEdge he (some_mem_exteriorFaceVertices_inr.mp hb)
  · exact hullSite_of_mem_boundaryEdge he (some_mem_exteriorFaceVertices_inr.mp ha)
  have h := (Sym2.mem_and_mem_iff (fun h => hne (congrArg some h))).mp
    ⟨some_mem_exteriorFaceVertices_inr.mp ha, some_mem_exteriorFaceVertices_inr.mp hb⟩
  exact boundaryGraph_le DX (mem_boundaryEdges.mp (h ▸ he))

def exteriorEdgeFaces (a b : Option X) : Finset (Triangle ⊕ Sym2 X) :=
  (exteriorFaces DX).filter fun f => a ∈ exteriorFaceVertices f ∧ b ∈ exteriorFaceVertices f

theorem exteriorEdgeFaces_comm (a b : Option X) :
    exteriorEdgeFaces DX a b = exteriorEdgeFaces DX b a :=
  filter_congr fun _ _ => and_comm

theorem existsUnique_exterior_third {a b : Option X} (hne : a ≠ b)
    (hf : f ∈ exteriorEdgeFaces DX a b) :
    ∃! c, c ∈ exteriorFaceVertices f ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨hm, ha, hb⟩ := mem_filter.mp hf
  have hs : ({a, b} : Finset _) ⊆ exteriorFaceVertices f :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have h : (exteriorFaceVertices f \ {a, b}).card = 1 := by
    rw [card_sdiff_of_subset hs, card_exteriorFaceVertices DX hm, card_pair hne]
  simpa only [mem_sdiff, mem_insert, mem_singleton, not_or] using card_eq_one_iff_existsUnique.mp h

theorem exteriorEdgeFaces_none_some (u : X) :
    exteriorEdgeFaces DX none (some u) =
      ((boundaryEdges X).filter (u ∈ ·)).map Function.Embedding.inr := by
  ext (T | e) <;> simp [exteriorEdgeFaces, mem_map]

theorem exteriorEdgeFaces_some_some (hne : u ≠ v) :
    exteriorEdgeFaces DX (some u) (some v) =
      (edgeFaces DX s(u, v)).disjSum ((boundaryEdges X).filter (· = s(u, v))) := by
  ext (T | e)
  · simp only [exteriorEdgeFaces, mem_filter, inl_mem_exteriorFaces,
      some_mem_exteriorFaceVertices_inl, inl_mem_disjSum, mem_edgeFaces, and_iff_right hne]
  simp only [exteriorEdgeFaces, mem_filter, inr_mem_exteriorFaces,
    some_mem_exteriorFaceVertices_inr, inr_mem_disjSum, Sym2.mem_and_mem_iff hne]

theorem card_exteriorEdgeFaces {a b : Option X} (hab : (exteriorGraph DX).Adj a b) :
    (exteriorEdgeFaces DX a b).card = 2 := by
  have apex (u : X) (hu : u.val ∈ hullSites X) :
      (exteriorEdgeFaces DX none (some u)).card = 2 := by
    rw [exteriorEdgeFaces_none_some, card_map, card_boundaryEdges_at DX hu]
  rcases a with _ | u <;> rcases b with _ | v
  · exact (hab.ne rfl).elim
  · exact apex v hab
  · rw [exteriorEdgeFaces_comm]
    exact apex u hab
  have huv := (exteriorGraph_adj_some_some DX).mp hab
  have he := SimpleGraph.mem_edgeFinset.mpr (DX.graph.mem_edgeSet.mpr huv)
  rw [exteriorEdgeFaces_some_some DX huv.ne, card_disjSum, card_edgeFaces DX he, filter_eq']
  split <;> simp

theorem exteriorGraph_adj_iff {a b : Option X} :
    (exteriorGraph DX).Adj a b ↔ a ≠ b ∧ ∃ f ∈ exteriorFaces DX,
      a ∈ exteriorFaceVertices f ∧ b ∈ exteriorFaceVertices f := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := card_pos.mp ((card_exteriorEdgeFaces DX h).symm ▸ (by decide : 0 < 2))
    exact ⟨h.ne, f, mem_filter.mp hf⟩
  rintro ⟨hne, f, hf, ha, hb⟩
  exact exteriorGraph_adj_of_mem_face DX hf ha hb hne

theorem card_exteriorFaces_add : (exteriorFaces DX).card + 2 = 2 * X.card := by
  rw [exteriorFaces, card_disjSum, card_boundaryEdges DX, add_right_comm, card_triangles_add]

theorem card_exteriorFaces : (exteriorFaces DX).card = 2 * X.card - 2 := by
  rw [← card_exteriorFaces_add DX, Nat.add_sub_cancel]

theorem exterior_euler :
    Fintype.card (Option X) + (exteriorFaces DX).card = (exteriorGraph DX).edgeFinset.card + 2 := by
  rw [card_exteriorVertices]
  have hf := card_exteriorFaces_add DX
  have he := card_exteriorGraph_edges_add DX
  omega

end DelaunayChains.IntegerCoordinates
