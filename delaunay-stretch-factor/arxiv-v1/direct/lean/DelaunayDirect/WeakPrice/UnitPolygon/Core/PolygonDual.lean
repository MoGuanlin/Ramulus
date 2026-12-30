module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.Polygon
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Inv

@[expose] public section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open Geometry

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {a b c : ι} {e : Sym2 ι}

def dual (P : Polygon ι) : SimpleGraph P.faces where
  Adj f g := f.val ≠ g.val ∧ (faceSides f.val ∩ faceSides g.val).Nonempty
  symm := ⟨fun f g h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem dual_adj {f g : P.faces} : P.dual.Adj f g ↔
    f.val ≠ g.val ∧ (faceSides f.val ∩ faceSides g.val).Nonempty := Iff.rfl

instance (P : Polygon ι) : DecidableRel P.dual.Adj :=
  fun _ _ => decidable_of_iff _ dual_adj.symm

theorem card_incident_le_two (P : Polygon ι) (e : Sym2 ι) : (P.incident e).card ≤ 2 := by
  by_cases h : e ∈ P.edges
  · rw [edges_eq_boundary_union_hinges, Finset.mem_union, mem_boundary, mem_hinges] at h
    omega
  · rw [mem_edges] at h
    omega

theorem incident_of_shared_side {f g : P.faces} (hne : f.val ≠ g.val)
    (he : e ∈ faceSides f.val ∩ faceSides g.val) : P.incident e = {f.val, g.val} := by
  obtain ⟨hf, hg⟩ := Finset.mem_inter.mp he
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset (mem_incident.mpr ⟨f.property, hf⟩)
      (Finset.singleton_subset_iff.mpr (mem_incident.mpr ⟨g.property, hg⟩))
  · rw [Finset.card_pair hne]
    exact P.card_incident_le_two e

theorem hinge_of_shared_side {f g : P.faces} (hne : f.val ≠ g.val)
    (he : e ∈ faceSides f.val ∩ faceSides g.val) : e ∈ P.hinges := by
  rw [mem_hinges, incident_of_shared_side hne he, Finset.card_pair hne]

private theorem mem_pair_of_incident {f g : P.faces} (hi : P.incident e = {f.val, g.val})
    (k : P.faces) : k ∈ s(f, g) ↔ e ∈ faceSides k.val := by
  have hk : k.val ∈ P.incident e ↔ e ∈ faceSides k.val := by simp [mem_incident]
  rw [← hk, hi, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton,
    Subtype.val_inj, Subtype.val_inj]

theorem existsUnique_hinge_of_dualEdge (d : P.dual.edgeSet) :
    ∃! e : P.hinges, ∀ f : P.faces, f ∈ d.val ↔ e.val ∈ faceSides f.val := by
  obtain ⟨⟨f, g⟩, hd⟩ := d
  obtain ⟨hne, e, he⟩ := dual_adj.mp (P.dual.mem_edgeSet.mp hd)
  refine ⟨⟨e, hinge_of_shared_side hne he⟩, mem_pair_of_incident (incident_of_shared_side hne he), ?_⟩
  intro e' he'
  have hm : e'.val ∈ faceSides f.val ∩ faceSides g.val :=
    Finset.mem_inter.mpr ⟨(he' f).mp (Sym2.mem_mk_left ..), (he' g).mp (Sym2.mem_mk_right ..)⟩
  rw [faceSides_inter_eq_singleton (card_face f.property) (card_face g.property) hne he] at hm
  exact Subtype.ext (Finset.mem_singleton.mp hm)

theorem existsUnique_dualEdge_of_hinge (e : P.hinges) :
    ∃! d : P.dual.edgeSet, ∀ f : P.faces, f ∈ d.val ↔ e.val ∈ faceSides f.val := by
  obtain ⟨u, v, hne, hi⟩ := incident_hinge e.property
  obtain ⟨hu, heu⟩ := mem_incident.mp (show u ∈ P.incident e.val by simp [hi])
  obtain ⟨hv, hev⟩ := mem_incident.mp (show v ∈ P.incident e.val by simp [hi])
  let f : P.faces := ⟨u, hu⟩
  let g : P.faces := ⟨v, hv⟩
  have hadj : P.dual.Adj f g := dual_adj.mpr ⟨hne, e.val, Finset.mem_inter.mpr ⟨heu, hev⟩⟩
  have hm := mem_pair_of_incident (f := f) (g := g) hi
  refine ⟨⟨s(f, g), P.dual.mem_edgeSet.mpr hadj⟩, hm, ?_⟩
  intro d hd
  exact Subtype.ext (Sym2.ext fun k => (hd k).trans (hm k).symm)

def dualEdgeEquiv (P : Polygon ι) : P.dual.edgeSet ≃ P.hinges where
  toFun d := Fintype.choose _ (existsUnique_hinge_of_dualEdge d)
  invFun e := Fintype.choose _ (existsUnique_dualEdge_of_hinge e)
  left_inv d := (existsUnique_dualEdge_of_hinge _).unique
    (Fintype.choose_spec _ (existsUnique_dualEdge_of_hinge _))
    (Fintype.choose_spec _ (existsUnique_hinge_of_dualEdge d))
  right_inv e := (existsUnique_hinge_of_dualEdge _).unique
    (Fintype.choose_spec _ (existsUnique_hinge_of_dualEdge _))
    (Fintype.choose_spec _ (existsUnique_dualEdge_of_hinge e))

theorem mem_dualEdge_iff (d : P.dual.edgeSet) (f : P.faces) :
    f ∈ d.val ↔ (P.dualEdgeEquiv d).val ∈ faceSides f.val :=
  Fintype.choose_spec _ (existsUnique_hinge_of_dualEdge d) f

theorem shared_side_of_dual_adj {f g : P.faces} (h : P.dual.Adj f g) :
    faceSides f.val ∩ faceSides g.val = {(P.dualEdgeEquiv ⟨s(f, g), h⟩).val} := by
  apply faceSides_inter_eq_singleton (card_face f.property) (card_face g.property) (dual_adj.mp h).1
  exact Finset.mem_inter.mpr ⟨(mem_dualEdge_iff _ f).mp (Sym2.mem_mk_left ..),
    (mem_dualEdge_iff _ g).mp (Sym2.mem_mk_right ..)⟩

theorem shared_vertices_of_dual_adj {f g : P.faces} (h : P.dual.Adj f g) :
    f.val ∩ g.val = (P.dualEdgeEquiv ⟨s(f, g), h⟩).val.toFinset := by
  have hs := shared_side_of_dual_adj h
  rw [← faceSides_inter] at hs
  generalize (P.dualEdgeEquiv ⟨s(f, g), h⟩).val = e at hs ⊢
  obtain ⟨a, b⟩ := e
  obtain ⟨he, hu⟩ := Finset.eq_singleton_iff_unique_mem.mp hs
  obtain ⟨_, ha, hb⟩ := mk_mem_faceSides.mp he
  ext x
  rw [Sym2.mem_toFinset, Sym2.mem_iff]
  constructor
  · intro hx
    by_cases hax : a = x
    · exact .inl hax.symm
    · exact .inr (Sym2.congr_right.mp (hu s(a, x) (mk_mem_faceSides.mpr ⟨hax, ha, hx⟩)))
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

theorem card_dual_edgeSet (P : Polygon ι) : Nat.card P.dual.edgeSet = P.hinges.card := by
  rw [Nat.card_congr P.dualEdgeEquiv, Nat.card_eq_finsetCard]

def boundaryFace (he : e ∈ P.boundary) : P.faces :=
  ⟨_, Finset.choose_mem _ _ (incident_boundary he)⟩

theorem side_boundaryFace (he : e ∈ P.boundary) : e ∈ faceSides (boundaryFace he).val :=
  Finset.choose_property _ _ (incident_boundary he)

theorem eq_boundaryFace_iff (he : e ∈ P.boundary) {f : P.faces} :
    f = boundaryFace he ↔ e ∈ faceSides f.val := by
  constructor
  · rintro rfl
    exact side_boundaryFace he
  · intro hf
    exact Subtype.ext ((incident_boundary he).unique ⟨f.property, hf⟩
      ⟨(boundaryFace he).property, side_boundaryFace he⟩)

section Attach

variable (hab : s(a, b) ∈ P.boundary) (hc : c ∉ P.vertices)

def dualAttach : P.dual ↪g (P.attach hab hc).dual where
  toFun f := ⟨f.val, Finset.mem_insert_of_mem f.property⟩
  inj' := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' := Iff.rfl

@[simp] theorem dualAttach_val (f : P.faces) : (dualAttach hab hc f).val = f.val := rfl

def earFace : (P.attach hab hc).faces := ⟨{a, b, c}, Finset.mem_insert_self ..⟩

@[simp] theorem earFace_val : (earFace hab hc).val = {a, b, c} := rfl

theorem eq_earFace_or (g : (P.attach hab hc).faces) :
    g = earFace hab hc ∨ ∃ f : P.faces, g = dualAttach hab hc f := by
  rcases Finset.mem_insert.mp g.property with h | h
  · exact .inl (Subtype.ext h)
  · exact .inr ⟨⟨g.val, h⟩, rfl⟩

theorem earFace_adj_dualAttach_iff (f : P.faces) :
    (P.attach hab hc).dual.Adj (earFace hab hc) (dualAttach hab hc f) ↔
      s(a, b) ∈ faceSides f.val := by
  obtain ⟨hne, hac, hbc⟩ := ear_distinct hab hc
  have htip : c ∉ f.val := fun h => hc (mem_vertices.mpr ⟨_, f.property, h⟩)
  have hnew := (ne_of_mem_of_not_mem f.property (ear_notMem hc a b)).symm
  rw [dual_adj, earFace_val, dualAttach_val, faceSides_triple hne hac hbc]
  simp [hnew, Finset.Nonempty, or_and_right, exists_or, mk_mem_faceSides, htip]

theorem earFace_adj_iff (g : (P.attach hab hc).faces) :
    (P.attach hab hc).dual.Adj (earFace hab hc) g ↔
      g = dualAttach hab hc (boundaryFace hab) := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := (eq_earFace_or hab hc g).resolve_left h.ne'
    exact congrArg (dualAttach hab hc)
      ((eq_boundaryFace_iff hab).mpr ((earFace_adj_dualAttach_iff hab hc f).mp h))
  · rintro rfl
    exact (earFace_adj_dualAttach_iff hab hc _).mpr (side_boundaryFace hab)

end Attach

theorem dual_connected (P : Polygon ι) : P.dual.Connected := by
  induction P using inductionOn with
  | @base a b c hab hac hbc =>
    exact SimpleGraph.Connected.of_subsingleton (V := ↥({{a, b, c}} : Finset (Finset ι)))
  | step Q hab hc ih =>
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨dualAttach hab hc (boundaryFace hab), fun g => ?_⟩
    rcases eq_earFace_or hab hc g with rfl | ⟨f, rfl⟩
    · exact ((earFace_adj_iff hab hc _).mpr rfl).symm.reachable
    · exact (ih (boundaryFace hab) f).map (dualAttach hab hc).toHom

theorem dual_isTree (P : Polygon ι) : P.dual.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨P.dual_connected, ?_⟩
  rw [card_dual_edgeSet, Nat.card_eq_finsetCard, P.disk_count]

theorem existsUnique_dual_path (f g : P.faces) : ∃! p : P.dual.Walk f g, p.IsPath :=
  (SimpleGraph.isTree_iff_existsUnique_path.mp P.dual_isTree).2 f g

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
