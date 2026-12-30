module

public import DelaunayDirect.GPMotion.CotangentMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Choose

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open scoped Classical

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T U : Triangle} {u v z : S}

def edgeOppositeSites (D : DelaunayTriangulation S) : Sym2 S → Finset S :=
  Sym2.lift ⟨oppositeSites D, oppositeSites_comm D⟩

@[simp] theorem edgeOppositeSites_mk (D : DelaunayTriangulation S) (u v : S) :
    edgeOppositeSites D s(u, v) = oppositeSites D u v := rfl

def triangleIncidences (S : Finset Pt) (T : Triangle) : Finset (Sym2 S × S) :=
  (Set.toFinite {p : Sym2 S × S | (T.vertices : Set Pt) =
    insert p.2.val (p.1.map Subtype.val : Set Pt)}).toFinset

theorem mem_triangleIncidences {p : Sym2 S × S} :
    p ∈ triangleIncidences S T ↔
      (T.vertices : Set Pt) = insert p.2.val (p.1.map Subtype.val : Set Pt) :=
  Set.Finite.mem_toFinset _

theorem mem_triangleIncidences_iff (hT : T ∈ D.triangles) :
    (s(u, v), z) ∈ triangleIncidences S T ↔ IncidentTriangle D u v T z.val := by
  simp only [mem_triangleIncidences, Sym2.map_mk, Sym2.coe_mk]
  exact ⟨fun he => ⟨hT, he⟩, IncidentTriangle.vertices⟩

theorem disjoint_triangleIncidences (S : Finset Pt) (hne : T ≠ U) :
    Disjoint (triangleIncidences S T) (triangleIncidences S U) := by
  refine Finset.disjoint_left.mpr fun _ ht hu => hne (triangle_eq_of_vertices_eq ?_)
  exact Finset.coe_injective ((mem_triangleIncidences.mp ht).trans
    (mem_triangleIncidences.mp hu).symm)

theorem mem_biUnion_triangleIncidences (D : DelaunayTriangulation S) (p : Sym2 S × S) :
    p ∈ D.triangles.biUnion (triangleIncidences S) ↔
      p.1 ∈ D.graph.edgeFinset ∧ p.2 ∈ edgeOppositeSites D p.1 := by
  obtain ⟨e, z⟩ := p
  induction e using Sym2.inductionOn with
  | mk u v =>
    simp only [Finset.mem_biUnion, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      edgeOppositeSites_mk, mem_oppositeSites]
    constructor
    · rintro ⟨T, hT, hp⟩
      have h := (mem_triangleIncidences_iff hT).mp hp
      exact ⟨h.adj, T, h⟩
    · rintro ⟨_, T, h⟩
      exact ⟨T, h.mem, (mem_triangleIncidences_iff h.mem).mpr h⟩

theorem card_oppositeSites_eq_card_incidentTriangles (D : DelaunayTriangulation S) (hne : u ≠ v) :
    (oppositeSites D u v).card = (incidentTriangles D u v).card := by
  have hex : ∀ z ∈ oppositeSites D u v, ∃ T, IncidentTriangle D u v T z.val :=
    fun _ hz => mem_oppositeSites.mp hz
  choose f hf using hex
  refine Finset.card_bij f (fun z hz => (hf z hz).incident) ?_ ?_
  · intro z hz a ha he
    have h := hf z hz
    rw [he] at h
    exact Subtype.ext (h.third_eq (hf a ha))
  · intro T ht
    obtain ⟨b, h⟩ := exists_incidentTriangle hne ht
    refine ⟨h.thirdSite, h.thirdSite_mem, triangle_eq_of_vertices_eq ?_⟩
    exact Finset.coe_injective ((hf _ h.thirdSite_mem).vertices.trans h.vertices.symm)

theorem card_edgeOppositeSites (D : DelaunayTriangulation S) (h : D.graph.Adj u v) :
    (edgeOppositeSites D s(u, v)).card =
      if midpoint ℝ u.val v.val ∈ interior (convexHull ℝ (S : Set Pt)) then 2 else 1 := by
  rw [edgeOppositeSites_mk, card_oppositeSites_eq_card_incidentTriangles D h.ne]
  split
  · exact card_incidentTriangles_eq_two D h ‹_›
  · exact card_incidentTriangles_eq_one D h ‹_›

theorem sum_edgeOppositeSites {M : Type*} [AddCommMonoid M]
    (D : DelaunayTriangulation S) (f : Sym2 S → S → M) :
    ∑ e ∈ D.graph.edgeFinset, ∑ z ∈ edgeOppositeSites D e, f e z =
      ∑ T ∈ D.triangles, ∑ p ∈ triangleIncidences S T, f p.1 p.2 := by
  rw [← Finset.sum_finset_product' _ _ _ (mem_biUnion_triangleIncidences D)]
  exact Finset.sum_biUnion fun _ _ _ _ hne => disjoint_triangleIncidences S hne

theorem exists_incidentTriangle_of_mem (hT : T ∈ D.triangles) :
    ∃ u v z : S, IncidentTriangle D u v T z.val := by
  obtain ⟨a, b, c, _, _, _, he⟩ := Finset.card_eq_three.mp T.card_vertices
  have hs := D.vertices_subset T hT
  rw [he] at hs
  exact ⟨⟨b, hs (by simp)⟩, ⟨c, hs (by simp)⟩, ⟨a, hs (by simp)⟩, hT, by simp [he]⟩

namespace IncidentTriangle

variable (h : IncidentTriangle D u v T z.val)
include h

theorem rotate : IncidentTriangle D z u T v.val := by
  refine ⟨h.mem, ?_⟩
  rw [h.vertices, Set.insert_comm v.val, Set.pair_comm v.val u.val]

theorem edge_eq_of_mem_triangleIncidences {e : Sym2 S}
    (he : (e, z) ∈ triangleIncidences S T) : e = s(u, v) := by
  have hs := (mem_triangleIncidences.mp he).subset
  apply Sym2.map.injective Subtype.val_injective
  rw [Sym2.map_mk, ← Sym2.mem_and_mem_iff (Subtype.val_injective.ne h.ne)]
  exact ⟨Or.resolve_left (hs h.left) (ne₁₂_of_not_collinear h.noncollinear).symm,
    Or.resolve_left (hs h.right) (ne₁₃_of_not_collinear h.noncollinear).symm⟩

theorem triangleIncidences_eq :
    triangleIncidences S T = {(s(u, v), z), (s(z, u), v), (s(v, z), u)} := by
  ext ⟨e, a⟩
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ha
    have hm : a.val ∈ (T.vertices : Set Pt) :=
      (mem_triangleIncidences.mp ha).symm.subset (Set.mem_insert _ _)
    have : a = z ∨ a = u ∨ a = v := by simpa [h.vertices] using hm
    rcases this with rfl | rfl | rfl
    · exact Or.inl (Prod.ext (h.edge_eq_of_mem_triangleIncidences ha) rfl)
    · exact Or.inr (Or.inr (Prod.ext (h.rotate.rotate.edge_eq_of_mem_triangleIncidences ha) rfl))
    · exact Or.inr (Or.inl (Prod.ext (h.rotate.edge_eq_of_mem_triangleIncidences ha) rfl))
  · rintro (he | he | he) <;> rw [he, mem_triangleIncidences_iff h.mem]
    · exact h
    · exact h.rotate
    · exact h.rotate.rotate

theorem sum_triangleIncidences {M : Type*} [AddCommMonoid M] (f : Sym2 S → S → M) :
    ∑ p ∈ triangleIncidences S T, f p.1 p.2 =
      f s(u, v) z + f s(z, u) v + f s(v, z) u := by
  rw [h.triangleIncidences_eq, Finset.sum_insert, Finset.sum_pair, add_assoc]
  · exact fun he => h.ne.symm (congrArg Prod.snd he)
  · simp [h.rotate.ne, h.rotate.rotate.ne.symm]

theorem side_cases {i j : S} (hne : i ≠ j) (hi : i.val ∈ T.vertices) (hj : j.val ∈ T.vertices) :
    s(i, j) = s(u, v) ∨ s(i, j) = s(z, u) ∨ s(i, j) = s(v, z) := by
  obtain ⟨b, k⟩ := exists_incidentTriangle hne (mem_incidentTriangles.mpr ⟨h.mem, hi, hj⟩)
  have hp : (s(i, j), k.thirdSite) ∈ triangleIncidences S T :=
    (mem_triangleIncidences_iff h.mem).mpr k
  simp only [h.triangleIncidences_eq, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
  exact hp.imp And.left (Or.imp And.left And.left)

end IncidentTriangle

def incidenceAngleRate (e : Sym2 S) (z : S) : (S → Pt) →L[ℝ] ℝ :=
  Sym2.lift ⟨fun u v => angleRate Subtype.val u z v, fun u v => angleRate_comm _ u z v⟩ e

@[simp] theorem incidenceAngleRate_mk (u v z : S) :
    incidenceAngleRate s(u, v) z = angleRate Subtype.val u z v := rfl

def triangleRateForm (T : Triangle) (w : S → Pt) : ℝ :=
  ∑ p ∈ triangleIncidences S T,
    edgeLogLengthRate Subtype.val p.1 w * incidenceAngleRate p.1 p.2 w

theorem IncidentTriangle.triangleRateForm_eq (h : IncidentTriangle D u v T z.val) (w : S → Pt) :
    triangleRateForm T w = triangleAngleForm Subtype.val u z v w := by
  rw [triangleRateForm, h.sum_triangleIncidences
    (fun e a => edgeLogLengthRate Subtype.val e w * incidenceAngleRate e a w)]
  simp only [triangleAngleForm, edgeLogLengthRate_mk, incidenceAngleRate_mk,
    logLengthRate_comm Subtype.val z u]

theorem triangleRateForm_nonneg (hT : T ∈ D.triangles) (w : S → Pt) :
    0 ≤ triangleRateForm T w := by
  obtain ⟨u, v, z, h⟩ := exists_incidentTriangle_of_mem hT
  rw [h.triangleRateForm_eq]
  apply triangleAngleForm_nonneg
  rw [Set.insert_comm]
  exact h.noncollinear

theorem sum_edgeLogLengthRate_mul_edgeAngleRate (D : DelaunayTriangulation S) (w : S → Pt) :
    ∑ e ∈ D.graph.edgeFinset, edgeLogLengthRate Subtype.val e w * edgeAngleRate D e w =
      ∑ T ∈ D.triangles, triangleRateForm T w := by
  refine Eq.trans ?_ (sum_edgeOppositeSites D
    (fun e z => edgeLogLengthRate Subtype.val e w * incidenceAngleRate e z w))
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.inductionOn with
  | mk u v =>
    rw [edgeAngleRate_apply, Finset.mul_sum]
    rfl

theorem sum_edgeLogLengthRate_mul_edgeAngleRate_nonneg (D : DelaunayTriangulation S) (w : S → Pt) :
    0 ≤ ∑ e ∈ D.graph.edgeFinset, edgeLogLengthRate Subtype.val e w * edgeAngleRate D e w := by
  rw [sum_edgeLogLengthRate_mul_edgeAngleRate]
  exact Finset.sum_nonneg fun _ hT => triangleRateForm_nonneg hT w

def HasTriangleRate (T : Triangle) (w : S → Pt) (ρ : ℝ) : Prop :=
  ∀ ⦃i j : S⦄, i ≠ j → i.val ∈ T.vertices → j.val ∈ T.vertices →
    logLengthRate Subtype.val i j w = ρ

theorem triangleRateForm_eq_zero_iff (hT : T ∈ D.triangles) (w : S → Pt) :
    triangleRateForm T w = 0 ↔ ∃ ρ, HasTriangleRate T w ρ := by
  obtain ⟨u, v, z, h⟩ := exists_incidentTriangle_of_mem hT
  have hn : ¬Collinear ℝ ({u.val, z.val, v.val} : Set Pt) := by
    rw [Set.insert_comm]
    exact h.noncollinear
  rw [h.triangleRateForm_eq, triangleAngleForm_eq_zero_iff hn]
  constructor
  · rintro ⟨huv, huz⟩
    refine ⟨logLengthRate Subtype.val v z w, fun i j hij hi hj => ?_⟩
    rw [← edgeLogLengthRate_mk Subtype.val i j]
    rcases h.side_cases hij hi hj with he | he | he
    · rw [he, edgeLogLengthRate_mk, huv]
    · rw [he, edgeLogLengthRate_mk, logLengthRate_comm Subtype.val z u, huz]
    · rw [he, edgeLogLengthRate_mk]
  · rintro ⟨ρ, hr⟩
    rw [hr h.ne h.left h.right, hr h.rotate.ne.symm h.left h.third,
      hr h.rotate.rotate.ne h.right h.third]
    exact ⟨rfl, rfl⟩

theorem sum_edgeLogLengthRate_mul_edgeAngleRate_eq_zero_iff
    (D : DelaunayTriangulation S) (w : S → Pt) :
    ∑ e ∈ D.graph.edgeFinset, edgeLogLengthRate Subtype.val e w * edgeAngleRate D e w = 0 ↔
      ∀ T ∈ D.triangles, ∃ ρ, HasTriangleRate T w ρ := by
  rw [sum_edgeLogLengthRate_mul_edgeAngleRate,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ ht => triangleRateForm_nonneg ht w)]
  exact forall_congr' fun _ => forall_congr' fun ht => triangleRateForm_eq_zero_iff ht w

theorem exists_triangleRate_of_edgeAngleRate_eq_zero {w : S → Pt}
    (hw : ∀ e ∈ D.graph.edgeFinset, edgeAngleRate D e w = 0) :
    ∀ T ∈ D.triangles, ∃ ρ, HasTriangleRate T w ρ := by
  apply (sum_edgeLogLengthRate_mul_edgeAngleRate_eq_zero_iff D w).mp
  exact Finset.sum_eq_zero fun e he => by rw [hw e he, mul_zero]

end DelaunayDirect.GPMotion
