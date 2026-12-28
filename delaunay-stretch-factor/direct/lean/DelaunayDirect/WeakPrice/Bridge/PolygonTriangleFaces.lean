module

public import DelaunayDirect.WeakPrice.Bridge.PolygonTransverseCrossings
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open EuclideanGeometry Real Set SaturatedPrice Geometry.TerminalNormalization

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {a c : P.faces}

def faceNumbering (f : P.faces) : Fin 3 ≃ f.val :=
  (Finset.equivFinOfCardEq (card_face f.property)).symm

def faceVertex (f : P.faces) (i : Fin 3) : P.vertices :=
  ⟨(faceNumbering f i).val, mem_vertices.mpr ⟨_, f.property, (faceNumbering f i).property⟩⟩

theorem faceVertex_mem (f : P.faces) (i : Fin 3) : (faceVertex f i).val ∈ f.val :=
  (faceNumbering f i).property

theorem faceVertex_injective (f : P.faces) : Function.Injective (faceVertex f) :=
  fun _ _ h => (faceNumbering f).injective
    (Subtype.ext (congrArg (Subtype.val : P.vertices → ι) h))

theorem range_val_faceVertex (f : P.faces) :
    range (fun i => (faceVertex f i).val) = (f.val : Set ι) :=
  ((faceNumbering f).surjective.range_comp (Subtype.val : f.val → ι)).trans Subtype.range_val

theorem mem_range_faceVertex {f : P.faces} {v : P.vertices} :
    v ∈ range (faceVertex f) ↔ v.val ∈ f.val := by
  change _ ↔ v.val ∈ (f.val : Set ι)
  rw [← range_val_faceVertex]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

theorem range_faceVertex (f : P.faces) :
    range (faceVertex f) = {v : P.vertices | v.val ∈ f.val} :=
  Set.ext fun _ => mem_range_faceVertex

theorem faceVertex_adj (f : P.faces) {i k : Fin 3} (hne : i ≠ k) :
    P.edgeGraph.Adj (faceVertex f i) (faceVertex f k) :=
  edgeGraph_adj_iff_common_face.mpr
    ⟨(faceVertex_injective f).ne hne, f, faceVertex_mem f i, faceVertex_mem f k⟩

def faceTriangle (hX : P.Nondegenerate X) (f : P.faces) : Affine.Triangle ℝ ℂ where
  points := (developedGraph X).point ∘ faceVertex f
  independent := by
    have h : AffineIndependent ℝ (X ∘ faceVertex f) := by
      rw [← affineIndepOn_range_iff (faceVertex_injective f), range_faceVertex]
      exact hX f
    exact ofComplex.symm.toLinearEquiv.toAffineEquiv.affineIndependent_iff.mpr h

theorem faceTriangle_points (hX : P.Nondegenerate X) (f : P.faces) (i : Fin 3) :
    (faceTriangle hX f).points i = (developedGraph X).point (faceVertex f i) := rfl

theorem faceTriangle_hingeAngle (hX : P.Nondegenerate X) (f : P.faces)
    (e : Equiv.Perm (Fin 3)) :
    TrianglePath.hingeAngle (faceTriangle hX f) e =
      ∠ (X (faceVertex f (e 0))) (X (faceVertex f (e 2))) (X (faceVertex f (e 1))) :=
  developedGraph_angle X _ _ _

theorem existsUnique_faceOrder {f : P.faces} {u v w : P.vertices}
    (hf : f.val = {u.val, v.val, w.val}) :
    ∃! e : Equiv.Perm (Fin 3), faceVertex f ∘ e = ![u, v, w] := by
  have h : range ![u, v, w] = range (faceVertex f) := by
    ext x
    rw [mem_range_faceVertex, hf]
    simp [or_comm, or_left_comm]
  obtain ⟨p, hp⟩ := range_subset_range_iff_exists_comp.mp h.le
  have hs : Function.Surjective p := by
    intro i
    obtain ⟨k, hk⟩ := h.ge (mem_range_self i)
    rw [hp] at hk
    exact ⟨k, faceVertex_injective f hk⟩
  refine ⟨Equiv.ofBijective p hs.bijective_of_finite, hp.symm, ?_⟩
  intro e he
  exact Equiv.ext fun k => faceVertex_injective f (congrFun (he.trans hp) k)

theorem faceVertex_triple (f : P.faces) (e : Equiv.Perm (Fin 3)) :
    f.val = {(faceVertex f (e 0)).val, (faceVertex f (e 1)).val, (faceVertex f (e 2)).val} := by
  ext x
  rw [← Finset.mem_coe, ← range_val_faceVertex, ← e.surjective.range_comp]
  simp only [mem_range, Function.comp_apply, Fin.exists_fin_succ]
  simp [eq_comm]

def walkFace (r : P.dual.Walk a c) (i : Fin (r.darts.length + 1)) : P.faces :=
  r.getVert i.val

@[simp] theorem walkFace_zero (r : P.dual.Walk a c) : walkFace r 0 = a :=
  r.getVert_zero

@[simp] theorem walkFace_last (r : P.dual.Walk a c) : walkFace r (Fin.last _) = c := by
  rw [walkFace, Fin.val_last, r.length_darts, r.getVert_length]

structure CrossingOrders (r : P.dual.Walk a c) (j : Fin r.darts.length) where
  exitOrder : Equiv.Perm (Fin 3)
  entryOrder : Equiv.Perm (Fin 3)
  edge : crossingEdge r j = s((faceVertex (walkFace r j.castSucc) (exitOrder 0)).val,
    (faceVertex (walkFace r j.castSucc) (exitOrder 1)).val)
  shared : ∀ k, k ≠ 2 → faceVertex (walkFace r j.succ) (entryOrder k) =
    faceVertex (walkFace r j.castSucc) (exitOrder k)
  tips_ne : faceVertex (walkFace r j.castSucc) (exitOrder 2) ≠
    faceVertex (walkFace r j.succ) (entryOrder 2)

def crossingOrders (r : P.dual.Walk a c) (j : Fin r.darts.length) : CrossingOrders r j := by
  apply Classical.choice
  obtain ⟨u, v, w, z, he, hf, hg, hne⟩ := exists_crossingEdge_triples r j
  obtain ⟨e, hexit, _⟩ := existsUnique_faceOrder hf
  obtain ⟨d, hentry, _⟩ := existsUnique_faceOrder hg
  have h₁ : ∀ k, faceVertex (walkFace r j.castSucc) (e k) = ![u, v, w] k := congrFun hexit
  have h₂ : ∀ k, faceVertex (walkFace r j.succ) (d k) = ![u, v, z] k := congrFun hentry
  refine ⟨⟨e, d, ?_, ?_, ?_⟩⟩
  · rw [h₁, h₁]
    exact he
  · simp [Fin.forall_fin_succ, h₁, h₂]
  · rw [h₁, h₂]
    exact hne

namespace CrossingOrders

variable {r : P.dual.Walk a c} {j : Fin r.darts.length} (o : CrossingOrders r j)

theorem entry_edge :
    crossingEdge r j = s((faceVertex (walkFace r j.succ) (o.entryOrder 0)).val,
      (faceVertex (walkFace r j.succ) (o.entryOrder 1)).val) := by
  rw [o.shared 0 (by decide), o.shared 1 (by decide), o.edge]

theorem entry_tip_notMem :
    (faceVertex (walkFace r j.succ) (o.entryOrder 2)).val ∉ crossingEdge r j := by
  rw [o.entry_edge, Sym2.mem_iff]
  simp [(faceVertex_injective _).eq_iff]

theorem shared_points (hX : P.Nondegenerate X) (k : Fin 3) (hk : k ≠ 2) :
    (faceTriangle hX (walkFace r j.succ)).points (o.entryOrder k) =
      (faceTriangle hX (walkFace r j.castSucc)).points (o.exitOrder k) :=
  congrArg (developedGraph X).point (o.shared k hk)

theorem hingeAngle_add_le_pi (hX : P.LegalPlacement X) :
    TrianglePath.hingeAngle (faceTriangle hX.nondegenerate (walkFace r j.castSucc)) o.exitOrder +
      TrianglePath.hingeAngle (faceTriangle hX.nondegenerate (walkFace r j.succ))
        o.entryOrder ≤ π := by
  have hf := faceVertex_triple (walkFace r j.castSucc) o.exitOrder
  have hg := faceVertex_triple (walkFace r j.succ) o.entryOrder
  rw [faceTriangle_hingeAngle, faceTriangle_hingeAngle]
  rw [o.shared 0 (by decide), o.shared 1 (by decide)] at hg ⊢
  exact hX.hinge (hf ▸ (walkFace r j.castSucc).property) (hg ▸ (walkFace r j.succ).property)
    o.tips_ne

end CrossingOrders

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
