module

public import DelaunayDirect.WeakPrice.Bridge.FanSpokeMarks

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open AffineMap Polygon

structure Polygon.RealizesMarks {X M : Type} [DecidableEq X] (P : Polygon X)
    (Z : P.vertices → Point) (A : Faces M) (v : X → M) (φ : M → P.vertices → ℝ) : Prop where
  mem : ∀ p, φ p ∈ P.realization
  vertex : ∀ x : P.vertices, φ (v x.val) = P.vertex x
  leg : ∀ ⦃p q d⦄, A.leg p q d →
    (∃ f : P.faces, φ p ∈ P.simplex f.val ∧ φ q ∈ P.simplex f.val) ∧
    dist (P.develop Z (φ p)) (P.develop Z (φ q)) = d

namespace FanCap.Base

variable {b : ℕ} {X M : Type} [DecidableEq X] {F : FanCap b} {G : WeightedGraph X}
    (B : F.Base G) {P : Polygon X} (h : s(B.u, B.v) ∈ P.boundary)

def fanInclusion : (P.vertices → ℝ) →L[ℝ] ((B.fanPolygon h).vertices → ℝ) :=
  LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ
    (fun v : P.vertices => (B.fanPolygon h).vertex (B.fanOldVertex h v)))

theorem fanInclusion_apply (x : P.vertices → ℝ) :
    B.fanInclusion h x = ∑ v, x v • (B.fanPolygon h).vertex (B.fanOldVertex h v) := rfl

@[simp] theorem fanInclusion_vertex (v : P.vertices) :
    B.fanInclusion h (P.vertex v) = (B.fanPolygon h).vertex (B.fanOldVertex h v) := by
  simp [fanInclusion, vertex]

@[simp] theorem fanInclusion_lineMap (x y : P.vertices → ℝ) (r : ℝ) :
    B.fanInclusion h (lineMap x y r) = lineMap (B.fanInclusion h x) (B.fanInclusion h y) r :=
  (B.fanInclusion h).toLinearMap.toAffineMap.apply_lineMap x y r

@[simp] theorem fanInclusion_apply_old (x : P.vertices → ℝ) (v : P.vertices) :
    B.fanInclusion h x (B.fanOldVertex h v) = x v := by
  simp [fanInclusion_apply, Finset.sum_apply, vertex, Pi.single_apply]

@[simp] theorem fanInclusion_apply_tip (x : P.vertices → ℝ) (i : Fin (F.J - 1)) :
    B.fanInclusion h x (B.fanTip h i) = 0 := by
  simp [fanInclusion_apply, Finset.sum_apply, vertex, Subtype.ext_iff]

theorem fanInclusion_injective : Function.Injective (B.fanInclusion h) := by
  intro x y he
  funext v
  simpa using congrFun he (B.fanOldVertex h v)

theorem fanOldVertex_image (s : Finset X) :
    B.fanOldVertex h '' {v : P.vertices | v.val ∈ s} =
      {v : (B.fanPolygon h).vertices | v.val ∈ s.map Function.Embedding.inl} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Finset.mem_map.mpr ⟨u.val, hu, rfl⟩
  · intro hv
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hv
    change Sum.inl x = v.val at he
    have hx' : Sum.inl x ∈ (B.fanPolygon h).vertices := he.symm ▸ v.property
    exact ⟨⟨x, (B.inl_mem_fanPolygon_vertices h x).mp hx'⟩, hx, Subtype.ext he⟩

theorem fanInclusion_image_simplex (s : Finset X) :
    B.fanInclusion h '' P.simplex s = (B.fanPolygon h).simplex (s.map Function.Embedding.inl) := by
  rw [simplex_eq_convexHull, simplex_eq_convexHull, ← B.fanOldVertex_image h s]
  refine ((B.fanInclusion h).toLinearMap.image_convexHull _).trans ?_
  simp only [ContinuousLinearMap.coe_coe, Set.image_image, fanInclusion_vertex]

@[simp] theorem fanInclusion_mem_simplex_iff {x : P.vertices → ℝ} (s : Finset X) :
    B.fanInclusion h x ∈ (B.fanPolygon h).simplex (s.map Function.Embedding.inl) ↔
      x ∈ P.simplex s := by
  rw [← B.fanInclusion_image_simplex h, (B.fanInclusion_injective h).mem_set_image]

theorem fanInclusion_mapsTo_realization :
    Set.MapsTo (B.fanInclusion h) P.realization (B.fanPolygon h).realization := by
  intro x hx
  obtain ⟨f, hf⟩ := mem_realization.mp hx
  exact face_subset_realization ⟨_, (B.map_mem_fanPolygon_faces_iff h _).mpr f.property⟩
    ((B.fanInclusion_mem_simplex_iff h _).mpr hf)

theorem fanInclusion_common_face {x y : P.vertices → ℝ}
    (hf : ∃ f : P.faces, x ∈ P.simplex f.val ∧ y ∈ P.simplex f.val) :
    ∃ g : (B.fanPolygon h).faces, B.fanInclusion h x ∈ (B.fanPolygon h).simplex g.val ∧
      B.fanInclusion h y ∈ (B.fanPolygon h).simplex g.val := by
  obtain ⟨f, hx, hy⟩ := hf
  exact ⟨⟨_, (B.map_mem_fanPolygon_faces_iff h _).mpr f.property⟩,
    (B.fanInclusion_mem_simplex_iff h _).mpr hx, (B.fanInclusion_mem_simplex_iff h _).mpr hy⟩

variable {Z : P.vertices → Point} {Y : (B.fanPolygon h).vertices → Point}
    (he : ∀ v, Y (B.fanOldVertex h v) = Z v)

include he in
theorem develop_fanInclusion (x : P.vertices → ℝ) :
    (B.fanPolygon h).develop Y (B.fanInclusion h x) = P.develop Z x := by
  rw [fanInclusion_apply, map_sum, P.develop_apply Z]
  simp only [map_smul, develop_vertex, he]

variable (φ : M → P.vertices → ℝ)

def extendPolygonMark : F.WithMarks M → (B.fanPolygon h).vertices → ℝ :=
  B.fanPolygonMark h (B.fanInclusion h ∘ φ)

@[simp] theorem extendPolygonMark_inl (p : M) :
    B.extendPolygonMark h φ (.inl p) = B.fanInclusion h (φ p) := rfl

@[simp] theorem extendPolygonMark_inr (i : Fin (F.J - 1)) (z : Set.Ioc (0 : ℝ) 1) :
    B.extendPolygonMark h φ (.inr (i, z)) =
      lineMap ((B.fanPolygon h).vertex (B.fanCenter h))
        ((B.fanPolygon h).vertex (B.fanTip h i)) z.val := rfl

variable {φ}

theorem extendPolygonMark_mem_realization (hφ : ∀ p, φ p ∈ P.realization) (p : F.WithMarks M) :
    B.extendPolygonMark h φ p ∈ (B.fanPolygon h).realization :=
  B.fanPolygonMark_mem_realization h _ (fun x => B.fanInclusion_mapsTo_realization h (hφ x)) p

theorem extendPolygonMark_vertexMark (v : X → M)
    (hv : ∀ x : P.vertices, φ (v x.val) = P.vertex x) (x : (B.fanPolygon h).vertices) :
    B.extendPolygonMark h φ (F.vertexMark v x.val) = (B.fanPolygon h).vertex x := by
  apply B.fanPolygonMark_vertexMark h _ v _ x
  intro u
  rw [Function.comp_apply, hv, fanInclusion_vertex]

variable {base : unitInterval → M}
    (hbase : ∀ z, φ (base z) = lineMap
      (P.vertex ⟨B.u, (edge_vertices (P.boundary_subset_edges h)).2.1⟩)
      (P.vertex ⟨B.v, (edge_vertices (P.boundary_subset_edges h)).2.2⟩) z.val)

include hbase

theorem fanInclusion_base (z : unitInterval) :
    (B.fanInclusion h ∘ φ) (base z) =
      lineMap ((B.fanPolygon h).vertex (B.fanCenter h))
        ((B.fanPolygon h).vertex (B.fanBaseEnd h)) z.val := by
  rw [Function.comp_apply, hbase, fanInclusion_lineMap, fanInclusion_vertex, fanInclusion_vertex]
  rfl

theorem extendPolygonMark_spokeMark {i : ℕ} (hi : i + 1 ≤ F.J) (z : unitInterval) :
    B.extendPolygonMark h φ (F.spokeMark base i z) =
      lineMap ((B.fanPolygon h).vertex (B.fanCenter h))
        ((B.fanPolygon h).vertex (B.fanSpokeEnd h ⟨i, hi⟩)) z.val :=
  B.fanPolygonMark_spokeMark h (B.fanInclusion_base h hbase) hi z

include he

theorem extendPolygonMark_realizesMarks {A : Faces M} {v : X → M}
    (hY : (B.fanPolygon h).RealizesLengths B.attach.weight Y)
    (hφ : P.RealizesMarks Z A v φ) :
    (B.fanPolygon h).RealizesMarks Y (F.attachFaces base A) (F.vertexMark v)
      (B.extendPolygonMark h φ) where
  mem := B.extendPolygonMark_mem_realization h hφ.mem
  vertex := B.extendPolygonMark_vertexMark h v hφ.vertex
  leg := by
    intro p q d leg
    refine B.fanPolygonMark_leg h (B.fanInclusion_base h hbase) hY (A := A) ?_ leg
    intro x y D old
    obtain ⟨hf, hd⟩ := hφ.leg old
    refine ⟨B.fanInclusion_common_face h hf, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, B.develop_fanInclusion h he,
      B.develop_fanInclusion h he, hd]

end FanCap.Base

end DelaunayDirect.WeakPrice.UnitPolygon
