import DelaunayChains.IntegerCoordinates.RoundedGeneralPosition

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open SimpleGraph

variable {r : ℝ} (hr : 0 < r)

def scaledTriangle (T : Triangle) : Triangle where
  vertices := T.vertices.image (r • ·)
  card_vertices := (Finset.card_image_of_injective _ (smul_right_injective Pt hr.ne')).trans
    T.card_vertices
  circumdisk := ⟨r • T.circumdisk.center, r * T.circumdisk.radius,
    mul_pos hr T.circumdisk.radius_pos⟩
  on_circle := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    change dist (r • p) (r • T.circumdisk.center) = r * T.circumdisk.radius
    rw [dist_smul₀, Real.norm_of_nonneg hr.le, (T.circumdisk.mem_circle p).mp (T.on_circle hp)]

variable {X Y : Finset Pt} (DX : DelaunayTriangulation X) (DY : DelaunayTriangulation Y)
  (gpY : GeneralPosition Y) (e : X ≃ Y) (he : ∀ x, (e x).val = r • x.val)

include hr he in
theorem inverse_scaling (z : Y) : (e.symm z).val = r⁻¹ • z.val := by
  obtain ⟨u, rfl⟩ := e.surjective z
  rw [e.symm_apply_apply, he, inv_smul_smul₀ hr.ne']

include gpY he in
theorem scaledTriangle_mem {T : Triangle} (ht : T ∈ DX.triangles) :
    scaledTriangle hr T ∈ DY.triangles := by
  apply (mem_triangles_iff gpY DY).mpr
  constructor
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    let x : X := ⟨p, DX.vertices_subset T ht hp⟩
    exact (he x) ▸ (e x).property
  · intro z hz
    obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
    have hz' : z = r • x.val := (congrArg Subtype.val hx.symm).trans (he x)
    change ¬dist z (r • T.circumdisk.center) < r * T.circumdisk.radius
    rw [hz', dist_smul₀, Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]
    exact DX.empty_disk T ht _ x.property

include gpY he in
theorem image_scaledTriangle (gpX : GeneralPosition X) :
    scaledTriangle hr '' (DX.triangles : Set Triangle) = (DY.triangles : Set Triangle) := by
  ext T
  constructor
  · rintro ⟨U, hu, rfl⟩
    exact scaledTriangle_mem hr DX DY gpY e he hu
  intro ht
  refine ⟨_, scaledTriangle_mem (inv_pos.mpr hr) DY DX gpX e.symm
    (inverse_scaling hr e he) ht, vertices_injective ?_⟩
  change (T.vertices.image (r⁻¹ • ·)).image (r • ·) = T.vertices
  simp [Finset.image_image, Function.comp_def, smul_inv_smul₀ hr.ne']

def scalingHom : DX.graph →g DY.graph where
  toFun := e
  map_rel' := by
    rintro x y ⟨hne, T, ht, hx, hy⟩
    refine ⟨e.injective.ne hne, _, scaledTriangle_mem hr DX DY gpY e he ht, ?_, ?_⟩
    · rw [he]
      exact Finset.mem_image_of_mem _ hx
    · rw [he]
      exact Finset.mem_image_of_mem _ hy

include hr he in
theorem dist_scaling (x y : X) : dist (e x) (e y) = r * dist x y := by
  change dist (e x).val (e y).val = r * dist x.val y.val
  rw [he, he, dist_smul₀, Real.norm_of_nonneg hr.le]

theorem walkCost_scaling {x y : X} (w : DX.graph.Walk x y) :
    walkCost dist (w.map (scalingHom hr DX DY gpY e he)) = r * walkCost dist w := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    rw [Walk.map_cons, walkCost_cons, walkCost_cons, ih, mul_add]
    exact congrArg (· + r * walkCost dist w) (dist_scaling hr e he a b)

include hr gpY he in
theorem d_D_scaling_le (x y : X) : d_D DY (e x) (e y) ≤ r * d_D DX x y := by
  obtain ⟨w, hw⟩ := exists_shortest_d_D DX x y
  rw [← hw, ← walkCost_scaling hr DX DY gpY e he]
  exact d_D_le_walkCost ..

include hr gpY he in
theorem d_D_scaling (gpX : GeneralPosition X) (x y : X) :
    d_D DY (e x) (e y) = r * d_D DX x y := by
  refine le_antisymm (d_D_scaling_le hr DX DY gpY e he x y) ((le_inv_mul_iff₀ hr).mp ?_)
  simpa only [e.symm_apply_apply] using
    d_D_scaling_le (inv_pos.mpr hr) DY DX gpX e.symm (inverse_scaling hr e he) (e x) (e y)

section Numerators

variable {S : Finset Pt} (D : DelaunayTriangulation S) (α : ℝ) (k : ℕ)

theorem copyDenom_real_pos : (0 : ℝ) < copyDenom D k :=
  Nat.cast_pos.mpr (copyDenom_pos D k)

def numeratorEquiv : roundedSites D α k ≃ numeratorSites D α k := by
  have hm := copyDenom_real_pos D k
  refine Equiv.ofBijective (fun x => ⟨_, Finset.mem_image_of_mem
    (fun p => (copyDenom D k : ℝ) • p) x.property⟩) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (smul_right_injective Pt hm.ne' (congrArg Subtype.val h))
  · rintro ⟨z, hz⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨⟨p, hp⟩, rfl⟩

theorem numeratorEquiv_val (x : roundedSites D α k) :
    (numeratorEquiv D α k x).val = (copyDenom D k : ℝ) • x.val := rfl

theorem numeratorEquiv_roundedEquiv (l : copyLabels D) :
    (numeratorEquiv D α k (roundedEquiv D α k l)).val = numeratorCopy D α k l :=
  copyDenom_smul_roundedCopy D α k l

def numeratorDelaunay : DelaunayTriangulation (numeratorSites D α k) :=
  gpDelaunay (generalPosition_numeratorSites D α k) (by
    have hm := copyDenom_real_pos D k
    rw [numeratorSites, Finset.card_image_of_injective _ (smul_right_injective Pt hm.ne')]
    exact three_le_card_roundedSites D α k)

theorem numeratorDelaunay_unique (E : DelaunayTriangulation (numeratorSites D α k)) :
    E = numeratorDelaunay D α k :=
  delaunay_unique (generalPosition_numeratorSites D α k) E _

theorem numerator_triangles :
    scaledTriangle (copyDenom_real_pos D k) ''
      ((roundedDelaunay D α k).triangles : Set Triangle) =
      ((numeratorDelaunay D α k).triangles : Set Triangle) :=
  image_scaledTriangle _ _ _ (generalPosition_numeratorSites D α k) _
    (numeratorEquiv_val D α k) (generalPosition_roundedSites D α k)

theorem numerator_ratio (x y : roundedSites D α k) :
    d_D (numeratorDelaunay D α k) (numeratorEquiv D α k x) (numeratorEquiv D α k y) /
      dist (numeratorEquiv D α k x) (numeratorEquiv D α k y) =
    d_D (roundedDelaunay D α k) x y / dist x y := by
  have hm := copyDenom_real_pos D k
  rw [d_D_scaling hm (roundedDelaunay D α k) _ (generalPosition_numeratorSites D α k) _
    (numeratorEquiv_val D α k) (generalPosition_roundedSites D α k),
    dist_scaling hm _ (numeratorEquiv_val D α k), mul_div_mul_left _ _ hm.ne']

end Numerators
end DelaunayChains.IntegerCoordinates
