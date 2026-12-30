module

public import DelaunayDirect.GPMotion.TriangleConnectivity
public import Mathlib.Analysis.InnerProductSpace.TwoDim

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open scoped Classical InnerProductSpace

section Plane

local instance : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩

def quarterTurn : Pt ≃ₗᵢ[ℝ] Pt :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation

@[simp] theorem inner_quarterTurn (u : Pt) : ⟪u, quarterTurn u⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact Orientation.inner_rightAngleRotation_self _ _

theorem exists_smul_quarterTurn {u v : Pt} (hu : u ≠ 0) (hv : ⟪u, v⟫_ℝ = 0) :
    ∃ ω : ℝ, ω • quarterTurn u = v :=
  Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hu
      ((map_ne_zero_iff quarterTurn quarterTurn.injective).mpr hu) hv (inner_quarterTurn u))

theorem eq_zero_of_perp_two_sides {a b c v : Pt}
    (hn : ¬Collinear ℝ ({c, a, b} : Set Pt))
    (ha : ⟪c - a, v⟫_ℝ = 0) (hb : ⟪c - b, v⟫_ℝ = 0) : v = 0 := by
  have hs := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Pt Pt).mp
    (affineSpan_eq_top_iff_not_collinear.mpr hn)
  have h : vectorSpan ℝ ({c, a, b} : Set Pt) ≤ (ℝ ∙ v)ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_left ℝ (Set.mem_insert c _), Submodule.span_le]
    simp [Set.insert_subset_iff, Submodule.mem_orthogonal_singleton_iff_inner_left, ha, hb]
  rwa [hs, top_le_iff, Submodule.orthogonal_eq_top_iff, Submodule.span_singleton_eq_bot] at h

end Plane

section Sites

variable {ι : Type*} {p : ι → Pt} {i j : ι}

theorem logLengthRate_eq_iff_perp_sub_smul [Fintype ι] (h : p i ≠ p j)
    (w : ι → Pt) (ρ : ℝ) :
    logLengthRate p i j w = ρ ↔ ⟪p j - p i, (w - ρ • p) j - (w - ρ • p) i⟫_ℝ = 0 := by
  rw [logLengthRate_apply h, lengthRate_apply h, div_eq_iff (dist_ne_zero.mpr h),
    div_eq_iff (dist_ne_zero.mpr h), Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    sub_sub_sub_comm, ← smul_sub, inner_sub_right _ _ (ρ • _), real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm (p j), sub_eq_zero, sq, mul_assoc]

def rigidVelocity (p : ι → Pt) (t : Pt) (ω : ℝ) (i : ι) : Pt :=
  t + ω • quarterTurn (p i)

theorem rigidVelocity_sub (p : ι → Pt) (t : Pt) (ω : ℝ) (i j : ι) :
    rigidVelocity p t ω j - rigidVelocity p t ω i = ω • quarterTurn (p j - p i) := by
  rw [rigidVelocity, rigidVelocity, add_sub_add_left_eq_sub, map_sub, smul_sub]

theorem inner_rigidVelocity_sub (p : ι → Pt) (t : Pt) (ω : ℝ) (i j : ι) :
    ⟪p j - p i, rigidVelocity p t ω j - rigidVelocity p t ω i⟫_ℝ = 0 := by
  rw [rigidVelocity_sub, real_inner_smul_right, inner_quarterTurn, mul_zero]

theorem exists_rigidVelocity_of_perp (h : p i ≠ p j) {v : ι → Pt}
    (hv : ⟪p j - p i, v j - v i⟫_ℝ = 0) :
    ∃ t ω, v i = rigidVelocity p t ω i ∧ v j = rigidVelocity p t ω j := by
  obtain ⟨ω, hω⟩ := exists_smul_quarterTurn (sub_ne_zero.mpr h.symm) hv
  let t := v i - ω • quarterTurn (p i)
  have hi : v i = rigidVelocity p t ω i := (sub_add_cancel _ _).symm
  refine ⟨t, ω, hi, ?_⟩
  rw [← rigidVelocity_sub p t ω i j, hi, sub_left_inj] at hω
  exact hω.symm

end Sites

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T : Triangle}
    {i j z : S} {v w : S → Pt}

def PerpOnEdges (D : DelaunayTriangulation S) (v : S → Pt) : Prop :=
  ∀ ⦃i j : S⦄, D.graph.Adj i j → ⟪j.val - i.val, v j - v i⟫_ℝ = 0

theorem perpOnEdges_sub_smul (ρ : ℝ)
    (hρ : ∀ e ∈ D.graph.edgeFinset, edgeLogLengthRate Subtype.val e w = ρ) :
    PerpOnEdges D (w - ρ • (Subtype.val : S → Pt)) := by
  intro i j hij
  apply (logLengthRate_eq_iff_perp_sub_smul (Subtype.val_injective.ne hij.ne) w ρ).mp
  exact hρ s(i, j) (SimpleGraph.mem_edgeFinset.mpr (D.graph.mem_edgeSet.mpr hij))

theorem PerpOnEdges.sub_rigidVelocity (hv : PerpOnEdges D v) (t : Pt) (ω : ℝ) :
    PerpOnEdges D (v - rigidVelocity Subtype.val t ω) := by
  intro i j hij
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, inner_sub_right, hv hij,
    inner_rigidVelocity_sub, sub_zero]

theorem IncidentTriangle.zero_on_vertices (h : IncidentTriangle D i j T z.val)
    (hv : PerpOnEdges D v) (hi : v i = 0) (hj : v j = 0) :
    ∀ k : S, k.val ∈ T.vertices → v k = 0 := by
  have hz : v z = 0 := by
    apply eq_zero_of_perp_two_sides h.noncollinear
    · simpa only [hi, sub_zero] using hv h.rotate.adj.symm
    · simpa only [hj, sub_zero] using hv h.rotate.rotate.adj
  intro k hk
  have : k = z ∨ k = i ∨ k = j := by
    simpa [h.vertices] using (show k.val ∈ (T.vertices : Set Pt) from hk)
  rcases this with rfl | rfl | rfl
  · exact hz
  · exact hi
  · exact hj

theorem IncidentTriangle.zero_of_perpOnEdges (h : IncidentTriangle D i j T z.val)
    (hv : PerpOnEdges D v) (hi : v i = 0) (hj : v j = 0) : v = 0 := by
  have hall := triangle_induction (P := fun A => ∀ k : S, k.val ∈ A.vertices → v k = 0)
    h.mem (h.zero_on_vertices hv hi hj) fun _ _ _ _ _ _ hA hB _ ha =>
      hB.zero_on_vertices hv (ha _ hA.left) (ha _ hA.right)
  funext k
  obtain ⟨U, hU, hk⟩ := D.uses_sites k k.property
  exact hall U hU k hk

theorem PerpOnEdges.exists_rigidVelocity (hv : PerpOnEdges D v) :
    ∃ t ω, v = rigidVelocity Subtype.val t ω := by
  obtain ⟨T, hT⟩ := D.nonempty
  obtain ⟨i, j, z, h⟩ := exists_incidentTriangle_of_mem hT
  obtain ⟨t, ω, hi, hj⟩ := exists_rigidVelocity_of_perp (Subtype.val_injective.ne h.ne) (hv h.adj)
  exact ⟨t, ω, sub_eq_zero.mp (h.zero_of_perpOnEdges (hv.sub_rigidVelocity t ω)
    (sub_eq_zero.mpr hi) (sub_eq_zero.mpr hj))⟩

theorem exists_similarity_of_edgeAngleRate_eq_zero
    (hw : ∀ e ∈ D.graph.edgeFinset, edgeAngleRate D e w = 0) :
    ∃ (t : Pt) (ω ρ : ℝ), w = rigidVelocity Subtype.val t ω + ρ • (Subtype.val : S → Pt) := by
  obtain ⟨ρ, hρ, _⟩ := existsUnique_edgeLogLengthRate_of_edgeAngleRate_eq_zero hw
  obtain ⟨t, ω, he⟩ := (perpOnEdges_sub_smul ρ hρ).exists_rigidVelocity
  exact ⟨t, ω, ρ, sub_eq_iff_eq_add.mp he⟩

end DelaunayDirect.GPMotion
