import DelaunayDirect.Interfaces
import DelaunayDirect.RetentionBridge.Noncrossing
import DelaunayDirect.RetentionBridge.Replacement
import DelaunayDirect.RetentionBridge.Motion
import DelaunayDirect.RetentionBridge.Ratio

namespace DelaunayDirect.RetentionBridge

open Filter Topology DelaunayCompletion

variable
  (triangulate : ∀ (S X : Finset Pt) (e : S ≃ X), 3 ≤ X.card → GeneralPosition X →
    ∃ DX : DelaunayTriangulation X, ∀ i j k : S,
      EmptyTriple (fun l => (e l).val) i j k → DX.graph.Adj (e i) (e j))
  (strictMotion : ∀ (S : Finset Pt) (D : DelaunayTriangulation S),
    ∃ (w : S → Pt) (index : S ↪ ℕ),
      (∀ᶠ τ in 𝓝[>] (0 : ℝ), StrictTests (motion Subtype.val w index τ)) ∧
      (∀ T ∈ D.triangles, ∀ a b c : S, T.vertices = {a.val, b.val, c.val} →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ), EmptyTriple (motion Subtype.val w index τ) a b c))

include triangulate strictMotion

theorem rationalRealization_of_motion {S : Finset Pt} (D : DelaunayTriangulation S)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1) : RationalRealization D η := by
  obtain ⟨w, index, strict, retained⟩ := strictMotion S D
  refine rationalRealization_of_strict_motion w index ?_ hη hη' strict
    (eventually_retained_of_triangles_retained D w index retained)
    (eventually_exactReplacement_of_triangles_retained D w index strict retained)
  intro X e hgp
  obtain ⟨T, hT⟩ := D.nonempty
  have hcard : 3 ≤ X.card := calc
    3 = T.vertices.card := T.card_vertices.symm
    _ ≤ S.card := Finset.card_le_card (D.vertices_subset T hT)
    _ = X.card := Finset.card_eq_of_equiv e
  exact triangulate S X e hcard hgp

theorem approx_gp_of_motion (S : Finset Pt) (D : DelaunayTriangulation S)
    (u v : S) (huv : u ≠ v) (ε : ℝ) (hε : 0 < ε) :
    ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (x y : X),
      GeneralPosition X ∧ RationalSites X ∧ x ≠ y ∧
      d_D D u v / dist u v - ε < d_D DX x y / dist x y := by
  obtain ⟨X, DX, e, hgp, hrat, hratio⟩ := exists_gp_ratio_approximation D
    (rationalRealization_of_motion triangulate strictMotion D) hε
  exact ⟨X, DX, e u, e v, hgp, hrat, e.injective.ne huv, (hratio u v huv).1⟩

theorem exists_rational_gp_witness_of_motion {U : ℝ} (hw : DelaunayWitnesses U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (x y : X),
      GeneralPosition X ∧ RationalSites X ∧ x ≠ y ∧ U - ε < d_D DX x y / dist x y := by
  obtain ⟨S, D, u, v, huv, hold⟩ := hw (ε / 2) (half_pos hε)
  obtain ⟨X, DX, x, y, hgp, hrat, hxy, hnew⟩ :=
    approx_gp_of_motion triangulate strictMotion S D u v huv (ε / 2) (half_pos hε)
  refine ⟨X, DX, x, y, hgp, hrat, hxy, ?_⟩
  calc
    U - ε = U - ε / 2 - ε / 2 := by rw [sub_sub, add_halves]
    _ < d_D D u v / dist u v - ε / 2 := sub_lt_sub_right hold _
    _ < d_D DX x y / dist x y := hnew

theorem gpContract_of_motion : Interfaces.GPContract where
  approx_gp := approx_gp_of_motion triangulate strictMotion
  witnesses_to_gp := by
    intro U hw ε hε
    obtain ⟨X, DX, x, y, hgp, _, hxy, hratio⟩ :=
      exists_rational_gp_witness_of_motion triangulate strictMotion hw ε hε
    exact ⟨X, DX, x, y, hgp, hxy, hratio⟩

end DelaunayDirect.RetentionBridge
