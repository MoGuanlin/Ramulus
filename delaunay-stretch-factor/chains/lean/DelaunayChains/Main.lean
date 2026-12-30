import DelaunayChains.MaximalChain
import DelaunayChains.ChainCriterion
import DelaunayChains.SignedPotential
import DelaunayChains.Switches
import DelaunayChains.IntegerCoordinates
import DelaunayChains.FigureMesh
import DelaunayChains.FigureMesh.CommonLevel
import DelaunayChains.ExactValue

namespace DelaunayChains

open ODEModel

theorem delaunay_upper_bound (S : ShootingBounds) (B : BoxBounds S) :
    DelaunayUpperBound S.C :=
  ExactValue.delaunay_upper_bound MaximalChain.maximalChainContract SaturatedGates.criterionContract
    (SignedPotential.potentialContract S B) (Switches.switchContract S B)

theorem delaunay_int_gp_lower_bound (S : ShootingBounds) (N : LimitFigureBounds)
    (c : FigureMesh.ProductChecks N) : DelaunayIntGPWitnesses S.C :=
  ExactValue.delaunay_int_gp_lower_bound IntegerCoordinates.integerCoordinatesContract (LimitFigure.figureContract N)
    (FigureMesh.meshContract N c) (ExactValue.rootContract S N)

theorem delaunay_int_gp_certificate (S : ShootingBounds) (N : LimitFigureBounds)
    (c : FigureMesh.ProductChecks N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℚ) (m : ℕ), 0 < (a : ℝ) ∧ (a : ℝ) < S.C ∧ S.C - ε < (a : ℝ) ∧
      IsLeast {k | ExactValue.StagePass a k} m ∧
      ∃ X ∈ ExactValue.stageCandidates m, ∃ (D : DelaunayTriangulation X) (u v : X) (d : ℕ),
        GeneralPosition X ∧ IntegerSites X ∧ ¬Collinear ℝ (X : Set Pt) ∧
        (∀ D' : DelaunayTriangulation X, D' = D) ∧
        (∀ T, T ∈ D.triangles ↔ IntegerCoordinates.EmptyTriple X T) ∧
        u ≠ v ∧ ExactValue.RoundedCertificate D u v a m d ∧
        S.C - ε < d_D D u v / dist u v := by
  obtain ⟨a, m, ha, hlt, hgap, hm, X, hX, D, u, v, d, hgp, hint, hne, hd, hr⟩ :=
    ExactValue.integer_certificate_at_tolerance IntegerCoordinates.integerCoordinatesContract (LimitFigure.figureContract N)
      (FigureMesh.meshContract N c) (ExactValue.rootContract S N) hε
  exact ⟨a, m, ha, hlt, hgap, hm, X, hX, D, u, v, d, hgp, hint, D.noncollinear,
    fun D' => IntegerCoordinates.delaunay_unique hgp D' D, fun _ => IntegerCoordinates.mem_triangles_iff hgp D,
    hne, hd, hr⟩

theorem exact_delaunay_stretch (S : ShootingBounds) (B : BoxBounds S)
    (N : LimitFigureBounds) (c : FigureMesh.ProductChecks N) :
    C_D = S.C ∧ C_D_gp = S.C ∧ C_D_int_gp = S.C ∧ C_lo18 < C_D ∧ C_D < C_hi18 :=
  ExactValue.exact_delaunay_stretch MaximalChain.maximalChainContract SaturatedGates.criterionContract
    (SignedPotential.potentialContract S B) (Switches.switchContract S B)
    IntegerCoordinates.integerCoordinatesContract (LimitFigure.figureContract N) (FigureMesh.meshContract N c)

theorem delaunay_stretch_maximum (S : ShootingBounds) (B : BoxBounds S)
    (N : LimitFigureBounds) (c : FigureMesh.ProductChecks N) :
    IsGreatest (Function.uncurry (LimitFigure.N N) '' (boxI ×ˢ boxB)) C_D ∧
      ∀ C ∈ boxI, ∀ y ∈ boxB,
        LimitFigure.N N C y = C_D ↔ C = S.C ∧ y = (S.g_star, S.q_star) := by
  rw [(exact_delaunay_stretch S B N c).1]
  exact ⟨FigureMesh.isGreatest_objective S N,
    fun _ hC _ hy => (FigureMesh.anchored_maximum S N hC hy).2⟩

theorem delaunay_stretch_shooting_iff (S : ShootingBounds) (B : BoxBounds S)
    (N : LimitFigureBounds) (c : FigureMesh.ProductChecks N) {C g q t₀ : ℝ} :
    (∃ T, IsShootingRoot S.H S.wfun C g q t₀ T) ↔
      C = C_D ∧ IsAnchoredRoot N.H N.wfun N.tFam C g q ∧ N.tFam C g = t₀ := by
  rw [FigureMesh.shooting_iff_anchored S N, (exact_delaunay_stretch S B N c).1]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  exact (N.hrootA_unique C g q h.1).1.trans (ExactValue.rootContract S N).roots_agree.1.symm

end DelaunayChains
