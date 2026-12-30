import DelaunayChains.LabelExtension.ProductMargins
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.LabelBounds
import DelaunayChains.LabelExtension.LevelComparison
import DelaunayChains.LabelExtension.BoundarySites
import DelaunayChains.LabelExtension.BoundaryProducts
import DelaunayChains.LabelExtension.NormalizedCurves
import DelaunayChains.LabelExtension.CurveTangents
import DelaunayChains.LabelExtension.BallBounds
import DelaunayChains.LabelExtension.ProjectionBounds
import DelaunayChains.LabelExtension.ProductBalls
import DelaunayChains.LabelExtension.ProductProjection
import DelaunayChains.LabelExtension.ProductCover

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) {P : UnitPeriod N}
  (F : M.run.ShortLabel (2 * N.H)) (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))

def productMargin (τ : Pt) (κ : ℝ) : ProductMargin → Prop
  | .radius c I a => midpointRadius (M.curveValue F G κ c) I.lo I.hi ≤ ProductLeaf.radius a
  | .curves c I a c' J b =>
      (M.curveBall F G τ κ c I.lo I.hi (ProductLeaf.radius a)).test
        (M.curveBall F G τ κ c' J.lo J.hi (ProductLeaf.radius b))
  | .tail c I a =>
      (M.curveBall F G τ κ c I.lo I.hi (ProductLeaf.radius a)).test (M.tailBall F G τ κ)
  | .rays c I a => (M.curveBall F G τ κ c I.lo I.hi (ProductLeaf.radius a)).rayTest
  | .projection c l r w => ProjectionTest (M.curveTangent P c) l r (ProductLeaf.direction w)

variable {τ d : Pt} {κ : ℝ} (h : P.Tests τ) (hk : PeriodScaleBounds κ)
  (hj : P.Joins τ d κ) (ho : PlacementBounds M.origin M.scale)

local notation "Ψ" => boundaryLabel M F G h hk hj ho
local notation "Z" => curvePoint M P τ κ
local notation "T" => tailSites M P τ κ
local notation "ok" => productMargin M F G τ κ

theorem productMargin_axial_eighth {c : BoundaryCurve} (hc : c = (none, 0) ∨ c = (none, 2)) :
    ok (.projection c 0 (1 / 8) ProductLeaf.horizontal) := by
  rw [productMargin, ProductLeaf.direction_horizontal]
  norm_num
  exact M.axial_projectionTest hc

theorem comparison_of_ball (D : ProductDomain) (a : ℕ) (b : Option ℕ) (I J : ParamInterval)
    (hp : ProductLeaf.Passes ok D (.ball a b) I J) : D.comparison Z T Ψ I J := by
  rcases D with ⟨c, p⟩
  cases p <;> cases b <;> simp [ProductLeaf.Passes, ProductLeaf.requests] at hp
  · exact M.comparesOn_curves_of_ball F G h hk hj ho I.params_subset J.params_subset
      hp.1 hp.2.1 hp.2.2
  · exact M.comparesOn_curve_tail_of_ball F G h hk hj ho I.params_subset hp.1 hp.2
  · exact M.comparesOn_curve_rays_of_ball F G h hk hj ho I.params_subset hp.1 hp.2

theorem comparison_of_diagonal (D : ProductDomain) (w : ℤ × ℤ) (I J : ParamInterval)
    (hp : ProductLeaf.Passes ok D (.diagonal w) I J) : D.comparison Z T Ψ I J := by
  rcases D with ⟨c, p⟩
  cases p <;> simp [ProductLeaf.Passes, ProductLeaf.requests] at hp
  obtain ⟨rfl, hv⟩ := hp
  rw [productMargin, Rat.cast_min, Rat.cast_max] at hv
  exact M.comparesOn_curve_of_projection F G h hk hj ho I.params_subset J.params_subset hv

theorem comparison_of_join (D : ProductDomain) (rev : Bool) (w : ℤ × ℤ) (I J : ParamInterval)
    (hp : ProductLeaf.Passes ok D (.join rev w) I J) : D.comparison Z T Ψ I J := by
  rcases D with ⟨c, p⟩
  cases p <;> cases rev <;>
    simp [ProductLeaf.Passes, ProductLeaf.requests, ProductLeaf.joinRequests, productMargin] at hp
  · exact M.comparesOn_curves_of_join F G h hk hj ho I.params_subset J.params_subset (Or.inl hp)
  · exact M.comparesOn_curves_of_join F G h hk hj ho I.params_subset J.params_subset (Or.inr hp)

theorem comparison_of_axial (D : ProductDomain) (I J : ParamInterval)
    (hp : ProductLeaf.Passes ok D .axial I J) : D.comparison Z T Ψ I J := by
  rcases D with ⟨c, p⟩
  cases p <;> simp [ProductLeaf.Passes, ProductLeaf.requests] at hp
  obtain ⟨⟨hl, hc⟩, hv⟩ := hp
  rw [productMargin, Rat.cast_zero, ProductLeaf.direction_horizontal] at hv
  have hi := I.params_subset
  change ComparesOn Ψ (Z c '' I.params) axialRays
  rw [ParamInterval.params, hl, Rat.cast_zero] at hi ⊢
  exact M.comparesOn_curve_rays_of_projection F G h hk hj ho hc hi hv

theorem comparison_of_leaf (D : ProductDomain) (a : ProductLeaf) (I J : ParamInterval)
    (hp : ProductLeaf.Passes ok D a I J) : D.comparison Z T Ψ I J := by
  cases a with
  | ball r s => exact M.comparison_of_ball F G h hk hj ho D r s I J hp
  | diagonal w => exact M.comparison_of_diagonal F G h hk hj ho D w I J hp
  | join rev w => exact M.comparison_of_join F G h hk hj ho D rev w I J hp
  | axial => exact M.comparison_of_axial F G h hk hj ho D I J hp

section Coverage

variable (he : MainEndOrdinates (M.run.site .short M.run.g) (M.run.site .long M.run.g))
  (trees : ProductTrees ProductLeaf)
include he

theorem lipschitzOnWith_halves_of_pass (verified : trees.Passes (ProductLeaf.Passes ok)) :
    LipschitzOnWith K₀ Ψ (M.rightSites P τ κ ∪ axialRays) ∧
      LipschitzOnWith K₀ Ψ ((M.sites P τ κ ∩ {X | x X ≤ 0}) ∪ axialRays) := by
  have hr := (M.lipschitzOnWith_right_iff_products F G h hk hj ho he).mpr
    (M.productChecks_of_pass P τ κ Ψ trees (ProductLeaf.Passes ok)
      (M.comparison_of_leaf F G h hk hj ho) verified)
  exact ⟨hr, M.lipschitzOnWith_left_of_right F G h hk hj ho hr⟩

theorem lipschitzOnWith_halves_of_margins (valid : ∀ p, trees.validAt p = true)
    (bounds : ∀ p, ∀ m ∈ trees.margins p, ok m) :
    LipschitzOnWith K₀ Ψ (M.rightSites P τ κ ∪ axialRays) ∧
      LipschitzOnWith K₀ Ψ ((M.sites P τ κ ∩ {X | x X ≤ 0}) ∪ axialRays) :=
  M.lipschitzOnWith_halves_of_pass F G h hk hj ho he trees
    ((trees.passes_iff ok).mpr ⟨valid, bounds⟩)

end Coverage

def productRow (τ : Pt) (κ : ℝ) : ProductMargin → ProductRow :=
  ProductMargin.row (M.curvePoint P τ κ) (M.curveValue F G κ) (M.curveTangent P)
    (M.place τ) (M.tipLabel F G κ) (M.tailRadius κ)

theorem productRow_iff (m : ProductMargin) :
    (M.productRow F G τ κ m).holds ↔ ok m := by
  unfold productRow
  cases m with
  | radius c I a =>
    rw [ProductMargin.row, ProductRow.holds, I.cast_mid, productMargin, midpointRadius, max_le_iff]
  | curves c I a c' J b =>
    rw [ProductMargin.row, ProductRow.pairRow_iff, I.cast_mid, J.cast_mid, productMargin]
    rfl
  | tail c I a =>
    rw [ProductMargin.row, ProductRow.pairRow_iff, I.cast_mid, productMargin]
    rfl
  | rays c I a =>
    rw [ProductMargin.row, ProductRow.rayRow_iff, I.cast_mid, productMargin]
    rfl
  | projection => rw [ProductMargin.row, ProductRow.tangentRow_iff, productMargin]

def productRows (τ : Pt) (κ : ℝ) := ProductReplay.rows (M.productRow F G τ κ)

theorem productBounds_iff (p : BoundaryProduct) :
    ProductBounds (M.productRows F G τ κ p) ↔ ∀ m ∈ ProductReplay.trees.margins p, ok m :=
  ProductReplay.bounds_iff _ _ (M.productRow_iff F G)
    (fun _ hc => M.productMargin_axial_eighth F G hc) p

variable (he : MainEndOrdinates (M.run.site .short M.run.g) (M.run.site .long M.run.g))

include he in
theorem lipschitzOnWith_halves (bounds : ∀ p, ProductBounds (M.productRows F G τ κ p)) :
    LipschitzOnWith K₀ Ψ (M.rightSites P τ κ ∪ axialRays) ∧
      LipschitzOnWith K₀ Ψ ((M.sites P τ κ ∩ {X | x X ≤ 0}) ∪ axialRays) :=
  M.lipschitzOnWith_halves_of_margins F G h hk hj ho he ProductReplay.trees
    ProductReplay.validAt (fun p => (M.productBounds_iff F G p).mp (bounds p))

end MainRun
end DelaunayChains.LabelExtension
