import DelaunayChains.LabelExtension.ProductTasks
import DelaunayChains.LabelExtension.BoundarySites
import DelaunayChains.LabelExtension.LevelComparison
import DelaunayChains.LabelExtension.BoundaryProducts
import DelaunayChains.LabelExtension.NormalizedCurves

namespace DelaunayChains.LabelExtension

open Set

variable {α : Type*}

section Comparison

variable (Z : BoundaryCurve → ℝ → Pt) (T : Set Pt) (f : Pt → ℝ)

def ProductPartner.sites (b : ProductPartner) (J : ParamInterval) : Set Pt :=
  match b with
  | .curve c => Z c '' J.params
  | .tail => T
  | .rays => axialRays

theorem ProductPartner.sites_halves {b : ProductPartner} (hb : b.varies = true)
    (J : ParamInterval) :
    b.sites Z T J.lower ∪ b.sites Z T J.upper = b.sites Z T J := by
  cases b with
  | curve c => exact J.image_halves (Z c)
  | tail | rays => contradiction

def ProductDomain.comparison (D : ProductDomain) (I J : ParamInterval) : Prop :=
  ComparesOn f (Z D.first '' I.params) (D.second.sites Z T J)

theorem ProductDomain.comparison_iff_leaves (D : ProductDomain)
    (tree : ProductTree α D.second.varies) (I J : ParamInterval) :
    D.comparison Z T f I J ↔
      ∀ a U V, (a, U, V) ∈ tree.leaves I J → D.comparison Z T f U V := by
  refine (tree.forall_leaves_iff (D.comparison Z T f) ?_ ?_ I J).symm
  · intro U V
    unfold comparison
    rw [← U.image_halves (Z D.first), comparesOn_union_left]
  · intro hb U V
    unfold comparison
    rw [← ProductPartner.sites_halves Z T hb V, comparesOn_union_right]

end Comparison

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) (P : UnitPeriod N) (τ : Pt) (κ : ℝ)
  (f : Pt → ℝ)

local notation "Z" => curvePoint M P τ κ
local notation "T" => tailSites M P τ κ

theorem productCheck_iff_domain (p : BoundaryProduct) :
    M.productCheck P τ κ f p ↔ p.domain.comparison Z T f .unit .unit := by
  rcases p with (ij | ⟨i, l, j⟩ | i) | (ij | ⟨i, l, j⟩ | i) | c <;>
    simp only [BoundaryProduct.domain, ProductDomain.comparison, ProductPartner.sites,
      ParamInterval.params_unit, M.image_curvePoint, curveSites, productCheck, rootProduct,
      levelZeroProduct, FamilyProduct.check, Fin.val_zero]

theorem productCheck_iff_leaves (p : BoundaryProduct) (tree : ProductTree α p.domain.second.varies) :
    M.productCheck P τ κ f p ↔ ∀ a I J, (a, I, J) ∈ tree.leaves .unit .unit →
      p.domain.comparison Z T f I J :=
  (M.productCheck_iff_domain P τ κ f p).trans
    (p.domain.comparison_iff_leaves Z T f tree .unit .unit)

theorem productChecks_of_pass (trees : ProductTrees α)
    (pass : ProductDomain → α → ParamInterval → ParamInterval → Prop)
    (sound : ∀ D a I J, pass D a I J → D.comparison Z T f I J)
    (verified : trees.Passes pass) : ∀ p, M.productCheck P τ κ f p := by
  intro p
  exact (M.productCheck_iff_leaves P τ κ f p (trees p)).mpr fun a I J ha =>
    sound _ a I J (verified p a I J ha)

end MainRun
end DelaunayChains.LabelExtension
