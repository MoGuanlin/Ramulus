import DelaunayChains.IntegerCoordinates.PathLifting

noncomputable section
namespace DelaunayChains.IntegerCoordinates

variable {S X : Finset Pt}

structure RationalApproximation (D : DelaunayTriangulation S) (ρ : ℝ)
    (DX : DelaunayTriangulation X) (π : X → S) : Prop where
  rational : RationalSites X
  gp : GeneralPosition X
  unique : ∀ E : DelaunayTriangulation X, E = DX
  card_bounds : S.card ≤ X.card ∧ X.card ≤ 6 * S.card - 6 - (hullSites S).card
  surjective : Function.Surjective π
  displacement : maxDisplacement π < min ρ (siteSeparation S / 4)
  fiber_connected : ∀ p, (DX.graph.induce {x | π x = p}).Connected
  exact_quotient : DX.graph.map π = D.graph
  distance_bound : ∀ x y : X, |d_D DX x y - d_D D (π x) (π y)| ≤
    2 * ((X.card : ℝ) - 1) * maxDisplacement π

theorem ScaleTests.rationalApproximation {D : DelaunayTriangulation S} {α ρ : ℝ} {k : ℕ}
    (h : ScaleTests D α ρ k) :
    RationalApproximation D ρ (roundedDelaunay D α k) (copyProjection D α k) where
  rational := rationalSites_roundedSites D α k
  gp := generalPosition_roundedSites D α k
  unique := roundedDelaunay_unique D α k
  card_bounds := card_roundedSites_bounds D α k
  surjective := copyProjection_surjective D α k
  displacement := h.displacement
  fiber_connected := h.fiber_connected
  exact_quotient := h.exact_quotient
  distance_bound := h.distance_bound

theorem exists_rationalApproximation (D : DelaunayTriangulation S) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (π : X → S),
      RationalApproximation D ρ DX π := by
  obtain ⟨α, k, _, h⟩ := exists_scaleTests D hρ
  exact ⟨_, _, _, h.rationalApproximation⟩

def EdgeLabel (D : DelaunayTriangulation S) (d : S → ℝ) : Prop :=
  ∀ p q, D.graph.Adj p q → |d p - d q| ≤ dist p q

variable {D : DelaunayTriangulation S} {DX : DelaunayTriangulation X}
  {ρ : ℝ} {π : X → S} {d : S → ℝ}

theorem EdgeLabel.le_walkCost (hd : EdgeLabel D d) {p q : S} (w : D.graph.Walk p q) :
    |d p - d q| ≤ walkCost dist w := by
  have hstep : ∀ a b, D.graph.Adj a b → d b - d a ≤ dist a b :=
    fun a b e => (abs_sub_le_iff.mp (hd a b e)).2
  refine abs_sub_le_iff.mpr ⟨?_, label_le_walkCost dist d hstep w⟩
  rw [← walkCost_reverse dist dist_comm w]
  exact label_le_walkCost dist d hstep w.reverse

def transferredLabel (π : X → S) (d : S → ℝ) (x : X) : ℝ :=
  (1 - 2 * maxDisplacement π / siteSeparation S) * d (π x)

namespace RationalApproximation
variable (h : RationalApproximation D ρ DX π)
include h

theorem label_factor_pos : 0 < 1 - 2 * maxDisplacement π / siteSeparation S := by
  have hσ := siteSeparation_pos D
  rw [sub_pos, div_lt_one hσ]
  linarith only [hσ, (lt_min_iff.mp h.displacement).2]

theorem transfer_label (hd : EdgeLabel D d) : EdgeLabel DX (transferredLabel π d) := by
  intro x y e
  by_cases he : π x = π y
  · rw [transferredLabel, transferredLabel, he, sub_self, abs_zero]
    exact dist_nonneg
  have ha : D.graph.Adj (π x) (π y) := by
    rw [← h.exact_quotient]
    exact SimpleGraph.map_adj_apply' e he
  have hσ := siteSeparation_pos D
  have hn := mul_nonneg two_pos.le (maxDisplacement_nonneg DX π)
  have hcut := mul_le_mul_of_nonneg_left (siteSeparation_le_dist he) (div_nonneg hn hσ.le)
  rw [div_mul_cancel₀ _ hσ.ne'] at hcut
  rw [transferredLabel, transferredLabel, ← mul_sub, abs_mul, abs_of_pos h.label_factor_pos]
  refine (mul_le_mul_of_nonneg_left (hd _ _ ha) h.label_factor_pos.le).trans ?_
  calc
    _ ≤ dist (π x) (π y) - 2 * maxDisplacement π := by
      rw [sub_mul, one_mul]
      exact sub_le_sub le_rfl hcut
    _ ≤ dist x y := sub_le_comm.mp (abs_sub_le_iff.mp (abs_dist_sub_projected_dist_le π x y)).2

theorem label_bound (hd : EdgeLabel D d) (x y : X) :
    (1 - 2 * maxDisplacement π / siteSeparation S) * |d (π x) - d (π y)| ≤ d_D DX x y := by
  obtain ⟨w, hw⟩ := exists_shortest_d_D DX x y
  have hb := ((h.transfer_label hd).le_walkCost w.val).trans_eq hw
  rwa [transferredLabel, transferredLabel, ← mul_sub, abs_mul, abs_of_pos h.label_factor_pos] at hb

end RationalApproximation
end DelaunayChains.IntegerCoordinates
