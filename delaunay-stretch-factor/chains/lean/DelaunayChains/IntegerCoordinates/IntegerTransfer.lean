import DelaunayChains.IntegerCoordinates.RatioEstimate
import DelaunayChains.IntegerCoordinates.Similarity

namespace DelaunayChains.IntegerCoordinates
open Filter Topology

variable {S : Finset Pt} (D : DelaunayTriangulation S) {p q : S}

theorem rounded_ratio_mem_intGP (α : ℝ) (k : ℕ) {x y : roundedSites D α k} (hxy : x ≠ y) :
    d_D (roundedDelaunay D α k) x y / dist x y ∈ stretchRatiosIntGP :=
  ⟨_, numeratorDelaunay D α k, _, _, generalPosition_numeratorSites D α k,
    integerSites_numeratorSites D α k, (numeratorEquiv D α k).injective.ne hxy,
    numerator_ratio D α k x y⟩

theorem exists_tendsto_intGP (hne : p ≠ q) :
    ∃ f : ℕ → ℝ, (∀ i, f i ∈ stretchRatiosIntGP) ∧
      Tendsto f atTop (𝓝 (d_D D p q / dist p q)) := by
  obtain ⟨α, hv⟩ := exists_velocityConditions D
  choose k hk using fun i => exists_first_scale hv (copyTime_pos i)
  have h (i : ℕ) := (hk i).1.rationalApproximation
  choose x hx using fun i => (h i).surjective p
  choose y hy using fun i => (h i).surjective q
  refine ⟨_, ?_, tendsto_ratio hne tendsto_copyTime (.of_forall h)
    (.of_forall hx) (.of_forall hy)⟩
  intro i
  apply rounded_ratio_mem_intGP
  exact fun he => hne ((hx i).symm.trans ((congrArg _ he).trans (hy i)))

theorem exists_intGP_ratio (hne : p ≠ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ stretchRatiosIntGP, |r - d_D D p q / dist p q| < ε / 2 := by
  obtain ⟨α, k, _, hs⟩ := exists_scaleTests D (ratioTolerance_pos D hne hε)
  have h := hs.rationalApproximation
  obtain ⟨x, hx⟩ := h.surjective p
  obtain ⟨y, hy⟩ := h.surjective q
  have hxy : x ≠ y := fun he => hne (hx.symm.trans ((congrArg _ he).trans hy))
  exact ⟨_, rounded_ratio_mem_intGP D α k hxy, h.ratio_error_lt_half hne hx hy hε le_rfl⟩

theorem approx_pair (p q : S) (hne : p ≠ q) (ε : ℝ) (hε : 0 < ε) :
    ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (x y : X),
      GeneralPosition X ∧ IntegerSites X ∧ x ≠ y ∧
      d_D D p q / dist p q - ε < d_D DX x y / dist x y := by
  obtain ⟨_, ⟨X, DX, x, y, gp, hi, hxy, rfl⟩, herr⟩ := exists_intGP_ratio D hne hε
  exact ⟨X, DX, x, y, gp, hi, hxy, by linarith only [(abs_lt.mp herr).1, hε]⟩

theorem witnesses_to_intGP {U : ℝ} (h : DelaunayWitnesses U) : DelaunayIntGPWitnesses U := by
  intro ε hε
  obtain ⟨S, D, p, q, hne, hold⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨_, ⟨X, DX, x, y, gp, hi, hxy, rfl⟩, herr⟩ := exists_intGP_ratio D hne hε
  exact ⟨X, DX, x, y, gp, hi, hxy, by linarith only [(abs_lt.mp herr).1, hold]⟩

end DelaunayChains.IntegerCoordinates
