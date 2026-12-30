module

public import DelaunayDirect.UpperDirect.TerminalRefinement
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap EuclideanGeometry

abbrev SideReading := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

def EndpointExact (R : SideReading) : Prop :=
  ∀ ⦃L a b φ : ℝ⦄, 0 < L → |b - a| ≤ L → φ ∈ Ioo 0 π →
    R L a b φ 0 = a ∧ R L a b φ 1 = b

def ofNormalized (F : ℝ → ℝ → ℝ → ℝ) : SideReading :=
  fun L a b φ z => a + L * F φ ((b - a) / L) z

theorem endpointExact_ofNormalized {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ φ ∈ Ioo 0 π, ∀ k ∈ Icc (-1 : ℝ) 1, F φ k 0 = 0 ∧ F φ k 1 = k) :
    EndpointExact (ofNormalized F) := by
  intro L a b φ hL hab hφ
  have hk : (b - a) / L ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hL, div_le_one hL]
    exact hab
  obtain ⟨h₀, h₁⟩ := hF φ hφ _ hk
  simp [ofNormalized, h₀, h₁, mul_div_cancel₀ _ hL.ne']

def exitAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : SideReading) (X A B Y : E) (a b : ℝ) : ℝ :=
  R (dist A B) a b (π - ∠ A X B) (dist Y A / dist A B)

variable {R : SideReading} {P ρ z : ℝ}

section Polygon

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ}

def mark (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (z : ℝ) : ℂ :=
  lineMap (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) z

theorem mark_zero (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    mark c ρ θ i 0 = circleMap c ρ (θ i) :=
  lineMap_apply_zero _ _

theorem mark_image (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    mark c ρ θ i '' Icc 0 1 =
      segment ℝ (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) :=
  (segment_eq_image_lineMap ℝ _ _).symm

def sideValue (R : SideReading) (ρ : ℝ) (θ h : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (φ z : ℝ) : ℝ :=
  R (chord ρ (gap θ i)) (h i) (h (i + 1)) φ z

variable [NeZero n]

theorem EndpointExact.side_endpoints (he : EndpointExact R) (hρ : 0 < ρ)
    (hθ : Ordered θ) (hh : SideBounds ρ θ h) (i : Fin (n + 1)) {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    sideValue R ρ θ h i φ 0 = h i ∧ sideValue R ρ θ h i φ 1 = h (i + 1) :=
  he (chord_pos hρ (hθ.gap_mem i)) (hh i) hφ

theorem Ordered.fraction_mark (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
    (i : Fin (n + 1)) (hz : z ∈ Icc 0 1) :
    dist (mark c ρ θ i z) (circleMap c ρ (θ i)) /
      dist (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))) = z := by
  rw [mark, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hz.1,
    hθ.dist_eq_chord c hρ i, mul_div_cancel_right₀ _ (chord_pos hρ (hθ.gap_mem i)).ne']

theorem Ordered.exitAt_mark (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
    (R : SideReading) (h : Fin (n + 1) → ℝ) {i j : Fin (n + 1)}
    (hj : j ≠ i) (hj' : j ≠ i + 1) (hz : z ∈ Icc 0 1) :
    exitAt R (circleMap c ρ (θ j)) (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1)))
      (mark c ρ θ i z) (h i) (h (i + 1)) =
        sideValue R ρ θ h i (π - oppositeAngle θ i) z := by
  rw [exitAt, hθ.fraction_mark c hρ i hz, hθ.angle_eq_oppositeAngle c hρ hj hj',
    hθ.dist_eq_chord c hρ i]
  rfl

end Polygon

def PentagonComparison (P : ℝ) (R : SideReading) : Prop :=
  ∀ (c : ℂ) ⦃ρ : ℝ⦄, 0 < ρ → ∀ ⦃θ h : Fin 5 → ℝ⦄, Ordered θ → SideBounds ρ θ h →
    ∀ ⦃i j : Fin 5⦄, i ≠ j → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      sideValue R ρ θ h j (π - oppositeAngle θ j) y -
        sideValue R ρ θ h i (oppositeAngle θ i) x ≤
          P * dist (mark c ρ θ j y) (mark c ρ θ i x)

namespace PentagonComparison

variable (hc : PentagonComparison P R) (he : EndpointExact R)
include hc he

theorem from_vertex (c : ℂ) (hρ : 0 < ρ) {θ h : Fin 5 → ℝ}
    (hθ : Ordered θ) (hh : SideBounds ρ θ h) {i j : Fin 5}
    (hij : i ≠ j) (hz : z ∈ Icc 0 1) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) z - h i ≤
      P * dist (mark c ρ θ j z) (circleMap c ρ (θ i)) := by
  have hle := hc c hρ hθ hh hij 0 (left_mem_Icc.mpr zero_le_one) z hz
  rwa [(he.side_endpoints hρ hθ hh i (hθ.oppositeAngle_mem i)).1, mark_zero] at hle

variable {θ h : Fin 3 → ℝ}

theorem first_comparison_of_decrease (c : ℂ) (hρ : 0 < ρ)
    (hθ : Ordered θ) (hh : SideBounds ρ θ h) {δ : ℝ} (hδ : δ ∈ Ioo 0 (commonGain ρ θ))
    (hz : z ∈ Icc 0 1) :
    sideValue R ρ θ h 1 (π - oppositeAngle θ 1) z - h 0 + δ ≤
      P * dist (mark c ρ θ 1 z) (circleMap c ρ (θ 0)) := by
  rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
  exact hc.from_vertex he c hρ hθ.refineAngles_ordered (hh.refined hδ)
    (i := 0) (j := 2) (by decide) hz

theorem first_comparison_with_gain (c : ℂ) (hρ : 0 < ρ)
    (hθ : Ordered θ) (hh : SideBounds ρ θ h) (hz : z ∈ Icc 0 1) :
    sideValue R ρ θ h 1 (π - oppositeAngle θ 1) z - h 0 + commonGain ρ θ ≤
      P * dist (mark c ρ θ 1 z) (circleMap c ρ (θ 0)) := by
  rw [← le_sub_iff_add_le']
  apply le_of_forall_lt
  intro d hd
  obtain ⟨δ, hlt, hδ⟩ := exists_between (max_lt hd (commonGain_pos hρ hθ))
  obtain ⟨hdδ, hpos⟩ := max_lt_iff.mp hlt
  exact hdδ.trans_le (le_sub_iff_add_le'.mpr
    (hc.first_comparison_of_decrease he c hρ hθ hh ⟨hpos, hδ⟩ hz))

theorem first_comparison_at (c : ℂ) (hρ : 0 < ρ) (hθ : Ordered θ) (hh : SideBounds ρ θ h)
    {Y : ℂ} (hY : Y ∈ segment ℝ (circleMap c ρ (θ 1)) (circleMap c ρ (θ 2))) :
    exitAt R (circleMap c ρ (θ 0)) (circleMap c ρ (θ 1)) (circleMap c ρ (θ 2)) Y
      (h 1) (h 2) - h 0 + commonGain ρ θ ≤ P * dist Y (circleMap c ρ (θ 0)) := by
  obtain ⟨z, hz, rfl⟩ := (mark_image c ρ θ 1).symm ▸ hY
  have hval := hθ.exitAt_mark c hρ R h (i := 1) (j := 0) (by decide) (by decide) hz
  exact (congrArg (fun v => v - h 0 + commonGain ρ θ) hval).trans_le
    (hc.first_comparison_with_gain he c hρ hθ hh hz)

end PentagonComparison

end DelaunayDirect.TerminalRefinement
