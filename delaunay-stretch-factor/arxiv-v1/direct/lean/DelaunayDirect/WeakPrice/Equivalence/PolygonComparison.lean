module

public import DelaunayDirect.WeakPrice.Equivalence.PolygonMarks
public import DelaunayDirect.UpperDirect.TerminalReadingApproximants

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set

def PolygonComparisonOn (P : ℝ) (R : SideReading) (c : ℂ) (ρ : ℝ)
    {n : ℕ} (θ h : Fin (n + 1) → ℝ) : Prop :=
  ∀ ⦃i j : Fin (n + 1)⦄, i ≠ j → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x)

def PolygonComparison (P : ℝ) (R : SideReading) : Prop :=
  ∀ ⦃n : ℕ⦄, 3 ≤ n + 1 → ∀ (c : ℂ) ⦃ρ : ℝ⦄, 0 < ρ →
    ∀ ⦃θ h : Fin (n + 1) → ℝ⦄, Ordered θ → SideBounds ρ θ h → PolygonComparisonOn P R c ρ θ h

variable {P ρ x y : ℝ} {R : SideReading}

private theorem triangle_sides_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ∃ A B C k : Fin 3, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      s(A, B) = s(i, i + 1) ∧ s(A, C) = s(j, j + 1) ∧ s(B, C) = s(k, k + 1) := by
  simp only [Sym2.eq_iff]
  decide +revert

theorem Ordered.comparison_triangle {θ h : Fin 3 → ℝ} (hθ : Ordered θ)
    (c : ℂ) (hρ : 0 < ρ) (hh : SideBounds ρ θ h) (hr : OrientationIndependent R)
    (hc : TriangleComparison P R) : PolygonComparisonOn P R c ρ θ h := by
  intro i j hij x hx y hy
  obtain ⟨A, B, C, k, hab, hac, hbc, hi, hj, hk⟩ := triangle_sides_of_ne hij
  have hu : TriangleBounds (fun t => circleMap c ρ (θ t)) h A B C :=
    ⟨hθ.not_collinear c hρ hab hac hbc, hθ.side_bound_of_pair c hρ hh hi,
      hθ.side_bound_of_pair c hρ hh hk, hθ.side_bound_of_pair c hρ hh hj⟩
  exact hθ.comparison_one_face c hρ hh hr hc hu hi hj hx hy

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ}

theorem PolygonComparisonOn.inherited {c : ℂ} {m : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hc : PolygonComparisonOn P R c ρ (θ ∘ f) (h ∘ f)) (hf : StrictMono f)
    {a b : Fin (m + 1)} (ha : f (a + 1) = f a + 1) (hb : f (b + 1) = f b + 1)
    (hab : f a ≠ f b) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    sideValue R ρ θ h (f b) (π - oppositeAngle θ (f b)) y -
      sideValue R ρ θ h (f a) (oppositeAngle θ (f a)) x ≤
        P * dist (mark c ρ θ (f b) y) (mark c ρ θ (f a) x) := by
  have hle := hc (fun e => hab (congrArg f e)) x hx y hy
  rwa [sideValue_comp_of_add_one hf ha, sideValue_comp_of_add_one hf hb,
    oppositeAngle_comp_of_add_one hf ha, oppositeAngle_comp_of_add_one hf hb,
    mark_comp_of_add_one ha, mark_comp_of_add_one hb] at hle

namespace PolygonSplit

variable (s : PolygonSplit n) (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
  (hr : OrientationIndependent R)
  (hd : |h s.j - h s.i| ≤ dist (circleMap c ρ (θ s.i)) (circleMap c ρ (θ s.j)))
  (hi : PolygonComparisonOn P R c ρ (θ ∘ s.inside) (h ∘ s.inside))
  (ho : PolygonComparisonOn P R c ρ (θ ∘ s.outside) (h ∘ s.outside))
include hθ hρ hr hd hi ho

theorem comparison_across_cut {a : Fin (s.span + 1)} {b : Fin (n - s.span + 2)}
    (ha : a ≠ s.insideCut) (hb : b ≠ s.outsideCut) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    let i := s.inside a
    let j := s.outside b
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
        P * dist (mark c ρ θ j y) (mark c ρ θ i x) ∧
    sideValue R ρ θ h i (π - oppositeAngle θ i) x - sideValue R ρ θ h j (oppositeAngle θ j) y ≤
        P * dist (mark c ρ θ i x) (mark c ρ θ j y) := by
  obtain ⟨z, hz, hz', hm, ht⟩ := s.exists_cut_fraction hθ c hρ a b hx hy
  obtain ⟨hio, hoi⟩ := s.cut_readings hθ c hρ hr hd hz
  have h₁ := hi ha x hx (1 - z) hz'
  have h₂ := hi ha.symm (1 - z) hz' x hx
  rw [hm, hio] at h₁
  rw [hm, ← hoi] at h₂
  have forward := comparison_trans ht h₁ (ho hb.symm z hz y hy)
  have backward := comparison_trans ht.symm (ho hb y hy z hz) h₂
  have ea := s.inside_add_one ha
  have eb := s.outside_add_one hb
  simpa only [sideValue_comp_of_add_one s.strictMono_inside ea,
    sideValue_comp_of_add_one s.strictMono_outside eb,
    oppositeAngle_comp_of_add_one s.strictMono_inside ea,
    oppositeAngle_comp_of_add_one s.strictMono_outside eb,
    mark_comp_of_add_one ea, mark_comp_of_add_one eb] using And.intro forward backward

theorem comparison : PolygonComparisonOn P R c ρ θ h := by
  intro i j hij x hx y hy
  rcases s.side_cases i with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rcases s.side_cases j with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · exact hi.inherited s.strictMono_inside (s.inside_add_one ha) (s.inside_add_one hb) hij hx hy
  · exact (s.comparison_across_cut hθ c hρ hr hd hi ho ha hb hx hy).1
  · exact (s.comparison_across_cut hθ c hρ hr hd hi ho hb ha hy hx).2
  · exact ho.inherited s.strictMono_outside (s.outside_add_one ha) (s.outside_add_one hb) hij hx hy

end PolygonSplit

theorem TriangleComparison.polygonComparison (hc : TriangleComparison P R)
    (hr : OrientationIndependent R) : PolygonComparison P R := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c ρ hρ θ h hθ hh
    by_cases he : n = 2
    · subst n
      exact hθ.comparison_triangle c hρ hh hr hc
    obtain ⟨s, hs, hi, ho, bi, bo⟩ := hθ.exists_strict_polygon_split c hρ hh (by omega)
    obtain ⟨⟨hmin, hlt⟩, ⟨hmin', hlt'⟩⟩ := s.sizes
    exact s.comparison hθ c hρ hr hs.le
      (ih s.span hlt hmin c hρ hi bi) (ih (n - s.span + 1) hlt' hmin' c hρ ho bo)

theorem ReadingLocallyLipschitz.polygonComparison {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ReadingLocallyLipschitz f) (hs : ReadingSquaredBoundAE P f) (hP : 1 ≤ P)
    (hk : ReadingKSecantNonneg f)
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1,
      f t k z = k + f t (-k) (1 - z)) : PolygonComparison P (readSide f) :=
  (hf.triangleComparison hs hP hk).polygonComparison
    (orientationIndependent_ofNormalized fun _ hφ => hr _ (mapsTo_readingParam hφ))

end DelaunayDirect.TerminalRefinement
