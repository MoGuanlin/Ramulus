module

public import DelaunayChains.LabelExtension.PriorityCover

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension.OrientedSquare

open Set Function Metric
open scoped Gradient

variable {Ω : Set Pt} {Fe : Pt → ℝ} {B : ℕ → OrientedSquare}

theorem Adapted.diagonal_eq_zero {A : OrientedSquare} (h : A.Adapted Fe Ω) :
    fderiv ℝ Fe A.center (direction A.frame none) = 0 := by
  rw [direction, map_smul, map_sub, h.component, h.component, sub_self, smul_zero]

theorem isClosed_side (A : OrientedSquare) (j : Fin 2) (s : Bool) :
    IsClosed (A.side j s) := by
  have hc : Continuous fun p => A.frame p j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp A.frame.continuous
  exact isClosed_closure.inter (isClosed_eq (hc.sub continuous_const) continuous_const)

structure OrderedCover (Fe : Pt → ℝ) (Ω : Set Pt) (B : ℕ → OrientedSquare) : Prop where
  adapted : ∀ i, (B i).Adapted Fe Ω
  covers : Ω ⊆ ⋃ i, (B i).region
  side_bound : ∀ i j s, LipschitzOnWith 1 Fe ((B i).side j s)
  open_patch : ∀ i, IsOpen (patch B i)
  disjoint : Pairwise (Disjoint on patch B)

theorem exists_orderedCover (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hf : ContDiffOn ℝ 1 Fe Ω) (hg : ∀ p ∈ Ω, ‖∇ Fe p‖ < Real.sqrt 2) :
    ∃ B, OrderedCover Fe Ω B := by
  obtain ⟨B, ha, hc⟩ := exists_adapted_cover ho hne hf hg
  exact ⟨B, ha, hc, fun i => (B i).lipschitzOnWith_side ho hf (ha i),
    isOpen_patch B, pairwise_disjoint_patch B⟩

theorem clearance_of_isLeast {p : Pt} {i : ℕ}
    (hi : IsLeast {j | p ∈ closure (B j).region} i) :
    ∃ r > 0, ∀ j < i, ∀ q ∈ closure (B j).region, r ≤ dist q p := by
  have hn : p ∉ earlier B i := by
    intro hp
    obtain ⟨j, hj, hp⟩ := mem_iUnion₂.mp hp
    exact (hi.2 hp).not_gt hj
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (isClosed_earlier B i).isOpen_compl p hn
  exact ⟨r, hr, fun j hj q hq => le_of_not_gt fun h =>
    hb (mem_ball.mpr h) (mem_iUnion₂.mpr ⟨j, hj, hq⟩)⟩

namespace OrderedCover

variable (h : OrderedCover Fe Ω B)
include h

theorem closure_region_subset (i : ℕ) : closure (B i).region ⊆ Ω :=
  fun p hp => ((h.adapted i).bounds p hp).1

theorem closure_patch_subset (i : ℕ) : closure (patch B i) ⊆ Ω :=
  (closure_mono sdiff_subset).trans (h.closure_region_subset i)

theorem priority {p : Pt} (hp : p ∈ Ω) :
    ∃ i, IsLeast {j | p ∈ closure (B j).region} i ∧ p ∈ closure (patch B i) ∧
      (p ∈ patch B i ∨ ∃ j s, p ∈ (B i).side j s) := by
  obtain ⟨i, hn, hc, ha⟩ := OrientedSquare.priority B (h.covers hp)
  refine ⟨i, ⟨closure_mono sdiff_subset hc, ?_⟩, hc, ha⟩
  exact fun j hj => le_of_not_gt fun hji => hn (mem_iUnion₂.mpr ⟨j, hji, hj⟩)

theorem iUnion_closure_patch : (⋃ i, closure (patch B i)) = Ω := by
  refine Subset.antisymm (iUnion_subset h.closure_patch_subset) fun p hp => ?_
  obtain ⟨i, _, hc, _⟩ := h.priority hp
  exact mem_iUnion.mpr ⟨i, hc⟩

theorem sdiff_patches_subset_sides :
    Ω \ (⋃ i, patch B i) ⊆ ⋃ i, ⋃ j, ⋃ s, (B i).side j s := by
  rintro p ⟨hp, hn⟩
  obtain ⟨i, _, _, ha⟩ := h.priority hp
  obtain ⟨j, s, hs⟩ := ha.resolve_left fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩)
  exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, s, hs⟩⟩

end OrderedCover
end DelaunayChains.LabelExtension.OrientedSquare
