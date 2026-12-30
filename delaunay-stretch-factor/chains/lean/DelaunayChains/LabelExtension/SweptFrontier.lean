import DelaunayChains.LabelExtension.PeriodLabels
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.GeneratingChords
import DelaunayChains.LabelExtension.ClosedSweep
import DelaunayChains.LabelExtension.SweptOpen

namespace DelaunayChains.LabelExtension.MainRun

open Filter Set Topology

variable {N : LimitFigureBounds} {M : MainRun N} {P : UnitPeriod N} {τ d : Pt}
  {κ : ℝ} {hk₀ : 0 < κ} {D : Disk} {a b : Pt}

theorem Chord.segment_subset_closure_sweptRegion (hc : M.Chord P τ hk₀ D a b) :
    segment ℝ a b ⊆ closure (M.sweptRegion P τ hk₀) := by
  rw [← closure_openSegment]
  exact closure_mono hc.subset_sweptRegion

theorem sweptRegion_subset_closedSweep : M.sweptRegion P τ hk₀ ⊆ M.closedSweep P τ κ := by
  rintro _ ⟨D, a, b, hc, hz⟩
  exact hc.segment_subset_closedSweep (openSegment_subset_segment ℝ a b hz)

section Limits

variable (M P τ) (hk : PeriodScaleBounds κ)

theorem tips_mem_closure_sweptRegion :
    M.place τ ∈ closure (M.sweptRegion P τ hk.pos) ∧
    starPt (M.place τ) ∈ closure (M.sweptRegion P τ hk.pos) := by
  obtain ⟨θ, hθ, _⟩ := Switch.end_mem_arc N
  let z := midpoint ℝ (Switch.apex N) (normal θ)
  have hz : z ∈ P.closedSweep := Or.inl ⟨θ, hθ, midpoint_mem_segment _ _⟩
  have hmid (l : ℕ) : M.levelMap τ κ l z ∈ M.sweptRegion P τ hk.pos := by
    refine ⟨_, _, _, .switch l hθ, ?_⟩
    change M.levelAffine τ κ l (midpoint ℝ (Switch.apex N) (normal θ)) ∈ _
    rw [AffineMap.map_midpoint]
    exact midpoint_mem_openSegment _ _
  have ht := (M.tendstoUniformlyOn_levelMap P τ hk).tendsto_at hz
  exact ⟨mem_closure_of_tendsto ht (Eventually.of_forall hmid),
    mem_closure_of_tendsto ((starPt.continuous.tendsto _).comp ht)
      (Eventually.of_forall fun l => star_mem_sweptRegion (hmid l))⟩

theorem closure_sweptRegion_eq_closedSweep :
    closure (M.sweptRegion P τ hk.pos) = M.closedSweep P τ κ := by
  refine Subset.antisymm ((M.isCompact_closedSweep P τ hk).isClosed.closure_subset_iff.mpr
    sweptRegion_subset_closedSweep) ?_
  obtain ⟨hr, hl⟩ := M.tips_mem_closure_sweptRegion P τ hk
  intro z hz
  rcases (M.mem_closedSweep_iff P τ hk.pos).mp hz with rfl | rfl | ⟨D, a, b, hc, hz⟩
  · exact hr
  · exact hl
  · exact hc.segment_subset_closure_sweptRegion hz

theorem sites_subset_closure_sweptRegion :
    M.sites P τ κ ⊆ closure (M.sweptRegion P τ hk.pos) := by
  obtain ⟨hr, hl⟩ := M.tips_mem_closure_sweptRegion P τ hk
  intro z hz
  rcases eq_or_ne z (M.place τ) with rfl | hzr
  · exact hr
  rcases eq_or_ne z (starPt (M.place τ)) with rfl | hzl
  · exact hl
  obtain ⟨D, C, hg, hC⟩ := M.generator_of_site P τ hk.pos hz hzr hzl
  obtain ⟨a, b, hc, hab⟩ := hg.chord_through hC
  exact hc.segment_subset_closure_sweptRegion
    (pair_subset (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) hab)

end Limits

variable (M) (h : P.Tests τ) (hk : PeriodScaleBounds κ) (ho : PlacementBounds M.origin M.scale)
  (hj : P.Joins τ d κ)
include h hk ho hj

theorem closure_sweptRegion :
    closure (M.sweptRegion P τ hk.pos) = M.sweptRegion P τ hk.pos ∪ M.sites P τ κ := by
  refine Subset.antisymm ?_ (union_subset subset_closure (M.sites_subset_closure_sweptRegion P τ hk))
  rw [M.closure_sweptRegion_eq_closedSweep P τ hk]
  have ht := M.tip_mem_sites P τ κ
  intro z hz
  rcases (M.mem_closedSweep_iff P τ hk.pos).mp hz with rfl | rfl | ⟨D, a, b, hc, hz⟩
  · exact Or.inr ht
  · exact Or.inr (M.star_mem_sites ht)
  have he := hc.emptyChord h hk ho hj
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with rfl | rfl | hz
  · exact Or.inr he.left_mem.1
  · exact Or.inr he.right_mem.1
  · exact Or.inl (hc.subset_sweptRegion hz)

theorem frontier_sweptRegion : frontier (M.sweptRegion P τ hk.pos) = M.sites P τ κ := by
  rw [(M.isOpen_sweptRegion hk.pos hj).frontier_eq, M.closure_sweptRegion h hk ho hj,
    union_sdiff_left]
  exact (sweptRegion_disjoint_sites h hk ho hj).symm.sdiff_eq_left

end DelaunayChains.LabelExtension.MainRun
