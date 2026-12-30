module

public import DelaunayChains.IntegerCoordinates.FanGeometry
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public noncomputable section
namespace DelaunayChains.IntegerCoordinates
open AffineMap Filter Topology
open scoped OnePoint

variable {K : Set Pt} {c p q z : Pt}

def exteriorRay (c p : Pt) : Set Pt := lineMap c p '' Set.Ici (1 : ℝ)

theorem start_mem_exteriorRay (c p : Pt) : p ∈ exteriorRay c p :=
  ⟨1, Set.mem_Ici.mpr le_rfl, lineMap_apply_one ..⟩

theorem wbtw_of_mem_exteriorRay (hz : z ∈ exteriorRay c p) : Wbtw ℝ c p z :=
  wbtw_iff_left_eq_or_right_mem_image_Ici.mpr (.inr hz)

theorem exteriorRay_inter_hull (hK : Convex ℝ K) (hk : IsClosed K)
    (hc : c ∈ interior K) (hp : p ∈ frontier K) : exteriorRay c p ∩ K = {p} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨start_mem_exteriorRay c p, frontier_subset_iff_isClosed.mpr hk hp⟩)
  rintro z ⟨hz, hzk⟩
  exact (frontier_eq_of_mem_segment hK hc hp (subset_closure hzk)
    (wbtw_of_mem_exteriorRay hz).mem_segment).symm

theorem exteriorRay_disjoint (hK : Convex ℝ K) (hk : IsCompact K)
    (hc : c ∈ interior K) (hp : p ∈ frontier K) (hq : q ∈ frontier K) (hne : p ≠ q) :
    Disjoint (exteriorRay c p) (exteriorRay c q) := by
  refine Set.disjoint_left.mpr fun z hpz hqz => ?_
  have hw := wbtw_of_mem_exteriorRay hpz
  have hz : z ≠ c := by
    rintro rfl
    exact hp.2 (((wbtw_self_iff ℝ).mp hw).symm ▸ hc)
  have hit := existsUnique_frontier_ray hK hk hc (sub_ne_zero.mpr hz)
  exact hne (hit.unique ⟨hp, hw.sameRay_vsub_left.symm⟩
    ⟨hq, (wbtw_of_mem_exteriorRay hqz).sameRay_vsub_left.symm⟩)

theorem exteriorRay_param (hne : c ≠ p) :
    Continuous (lineMap c p : ℝ → Pt) ∧ Function.Injective (lineMap c p : ℝ → Pt) ∧
      Tendsto (fun t : ℝ => (lineMap c p t : OnePoint Pt)) atTop (𝓝 ∞) := by
  refine ⟨(lipschitzWith_lineMap c p).continuous, lineMap_injective ℝ hne, ?_⟩
  have ht : Tendsto (lineMap c p : ℝ → Pt) atTop (cocompact Pt) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop c
    simp only [dist_lineMap_left]
    exact tendsto_norm_atTop_atTop.atTop_mul_const (dist_pos.mpr hne)
  rw [← coclosedCompact_eq_cocompact] at ht
  exact OnePoint.tendsto_coe_infty.comp ht

end DelaunayChains.IntegerCoordinates
