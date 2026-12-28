module

public import DelaunayStretch.LowerBound.PortionPaths
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) (hn : 0 < n)
  {p : Pt}

def outerCirclePoint (R : ODERootData) (z : Circle) : Pt :=
  (rootDisk R).center + (20 : ℝ) • Complex.orthonormalBasisOneI.repr (z : ℂ)

theorem continuous_outerCirclePoint (R : ODERootData) : Continuous (outerCirclePoint R) := by
  have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtypeVal
  exact continuous_const.add
    ((Complex.orthonormalBasisOneI.repr.continuous.comp hc).const_smul (20 : ℝ))

theorem outerCirclePoint_mem_outerSphere (R : ODERootData) (z : Circle) :
    outerCirclePoint R z ∈ Metric.sphere (rootDisk R).center 20 := by
  rw [Metric.mem_sphere, outerCirclePoint, dist_self_add_left, norm_smul,
    LinearIsometryEquiv.norm_map, Circle.norm_coe, Real.norm_eq_abs]
  norm_num

def rayTipDirection (i : Fin 5) : Circle :=
  ⟨Complex.orthonormalBasisOneI.repr.symm
    ((20 : ℝ)⁻¹ • (rayTip C hn i - (rootDisk R).center)), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [LinearIsometryEquiv.norm_map, norm_smul,
      ← dist_eq_norm, dist_rayTip_rootCenter, Real.norm_eq_abs]
    norm_num⟩

theorem outerCirclePoint_rayTipDirection (i : Fin 5) :
    outerCirclePoint R (rayTipDirection C hn i) = rayTip C hn i := by
  unfold outerCirclePoint rayTipDirection
  rw [LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ (by norm_num : (20 : ℝ) ≠ 0),
    add_sub_cancel]

def outerArcPath (i : Fin 5) : Path (rayTip C hn i) (rayTip C hn (i + 1)) :=
  ((Circle.path (rayTipDirection C hn i) (rayTipDirection C hn (i + 1))).map
    (continuous_outerCirclePoint R)).cast (outerCirclePoint_rayTipDirection C hn i).symm
      (outerCirclePoint_rayTipDirection C hn (i + 1)).symm

theorem range_outerArcPath_subset_outerSphere (i : Fin 5) :
    range (outerArcPath C hn i) ⊆ Metric.sphere (rootDisk R).center 20 :=
  range_subset_iff.mpr fun _ => outerCirclePoint_mem_outerSphere R _

def portionLoop (i : Fin 5) : Path (rayTip C hn (i + 1)) (rayTip C hn (i + 1)) :=
  (excursionPortionPath C hn i).trans (outerArcPath C hn i)

theorem range_portionLoop (i : Fin 5) :
    range (portionLoop C hn i) = excursionPortion C hn i ∪ range (outerArcPath C hn i) := by
  rw [portionLoop, Path.trans_range, range_excursionPortionPath]

theorem range_portionLoop_inter_of_subset_outerBall (i : Fin 5) {s : Set Pt}
    (hs : s ⊆ Metric.ball (rootDisk R).center 20) :
    range (portionLoop C hn i) ∩ s = excursionPortion C hn i ∩ s := by
  have hd := Metric.sphere_disjoint_ball.mono (range_outerArcPath_subset_outerSphere C hn i) hs
  rw [range_portionLoop, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd, union_empty]

theorem range_portionLoop_inter_pathBox (i : Fin 5) :
    range (portionLoop C hn i) ∩ pathBox R = excursionPortion C hn i ∩ pathBox R :=
  range_portionLoop_inter_of_subset_outerBall C hn i (pathBox_subset_outerBall R)

theorem mem_range_portionLoop_iff_of_mem_pathBox (i : Fin 5) (hp : p ∈ pathBox R) :
    p ∈ range (portionLoop C hn i) ↔ p ∈ excursionPortion C hn i := by
  refine (and_iff_left hp).symm.trans ?_
  rw [← mem_inter_iff, range_portionLoop_inter_pathBox, mem_inter_iff, and_iff_left hp]

theorem range_portionLoop_inter_diskUnion (i : Fin 5) :
    range (portionLoop C hn i) ∩ (twoWingChain C n).diskUnion = railPortion C hn i := by
  rw [range_portionLoop_inter_of_subset_outerBall C hn i (diskUnion_subset_outerBall C hn)]
  apply Subset.antisymm
  · rintro z ⟨hz, hk⟩
    have hb : excursionBase C hn z ∈ railPortion C hn i := hz.2
    rwa [(excursionBase_spec C hn hz.1).2.unique (.fixed hk)] at hb
  · rw [excursionPortion_eq]
    exact fun _ hz => ⟨Or.inl (Or.inl hz), railCurve_subset_diskUnion C n
      (railPortion_subset C hn i hz)⟩

theorem range_portionLoop_disjoint_interior_diskUnion (i : Fin 5) :
    Disjoint (range (portionLoop C hn i)) (interior (twoWingChain C n).diskUnion) := by
  refine disjoint_left.mpr fun p hp hi => ?_
  have hr := (range_portionLoop_inter_diskUnion C hn i).subset ⟨hp, interior_subset hi⟩
  have hf := railPortion_subset C hn i hr
  rw [← frontier_diskUnion C hn] at hf
  exact hf.2 hi

theorem notMem_range_portionLoop_of_notMem_excursionSet (hp : p ∈ pathBox R)
    (hf : p ∉ excursionSet C hn) (i : Fin 5) : p ∉ range (portionLoop C hn i) :=
  fun hl => hf ((mem_range_portionLoop_iff_of_mem_pathBox C hn i hp).mp hl).1

end DelaunayStretch.LowerBound.TwoWingChain
