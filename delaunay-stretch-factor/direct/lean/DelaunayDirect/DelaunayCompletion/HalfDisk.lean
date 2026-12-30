module

public import DelaunayDirect.DelaunayCompletion.PlanarDisk
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Metric

inductive HalfDisk where
  | upper
  | lower

namespace HalfDisk

def left : Pt := !₂[-1, 0]
def right : Pt := !₂[1, 0]

theorem left_ne_right : left ≠ right := by
  intro h
  have : (-1 : ℝ) = 1 := congrArg x h
  norm_num at this

def diameter : Set Pt := closedBall (0 : Pt) 1 ∩ {p | p 1 = 0}

theorem isClosed_diameter : IsClosed diameter :=
  isClosed_closedBall.inter (isClosed_eq (by fun_prop) continuous_const)

theorem mem_diameter {p : Pt} : p ∈ diameter ↔ p ∈ closedBall (0 : Pt) 1 ∧ p 1 = 0 :=
  Iff.rfl

theorem mem_diameter_coords {p : Pt} : p ∈ diameter ↔ p 0 ^ 2 ≤ 1 ∧ p 1 = 0 := by
  rw [mem_diameter]
  refine and_congr_left fun hy => ?_
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg zero_le_one, dist_sq_coordinates]
  simp [x, y, hy]

theorem diameter_eq_segment : diameter = segment ℝ left right := by
  ext p
  rw [mem_diameter_coords]
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨hl, hr⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hx)
    refine ⟨(1 - p 0) / 2, (1 + p 0) / 2, by linarith, by linarith, by ring, ?_⟩
    ext i
    fin_cases i <;> simp [left, right, hy]
    ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp [left, right, sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith

theorem diameter_inter_sphere : diameter ∩ sphere (0 : Pt) 1 = {left, right} := by
  ext p
  rw [Set.mem_inter_iff, mem_diameter_coords, mem_sphere, ← sq_eq_sq₀ dist_nonneg zero_le_one,
    dist_sq_coordinates, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [x, y, PiLp.zero_apply, sub_zero]
  constructor
  · rintro ⟨⟨_, hy⟩, he⟩
    rw [hy, zero_pow (by decide : 2 ≠ 0), add_zero, sq_eq_sq_iff_eq_or_eq_neg] at he
    rcases he with hx | hx
    · right
      ext i
      fin_cases i <;> simp [right, hx, hy]
    · left
      ext i
      fin_cases i <;> simp [left, hx, hy]
  · rintro (rfl | rfl) <;> norm_num [left, right]

def height : HalfDisk → Pt →L[ℝ] ℝ
  | upper => EuclideanSpace.proj 1
  | lower => -EuclideanSpace.proj 1

variable (s : HalfDisk)

def point (u v : ℝ) : Pt :=
  match s with
  | upper => !₂[u, v]
  | lower => !₂[u, -v]

@[simp] theorem point_fst (u v : ℝ) : s.point u v 0 = u := by cases s <;> rfl

@[simp] theorem height_point (u v : ℝ) : s.height (s.point u v) = v := by
  cases s <;> simp [height, point]

theorem point_coords (p : Pt) : s.point (p 0) (s.height p) = p := by
  ext i
  cases s <;> fin_cases i <;> simp [point, height]

theorem height_eq_zero {p : Pt} : s.height p = 0 ↔ p 1 = 0 := by
  cases s <;> simp [height]

theorem dist_sq (p : Pt) : dist p 0 ^ 2 = p 0 ^ 2 + s.height p ^ 2 := by
  rw [dist_sq_coordinates]
  cases s <;> simp [x, y, height]

def region : Set Pt := closedBall (0 : Pt) 1 ∩ s.height ⁻¹' Set.Ici 0

def semicircle : Set Pt := s.region ∩ sphere (0 : Pt) 1

theorem mem_region {p : Pt} : p ∈ s.region ↔ p ∈ closedBall (0 : Pt) 1 ∧ 0 ≤ s.height p :=
  Iff.rfl

theorem mem_semicircle {p : Pt} :
    p ∈ s.semicircle ↔ p ∈ sphere (0 : Pt) 1 ∧ 0 ≤ s.height p :=
  ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sphere_subset_closedBall h.1, h.2⟩, h.1⟩⟩

theorem mem_semicircle_coords {p : Pt} :
    p ∈ s.semicircle ↔ p 0 ^ 2 + s.height p ^ 2 = 1 ∧ 0 ≤ s.height p := by
  rw [mem_semicircle, mem_sphere, ← sq_eq_sq₀ dist_nonneg zero_le_one, s.dist_sq, one_pow]

theorem region_union : upper.region ∪ lower.region = closedBall (0 : Pt) 1 := by
  ext p
  change (_ ∧ 0 ≤ p 1) ∨ (_ ∧ 0 ≤ -p 1) ↔ _
  rw [neg_nonneg, ← and_or_left, and_iff_left (le_total 0 (p 1))]

theorem region_inter : upper.region ∩ lower.region = diameter := by
  ext p
  change (_ ∧ 0 ≤ p 1) ∧ (_ ∧ 0 ≤ -p 1) ↔ _ ∧ p 1 = 0
  rw [neg_nonneg]
  grind

theorem diameter_subset_region : diameter ⊆ s.region := by
  rw [← region_inter]
  cases s
  · exact Set.inter_subset_left
  · exact Set.inter_subset_right

theorem semicircle_union : upper.semicircle ∪ lower.semicircle = sphere (0 : Pt) 1 := by
  rw [semicircle, semicircle, ← Set.union_inter_distrib_right, region_union,
    Set.inter_eq_self_of_subset_right sphere_subset_closedBall]

theorem semicircle_inter : upper.semicircle ∩ lower.semicircle = {left, right} := by
  rw [semicircle, semicircle, Set.inter_inter_inter_comm, region_inter, Set.inter_self,
    diameter_inter_sphere]

theorem diameter_inter_semicircle : diameter ∩ s.semicircle = {left, right} := by
  rw [semicircle, ← Set.inter_assoc, Set.inter_eq_self_of_subset_left s.diameter_subset_region,
    diameter_inter_sphere]

theorem convex_region : Convex ℝ s.region :=
  (convex_closedBall _ _).inter (convex_halfSpace_ge s.height.toLinearMap.isLinear 0)

theorem isClosed_region : IsClosed s.region :=
  isClosed_closedBall.inter (isClosed_Ici.preimage s.height.continuous)

theorem isClosed_semicircle : IsClosed s.semicircle :=
  s.isClosed_region.inter isClosed_sphere

theorem mem_interior_region {p : Pt} :
    p ∈ interior s.region ↔ p ∈ ball (0 : Pt) 1 ∧ 0 < s.height p := by
  have h : Function.Surjective s.height := fun t => ⟨s.point 0 t, s.height_point 0 t⟩
  rw [region, interior_inter, interior_closedBall _ one_ne_zero,
    s.height.interior_preimage h, interior_Ici]
  rfl

theorem frontier_region : frontier s.region = diameter ∪ s.semicircle := by
  ext p
  rw [s.isClosed_region.frontier_eq, Set.mem_sdiff, mem_region, mem_interior_region,
    Set.mem_union, mem_diameter, ← s.height_eq_zero, mem_semicircle, mem_closedBall, mem_ball,
    mem_sphere]
  grind

theorem disk : IsDiskWithBoundary s.region (diameter ∪ s.semicircle) := by
  rw [← s.frontier_region]
  refine .of_convex s.convex_region s.isClosed_region ?_
    (isBounded_closedBall.subset Set.inter_subset_left)
  refine ⟨s.point 0 (1 / 2), s.mem_interior_region.mpr ?_⟩
  rw [mem_ball, ← sq_lt_sq₀ dist_nonneg zero_le_one, s.dist_sq, point_fst, height_point]
  norm_num

def diameterParam : unitInterval ≃ₜ diameter :=
  let f := Path.segment left right
  have hi : Function.Injective f := Path.segment_injective_of_ne left_ne_right
  (f.continuous.isClosedEmbedding hi).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr ((Path.range_segment _ _).trans diameter_eq_segment.symm))

theorem diameterParam_apply (t : unitInterval) :
    (diameterParam t).val = Path.segment left right t := rfl

@[simp] theorem diameterParam_zero : (diameterParam 0).val = left :=
  (Path.segment _ _).source

@[simp] theorem diameterParam_one : (diameterParam 1).val = right :=
  (Path.segment _ _).target

def liftDiameter : diameter ≃ₜ s.semicircle where
  toFun p := ⟨s.point (p.val 0) (Real.sqrt (1 - p.val 0 ^ 2)), by
    have h := sub_nonneg.mpr (mem_diameter_coords.mp p.property).1
    rw [mem_semicircle_coords, point_fst, height_point, Real.sq_sqrt h]
    exact ⟨add_sub_cancel _ _, Real.sqrt_nonneg _⟩⟩
  invFun q := ⟨!₂[q.val 0, 0], by
    have h := (s.mem_semicircle_coords.mp q.property).1
    exact mem_diameter_coords.mpr
      ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans_eq h, rfl⟩⟩
  left_inv p := by
    apply Subtype.ext
    change (!₂[s.point (p.val 0) (Real.sqrt (1 - p.val 0 ^ 2)) 0, 0] : Pt) = p.val
    rw [point_fst]
    have hy := (mem_diameter.mp p.property).2
    ext i
    fin_cases i <;> simp [hy]
  right_inv q := by
    apply Subtype.ext
    change s.point (q.val 0) (Real.sqrt (1 - q.val 0 ^ 2)) = q.val
    obtain ⟨he, hn⟩ := s.mem_semicircle_coords.mp q.property
    rw [show 1 - q.val 0 ^ 2 = s.height q.val ^ 2 by linarith, Real.sqrt_sq hn, point_coords]
  continuous_toFun := by
    apply Continuous.subtype_mk
    cases s <;> unfold point <;> fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

theorem liftDiameter_symm_apply (q : s.semicircle) :
    (s.liftDiameter.symm q).val = !₂[q.val 0, 0] := rfl

def semicircleParam : unitInterval ≃ₜ s.semicircle := diameterParam.trans s.liftDiameter

theorem semicircleParam_apply (t : unitInterval) :
    (s.semicircleParam t).val =
      s.point ((diameterParam t).val 0) (Real.sqrt (1 - (diameterParam t).val 0 ^ 2)) := rfl

@[simp] theorem semicircleParam_zero : (s.semicircleParam 0).val = left := by
  rw [semicircleParam_apply, diameterParam_zero]
  cases s <;> norm_num [point, left]

@[simp] theorem semicircleParam_one : (s.semicircleParam 1).val = right := by
  rw [semicircleParam_apply, diameterParam_one]
  cases s <;> norm_num [point, right]

theorem diameterParam_eq_semicircleParam_iff (t u : unitInterval) :
    (diameterParam t).val = (s.semicircleParam u).val ↔
      (t = 0 ∧ u = 0) ∨ (t = 1 ∧ u = 1) := by
  constructor
  · intro h
    have hm : (diameterParam t).val ∈ diameter ∩ s.semicircle :=
      ⟨(diameterParam t).property, h.symm ▸ (s.semicircleParam u).property⟩
    rw [diameter_inter_semicircle, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with ht | ht
    · left
      exact ⟨diameterParam.injective (Subtype.ext (ht.trans diameterParam_zero.symm)),
        s.semicircleParam.injective (Subtype.ext (by rw [← h, ht, semicircleParam_zero]))⟩
    · right
      exact ⟨diameterParam.injective (Subtype.ext (ht.trans diameterParam_one.symm)),
        s.semicircleParam.injective (Subtype.ext (by rw [← h, ht, semicircleParam_one]))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

end HalfDisk
end DelaunayDirect.DelaunayCompletion
