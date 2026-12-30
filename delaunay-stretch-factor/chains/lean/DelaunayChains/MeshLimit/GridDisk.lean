module

public import DelaunayChains.MeshLimit.FiniteMesh
public import DelaunayChains.ChainReduction.Faces
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set

namespace OrientedSquare

variable (B : OrientedSquare) (n : ℕ) (z : ℤ × ℤ)

theorem latticePoint_injective {h : ℝ} (hh : 0 < h) :
    Function.Injective (B.latticePoint h) := by
  intro u v huv
  have he := B.placement.injective huv
  exact Prod.ext (Int.cast_injective (α := ℝ) (mul_right_cancel₀ hh.ne' (congrArg x he)))
    (Int.cast_injective (α := ℝ) (mul_right_cancel₀ hh.ne' (congrArg y he)))

def cornerIndices : Finset (ℤ × ℤ) :=
  ({z.1, z.1 + 1} : Finset ℤ) ×ˢ {z.2, z.2 + 1}

def gridVertices : Finset Pt :=
  (cornerIndices z).image (B.latticePoint (meshStep n))

def gridDisk : Disk where
  center := B.placement !₂[((z.1 : ℝ) + 1 / 2) * meshStep n,
    ((z.2 : ℝ) + 1 / 2) * meshStep n]
  radius := √(meshStep n ^ 2 / 2)
  radius_pos := Real.sqrt_pos.mpr (half_pos (sq_pos_of_pos (meshStep_pos n)))

def diagonal : Pt × Pt :=
  (B.latticePoint (meshStep n) (z.1, z.2 + 1), B.latticePoint (meshStep n) (z.1 + 1, z.2))

theorem diagonal_vector :
    (B.diagonal n z).2 - (B.diagonal n z).1 =
      B.placement.linearIsometryEquiv !₂[meshStep n, -meshStep n] := by
  simp only [diagonal, latticePoint, ← vsub_eq_sub, ← B.placement.map_vsub]
  congr 1
  ext j
  fin_cases j <;> simp <;> ring

theorem card_gridVertices : (B.gridVertices n z).card = 4 := by
  rw [gridVertices, Finset.card_image_of_injective _ (B.latticePoint_injective (meshStep_pos n)),
    cornerIndices, Finset.card_product, Finset.card_pair_eq_two_iff.mpr (by omega),
    Finset.card_pair_eq_two_iff.mpr (by omega)]

theorem diagonal_ne : (B.diagonal n z).1 ≠ (B.diagonal n z).2 := by
  intro he
  have := congrArg Prod.fst (B.latticePoint_injective (meshStep_pos n) he)
  exact (show z.1 ≠ z.1 + 1 by omega) this

theorem diagonal_mem :
    (B.diagonal n z).1 ∈ B.gridVertices n z ∧ (B.diagonal n z).2 ∈ B.gridVertices n z := by
  constructor <;> apply Finset.mem_image_of_mem <;> simp [cornerIndices]

private def gap (a b : ℤ) : ℤ := (b - a) * (b - a - 1)

private theorem gap_nonneg (a b : ℤ) : 0 ≤ gap a b := by
  by_cases h : b ≤ a
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem gap_eq_zero (a b : ℤ) : gap a b = 0 ↔ b = a ∨ b = a + 1 := by
  rw [gap, mul_eq_zero]
  omega

private theorem grid_power (w : ℤ × ℤ) :
    (B.gridDisk n z).power (B.latticePoint (meshStep n) w) =
      ((gap z.1 w.1 + gap z.2 w.2 : ℤ) : ℝ) * meshStep n ^ 2 := by
  rw [Disk.power, gridDisk, latticePoint]
  dsimp only
  rw [B.placement.dist_map, dist_sq_coordinates, Real.sq_sqrt (by positivity)]
  simp [x, y, gap]
  ring

theorem grid_power_nonneg (w : ℤ × ℤ) :
    0 ≤ (B.gridDisk n z).power (B.latticePoint (meshStep n) w) := by
  rw [grid_power]
  exact mul_nonneg (Int.cast_nonneg (add_nonneg (gap_nonneg ..) (gap_nonneg ..))) (sq_nonneg _)

theorem latticePoint_mem_gridCircle (w : ℤ × ℤ) :
    B.latticePoint (meshStep n) w ∈ (B.gridDisk n z).circle ↔ w ∈ cornerIndices z := by
  rw [← Disk.power_eq_zero_iff, grid_power, mul_eq_zero, or_iff_left (pow_ne_zero 2
    (meshStep_pos n).ne'), Int.cast_eq_zero, add_eq_zero_iff_of_nonneg (gap_nonneg ..)
    (gap_nonneg ..)]
  simp only [gap_eq_zero, cornerIndices, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton]

theorem gridVertices_on_circle : (B.gridVertices n z : Set Pt) ⊆ (B.gridDisk n z).circle := by
  intro p hp
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
  exact (B.latticePoint_mem_gridCircle n z w).mpr hw

theorem gridHull_subset_disk :
    convexHull ℝ (B.gridVertices n z : Set Pt) ⊆ (B.gridDisk n z).closedDisk :=
  convexHull_min ((B.gridVertices_on_circle n z).trans Metric.sphere_subset_closedBall)
    (convex_closedBall _ _)

end OrientedSquare

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) {n i : ℕ} {z : ℤ × ℤ}

theorem gridDisk_empty (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) :
    Disjoint (M.sites n : Set Pt) ((D.square i).gridDisk n z).openDisk := by
  refine Set.disjoint_left.mpr fun p hp ho => ?_
  obtain ⟨_, w, rfl⟩ := (M.mem_sites_in_patch (hd (Metric.ball_subset_closedBall ho))).mp hp
  exact ((D.square i).grid_power_nonneg n z w).not_gt ((Disk.power_neg_iff _ _).mpr ho)

theorem sites_inter_gridDisk (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) :
    (M.sites n : Set Pt) ∩ ((D.square i).gridDisk n z).closedDisk =
      ((D.square i).gridVertices n z : Set Pt) := by
  apply Set.Subset.antisymm
  · rintro p ⟨hp, hc⟩
    obtain ⟨_, w, rfl⟩ := (M.mem_sites_in_patch (hd hc)).mp hp
    have he := ((Disk.power_nonpos_iff _ _).mpr hc).antisymm
      ((D.square i).grid_power_nonneg n z w)
    exact Finset.mem_image_of_mem _ (((D.square i).latticePoint_mem_gridCircle n z w).mp
      ((Disk.power_eq_zero_iff _ _).mp he))
  · intro p hp
    have hc := Metric.sphere_subset_closedBall ((D.square i).gridVertices_on_circle n z hp)
    refine ⟨(M.mem_sites_in_patch (hd hc)).mpr ⟨hi, ?_⟩, hc⟩
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨w, rfl⟩

theorem gridDisk_boundarySites (hi : i ≤ n)
    (hd : ((D.square i).gridDisk n z).closedDisk ⊆ D.patch i) :
    ((D.square i).gridDisk n z).boundarySites (M.sites n) =
      ((D.square i).gridVertices n z : Set Pt) := by
  apply Set.Subset.antisymm
  · exact (inter_subset_inter_right _ Metric.sphere_subset_closedBall).trans
      (M.sites_inter_gridDisk hi hd).subset
  · exact subset_inter ((M.sites_inter_gridDisk hi hd).symm.subset.trans inter_subset_left)
      ((D.square i).gridVertices_on_circle n z)

end FiniteMesh

end DelaunayChains.MeshLimit
