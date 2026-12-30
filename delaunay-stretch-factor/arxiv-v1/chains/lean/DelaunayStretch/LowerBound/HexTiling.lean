module

public import DelaunayStretch.LowerBound.HexBisectors
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set
open scoped Function InnerProductSpace

variable {R : ODERootData} {m : ℕ} {i j a b : ℤ} {p : Pt}

def hexTile (R : ODERootData) (m : ℕ) (i j : ℤ) : Set Pt :=
  convexHull ℝ (range (hexVertex R m i j))

theorem hexVertex_mem_hexTile (R : ODERootData) (m : ℕ) (i j : ℤ) (k : Fin 6) :
    hexVertex R m i j k ∈ hexTile R m i j :=
  subset_convexHull ℝ _ (mem_range_self k)

theorem hexTile_eq_image (R : ODERootData) (m : ℕ) (i j : ℤ) :
    hexTile R m i j =
      (fun q => hexCenter R m i j + (m : ℝ)⁻¹ • q) '' unitHexagon := by
  let f : Pt →ᵃ[ℝ] Pt :=
    AffineMap.const ℝ Pt (hexCenter R m i j) + (m : ℝ)⁻¹ • AffineMap.id ℝ Pt
  change convexHull ℝ (range (f ∘ hexOffset)) = f '' convexHull ℝ (range hexOffset)
  rw [range_comp, AffineMap.image_convexHull]

theorem mem_hexTile_iff_unitHexagon (hm : 0 < m) :
    p ∈ hexTile R m i j ↔ (m : ℝ) • (p - hexCenter R m i j) ∈ unitHexagon := by
  rw [hexTile_eq_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [add_sub_cancel_left, smul_inv_smul₀ (Nat.cast_pos.mpr hm).ne']
  · intro hp
    refine ⟨_, hp, ?_⟩
    simp only [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0), add_sub_cancel]

theorem hexTile_subset_closedBall (R : ODERootData) (m : ℕ) (i j : ℤ) :
    hexTile R m i j ⊆ Metric.closedBall (hexCenter R m i j) (1 / (m : ℝ)) := by
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro _ ⟨k, rfl⟩
  exact Metric.mem_closedBall.mpr (dist_hexVertex_hexCenter R m i j k).le

theorem dist_smul_sub_hexCenter_hexLattice (hm : 0 < m) (p : Pt) (i j a b : ℤ) :
    dist ((m : ℝ) • (p - hexCenter R m i j)) (hexLattice a b) =
      (m : ℝ) * dist p (hexCenter R m (i + a) (j + b)) := by
  rw [hexCenter_add, dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub,
    ← norm_smul_of_nonneg (Nat.cast_nonneg m), smul_sub (m : ℝ) (p - _),
    smul_inv_smul₀ (Nat.cast_pos.mpr hm).ne']

private theorem compare_hexCenter_add (hm : 0 < m) (p : Pt) (i j a b : ℤ) :
    dist p (hexCenter R m i j) ≤ dist p (hexCenter R m (i + a) (j + b)) ↔
      ‖(m : ℝ) • (p - hexCenter R m i j)‖ ≤
        dist ((m : ℝ) • (p - hexCenter R m i j)) (hexLattice a b) := by
  rw [dist_smul_sub_hexCenter_hexLattice hm, norm_smul_of_nonneg (Nat.cast_nonneg m),
    ← dist_eq_norm, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm)]

theorem mem_hexTile_iff_nearest (hm : 0 < m) :
    p ∈ hexTile R m i j ↔
      ∀ a b : ℤ, dist p (hexCenter R m i j) ≤ dist p (hexCenter R m a b) := by
  rw [mem_hexTile_iff_unitHexagon hm, mem_unitHexagon_iff_nearest]
  simp only [← compare_hexCenter_add hm]
  exact ⟨fun h a b => by simpa only [add_sub_cancel] using h (a - i) (b - j),
    fun h a b => h _ _⟩

theorem isClosedEmbedding_hexCenter (R : ODERootData) (hm : 0 < m) :
    Topology.IsClosedEmbedding (fun z : ℤ × ℤ => hexCenter R m z.1 z.2) := by
  apply Metric.isClosedEmbedding_of_pairwise_le_dist (by positivity : 0 < √3 / (m : ℝ))
  exact fun _ _ hne => sqrt_three_div_le_dist_hexCenter R hm hne

theorem exists_nearest_hexCenter (R : ODERootData) (hm : 0 < m) (p : Pt) :
    ∃ i j : ℤ, ∀ a b : ℤ, dist p (hexCenter R m i j) ≤ dist p (hexCenter R m a b) := by
  have hc := (isClosedEmbedding_hexCenter R hm).isClosed_range
  obtain ⟨_, ⟨⟨i, j⟩, rfl⟩, he⟩ := hc.exists_infDist_eq_dist (range_nonempty _) p
  exact ⟨i, j, fun a b => he.ge.trans (Metric.infDist_le_dist_of_mem (mem_range_self (a, b)))⟩

theorem exists_mem_hexTile (R : ODERootData) (hm : 0 < m) (p : Pt) :
    ∃ i j : ℤ, p ∈ hexTile R m i j := by
  obtain ⟨i, j, h⟩ := exists_nearest_hexCenter R hm p
  exact ⟨i, j, (mem_hexTile_iff_nearest hm).mpr h⟩

theorem ne_add_hexNeighbor (i j : ℤ) {z : ℤ × ℤ} (hz : z ∈ hexNeighborOffsets) :
    (i, j) ≠ (i + z.1, j + z.2) := by
  rw [Ne, Prod.mk.injEq, left_eq_add, left_eq_add, ← hexForm_eq_zero_iff,
    (hexForm_eq_one_iff _ _).mpr hz]
  exact one_ne_zero

theorem mem_hexTile_iff_dist_eq (hm : 0 < m) (hp : p ∈ hexTile R m i j) :
    p ∈ hexTile R m a b ↔ dist p (hexCenter R m a b) = dist p (hexCenter R m i j) := by
  have h := (mem_hexTile_iff_nearest hm).mp hp
  rw [mem_hexTile_iff_nearest hm]
  exact ⟨fun h' => (h' i j).antisymm (h a b), fun he c d => he.trans_le (h c d)⟩

theorem hexNeighbor_of_mem_hexTiles (hm : 0 < m) (hne : (i, j) ≠ (a, b))
    (hi : p ∈ hexTile R m i j) (ha : p ∈ hexTile R m a b) :
    (a - i, b - j) ∈ hexNeighborOffsets := by
  have h := (dist_triangle_left (hexCenter R m a b) (hexCenter R m i j) p).trans
    (add_le_add (Metric.mem_closedBall.mp (hexTile_subset_closedBall R m a b ha))
      (Metric.mem_closedBall.mp (hexTile_subset_closedBall R m i j hi)))
  rw [← add_div, one_add_one_eq_two, dist_hexCenter_le_two_div_iff R hm] at h
  exact h.resolve_left hne.symm

end DelaunayStretch.LowerBound.TwoWingChain
