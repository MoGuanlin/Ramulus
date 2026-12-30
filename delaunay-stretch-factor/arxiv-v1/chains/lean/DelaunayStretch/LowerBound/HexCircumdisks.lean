module

public import DelaunayStretch.LowerBound.HexTiling
public import DelaunayStretch.LowerBound.CellAvoidance
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set ParabolicLift
open scoped InnerProductSpace

variable {R : ODERootData} {n m : ℕ} {i j a b : ℤ} {k : Fin 6} {p : Pt}

theorem inner_hexOffset (k l : Fin 6) :
    ⟪hexOffset k, hexOffset l⟫_ℝ = cos (k.val * π / 3 - l.val * π / 3) := by
  simpa only [railNormal, sideSign, one_mul, hexOffset] using
    inner_railNormal Side.upper (l.val * π / 3) (k.val * π / 3)

theorem hexOffset_injective : Function.Injective hexOffset := by
  intro k l he
  have hb (t : Fin 6) : t.val * π / 3 ∈ Ico (0 : ℝ) (2 * π) := by
    have ht : (t.val : ℝ) < 6 := by exact_mod_cast t.isLt
    exact ⟨by positivity, by linarith only [mul_lt_mul_of_pos_right ht pi_pos]⟩
  have hc := (inner_hexOffset k l).symm
  rw [he, real_inner_self_eq_norm_sq, norm_hexOffset, one_pow,
    cos_eq_one_iff_of_lt_of_lt (by linarith only [(hb k).1, (hb l).2])
      (by linarith only [(hb k).2, (hb l).1]),
    sub_eq_zero, div_left_inj₀ (by norm_num : (3 : ℝ) ≠ 0), mul_left_inj' pi_pos.ne',
    Nat.cast_inj] at hc
  exact Fin.ext hc

theorem hexVertex_injective (R : ODERootData) (hm : 0 < m) (i j : ℤ) :
    Function.Injective (hexVertex R m i j) :=
  (add_right_injective (hexCenter R m i j)).comp
    ((smul_right_injective Pt (inv_ne_zero (Nat.cast_pos.mpr hm).ne')).comp hexOffset_injective)

theorem ncard_range_hexVertex (R : ODERootData) (hm : 0 < m) (i j : ℤ) :
    (range (hexVertex R m i j)).ncard = 6 := by
  rw [ncard_range_of_injective (hexVertex_injective R hm i j), Nat.card_fin]

theorem mem_range_hexVertex_iff (hm : 0 < m) :
    p ∈ range (hexVertex R m i j) ↔
      (m : ℝ) • (p - hexCenter R m i j) ∈ range hexOffset := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  constructor
  · rintro ⟨k, rfl⟩
    rw [hexVertex, add_sub_cancel_left, smul_inv_smul₀ hm']
    exact mem_range_self k
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hexVertex, hk, inv_smul_smul₀ hm', add_sub_cancel]⟩

theorem dist_eq_one_div_iff_of_mem_hexTile (hm : 0 < m) (hp : p ∈ hexTile R m i j) :
    dist p (hexCenter R m i j) = 1 / (m : ℝ) ↔ p ∈ range (hexVertex R m i j) := by
  rw [mem_range_hexVertex_iff hm, ← norm_eq_one_iff_of_mem_unitHexagon
    ((mem_hexTile_iff_unitHexagon hm).mp hp), norm_smul_of_nonneg (Nat.cast_nonneg m),
    ← dist_eq_norm, eq_div_iff (Nat.cast_pos.mpr hm).ne', mul_comm]

theorem one_div_le_dist_hexVertex_hexCenter (R : ODERootData) (hm : 0 < m)
    (i j : ℤ) (k : Fin 6) (a b : ℤ) :
    1 / (m : ℝ) ≤ dist (hexVertex R m i j k) (hexCenter R m a b) := by
  rw [← dist_hexVertex_hexCenter R m i j k]
  exact (mem_hexTile_iff_nearest hm).mp (hexVertex_mem_hexTile R m i j k) a b

theorem dist_hexVertex_hexCenter_eq_one_div_iff (hm : 0 < m) :
    dist (hexVertex R m i j k) (hexCenter R m a b) = 1 / (m : ℝ) ↔
      hexVertex R m i j k ∈ range (hexVertex R m a b) := by
  constructor
  · intro he
    have ht := (mem_hexTile_iff_dist_eq hm (hexVertex_mem_hexTile R m i j k)
      (a := a) (b := b)).mpr (he.trans (dist_hexVertex_hexCenter R m i j k).symm)
    exact (dist_eq_one_div_iff_of_mem_hexTile hm ht).mp he
  · rintro ⟨l, hl⟩
    rw [← hl, dist_hexVertex_hexCenter]

theorem hexVertex_mem_hexTile_iff (hm : 0 < m) :
    hexVertex R m i j k ∈ hexTile R m a b ↔
      hexVertex R m i j k ∈ range (hexVertex R m a b) := by
  rw [mem_hexTile_iff_dist_eq hm (hexVertex_mem_hexTile R m i j k),
    dist_hexVertex_hexCenter R m i j k, dist_hexVertex_hexCenter_eq_one_div_iff hm]

def hexCircumdisk (R : ODERootData) (hm : 0 < m) (i j : ℤ) : Disk :=
  ⟨hexCenter R m i j, 1 / (m : ℝ), by positivity⟩

theorem hexVertex_mem_circle (R : ODERootData) (hm : 0 < m) (i j : ℤ) (k : Fin 6) :
    hexVertex R m i j k ∈ (hexCircumdisk R hm i j).circle :=
  dist_hexVertex_hexCenter R m i j k

theorem hexCircumdisk_subset_closedBall (hm : 0 < m) (hp : p ∈ hexTile R m i j) :
    (hexCircumdisk R hm i j).closedDisk ⊆ Metric.closedBall p (2 / (m : ℝ)) := by
  apply Metric.closedBall_subset_closedBall'
  change 1 / (m : ℝ) + dist (hexCenter R m i j) p ≤ _
  rw [dist_comm, ← (one_add_one_eq_two : (1 : ℝ) + 1 = 2), add_div]
  exact add_le_add_right (Metric.mem_closedBall.mp (hexTile_subset_closedBall R m i j hp)) _

variable (C : LowerNumericCertificate R)

theorem disjoint_openDisk_exteriorGrid (n : ℕ) (hm : 0 < m) (i j : ℤ) :
    Disjoint (hexCircumdisk R hm i j).openDisk (exteriorGrid C n m : Set Pt) := by
  apply disjoint_left.mpr
  intro p hp hg
  obtain ⟨_, _, a, b, k, rfl⟩ := (mem_exteriorGrid_iff C hm).mp hg
  exact (one_div_le_dist_hexVertex_hexCenter R hm a b k i j).not_gt hp

theorem boundarySites_hexCircumdisk_exteriorGrid (n : ℕ) (hm : 0 < m) (i j : ℤ) :
    (hexCircumdisk R hm i j).boundarySites (exteriorGrid C n m) =
      range (hexVertex R m i j) ∩ (hexBox R \ (twoWingChain C n).diskUnion) := by
  ext p
  constructor
  · rintro ⟨hg, hc⟩
    obtain ⟨hb, hK, a, b, k, rfl⟩ := (mem_exteriorGrid_iff C hm).mp hg
    exact ⟨(dist_hexVertex_hexCenter_eq_one_div_iff hm).mp hc, hb, hK⟩
  · rintro ⟨⟨k, rfl⟩, hg⟩
    exact ⟨(hexVertex_mem_exteriorGrid_iff C hm).mpr hg, hexVertex_mem_circle R hm i j k⟩

def IsIntactHexTile (n : ℕ) (hm : 0 < m) (i j : ℤ) : Prop :=
  (hexCircumdisk R hm i j).closedDisk ⊆ hexBox R \ (twoWingChain C n).diskUnion

namespace IsIntactHexTile

variable {C} {hm : 0 < m}

theorem of_closedBall_subset (hp : p ∈ hexTile R m i j)
    (hb : Metric.closedBall p (2 / (m : ℝ)) ⊆ hexBox R \ (twoWingChain C n).diskUnion) :
    IsIntactHexTile C n hm i j :=
  (hexCircumdisk_subset_closedBall hm hp).trans hb

theorem mem_exteriorGrid (h : IsIntactHexTile C n hm i j)
    (hp : p ∈ (hexCircumdisk R hm i j).closedDisk) (hs : p ∈ hexSites C n m) :
    p ∈ exteriorGrid C n m := by
  rw [← Finset.mem_coe, ← hexSites_sdiff_diskUnion C n hm]
  exact ⟨hs, (h hp).2⟩

theorem disjoint_openDisk (h : IsIntactHexTile C n hm i j) :
    Disjoint (hexCircumdisk R hm i j).openDisk (hexSites C n m : Set Pt) :=
  disjoint_left.mpr fun _ hp hs =>
    disjoint_left.mp (disjoint_openDisk_exteriorGrid C n hm i j) hp
      (h.mem_exteriorGrid (Metric.ball_subset_closedBall hp) hs)

theorem boundarySites (h : IsIntactHexTile C n hm i j) :
    (hexCircumdisk R hm i j).boundarySites (hexSites C n m) = range (hexVertex R m i j) := by
  calc
    (hexCircumdisk R hm i j).boundarySites (hexSites C n m) =
        (hexCircumdisk R hm i j).boundarySites (exteriorGrid C n m) :=
      Subset.antisymm
        (fun _ hp => ⟨h.mem_exteriorGrid (Metric.sphere_subset_closedBall hp.2) hp.1, hp.2⟩)
        (fun _ hp => ⟨exteriorGrid_subset_hexSites C n m hp.1, hp.2⟩)
    _ = _ := by
      rw [boundarySites_hexCircumdisk_exteriorGrid C n hm]
      exact inter_eq_self_of_subset_left (range_subset_iff.mpr fun k =>
        h (Metric.sphere_subset_closedBall (hexVertex_mem_circle R hm i j k)))

theorem ncard_boundarySites (h : IsIntactHexTile C n hm i j) :
    ((hexCircumdisk R hm i j).boundarySites (hexSites C n m)).ncard = 6 := by
  rw [h.boundarySites, ncard_range_hexVertex R hm]

theorem mem_facetDisks (h : IsIntactHexTile C n hm i j) :
    hexCircumdisk R hm i j ∈ facetDisks (hexSites C n m) :=
  ParabolicLift.mem_facetDisks.mpr ⟨h.disjoint_openDisk, by rw [h.ncard_boundarySites]; decide⟩

theorem face (h : IsIntactHexTile C n hm i j) :
    (hexCircumdisk R hm i j).face (hexSites C n m) = hexTile R m i j := by
  rw [Disk.face, h.boundarySites, hexTile]

end IsIntactHexTile

end DelaunayStretch.LowerBound.TwoWingChain
