module

public import DelaunayStretch.LowerBound.SampleOrder
public import DelaunayStretch.LowerBound.ExteriorExcursions
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set Ladder Side

variable {R : ODERootData} {n m : ℕ} {i j : ℤ} {k : Fin 6} {p : Pt}

def hexLattice (i j : ℤ) : Pt :=
  (i : ℝ) • !₂[3 / 2, √3 / 2] + (j : ℝ) • !₂[0, √3]

def hexOffset (k : Fin 6) : Pt := !₂[cos (k.val * π / 3), sin (k.val * π / 3)]

def hexCenter (R : ODERootData) (m : ℕ) (i j : ℤ) : Pt :=
  (rootDisk R).center + (m : ℝ)⁻¹ • hexLattice i j

def hexVertex (R : ODERootData) (m : ℕ) (i j : ℤ) (k : Fin 6) : Pt :=
  hexCenter R m i j + (m : ℝ)⁻¹ • hexOffset k

theorem hexVertex_eq (R : ODERootData) (m : ℕ) (i j : ℤ) (k : Fin 6) :
    hexVertex R m i j k = (rootDisk R).center + (m : ℝ)⁻¹ • (hexLattice i j + hexOffset k) := by
  rw [hexVertex, hexCenter, add_assoc, smul_add]

theorem norm_hexOffset (k : Fin 6) : ‖hexOffset k‖ = 1 := by
  simpa only [railNormal, sideSign, one_mul, hexOffset] using
    norm_railNormal upper (k.val * π / 3)

theorem dist_hexVertex_hexCenter (R : ODERootData) (m : ℕ) (i j : ℤ) (k : Fin 6) :
    dist (hexVertex R m i j k) (hexCenter R m i j) = 1 / (m : ℝ) := by
  rw [hexVertex, dist_self_add_left, norm_smul, norm_hexOffset, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), one_div]

theorem x_hexVertex (R : ODERootData) (m : ℕ) (i j : ℤ) (k : Fin 6) :
    x (hexVertex R m i j k) = (3 * (i : ℝ) / 2 + cos (k.val * π / 3)) / m := by
  simp [hexVertex_eq, hexLattice, hexOffset, rootDisk, x]
  ring

theorem y_hexVertex (R : ODERootData) (m : ℕ) (i j : ℤ) (k : Fin 6) :
    y (hexVertex R m i j k) + R.y₀ =
      (((i : ℝ) / 2 + j) * √3 + sin (k.val * π / 3)) / m := by
  simp [hexVertex_eq, hexLattice, hexOffset, rootDisk, y]
  ring

def hexBox (R : ODERootData) : Set Pt :=
  {p | x p ∈ Icc (-10 : ℝ) 10 ∧ y p + R.y₀ ∈ Icc (-10 : ℝ) 10}

theorem closedBall_subset_hexBox (hp : p ∈ pathBox R) : Metric.closedBall p 2 ⊆ hexBox R := by
  intro q hq
  obtain ⟨⟨hxl, hxu⟩, hyl, hyu⟩ := hp
  obtain ⟨h₁, h₂⟩ := abs_le.mp ((abs_x_sub_le_dist q p).trans (Metric.mem_closedBall.mp hq))
  obtain ⟨h₃, h₄⟩ := abs_le.mp ((abs_y_sub_le_dist q p).trans (Metric.mem_closedBall.mp hq))
  exact ⟨⟨by linarith only [hxl, h₁], by linarith only [hxu, h₂]⟩,
    by linarith only [hyl, h₃], by linarith only [hyu, h₄]⟩

theorem pathBox_subset_interior_hexBox (R : ODERootData) : pathBox R ⊆ interior (hexBox R) :=
  fun _ hp => interior_mono (closedBall_subset_hexBox hp)
    (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num)))

private theorem unscaled_center_bound (hm : 0 < m) {a t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (h : (a + t) / m ∈ Icc (-10 : ℝ) 10) : |a| ≤ 11 * (m : ℝ) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  exact abs_le.mpr ⟨by linarith only [(le_div_iff₀ hm').mp h.1, ht.2, hm₁],
    by linarith only [(div_le_iff₀ hm').mp h.2, ht.1, hm₁]⟩

theorem hexVertex_indices (hm : 0 < m) (hp : hexVertex R m i j k ∈ hexBox R) :
    |i| ≤ 8 * (m : ℤ) ∧ |j| ≤ 11 * (m : ℤ) := by
  obtain ⟨hx, hy⟩ := hp
  rw [x_hexVertex] at hx
  rw [y_hexVertex] at hy
  have h₁ := unscaled_center_bound hm (cos_mem_Icc _) hx
  have h₂ := unscaled_center_bound hm (sin_mem_Icc _) hy
  have hi : |(i : ℝ)| ≤ 8 * (m : ℝ) := by
    obtain ⟨hl, hu⟩ := abs_le.mp h₁
    apply abs_le.mpr
    constructor <;> linarith only [hl, hu, Nat.cast_nonneg (α := ℝ) m]
  have hij : |(i : ℝ) / 2 + j| ≤ 7 * (m : ℝ) := by
    have hs : (5 : ℝ) / 3 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)] at h₂
    have h := mul_le_mul_of_nonneg_left hs (abs_nonneg ((i : ℝ) / 2 + j))
    linarith only [h, h₂, Nat.cast_nonneg (α := ℝ) m]
  have hj : |(j : ℝ)| ≤ 11 * (m : ℝ) := by
    obtain ⟨hil, hiu⟩ := abs_le.mp hi
    obtain ⟨hl, hu⟩ := abs_le.mp hij
    exact abs_le.mpr ⟨by linarith only [hiu, hl], by linarith only [hil, hu]⟩
  exact_mod_cast And.intro hi hj

variable (C : LowerNumericCertificate R)

@[irreducible] def exteriorGrid (n m : ℕ) : Finset Pt := by
  classical
  let I := Finset.Icc (-(8 * (m : ℤ))) (8 * (m : ℤ))
  let J := Finset.Icc (-(11 * (m : ℤ))) (11 * (m : ℤ))
  let indices := I ×ˢ J ×ˢ (Finset.univ : Finset (Fin 6))
  exact (indices.image fun a => hexVertex R m a.1 a.2.1 a.2.2).filter
    fun p => p ∈ hexBox R \ (twoWingChain C n).diskUnion

theorem exteriorGrid_subset (n m : ℕ) :
    (exteriorGrid C n m : Set Pt) ⊆ hexBox R \ (twoWingChain C n).diskUnion := by
  classical
  intro p hp
  rw [Finset.mem_coe, exteriorGrid, Finset.mem_filter] at hp
  exact hp.2

theorem disjoint_diskUnion_exteriorGrid (n m : ℕ) :
    Disjoint (twoWingChain C n).diskUnion (exteriorGrid C n m : Set Pt) :=
  disjoint_left.mpr fun _ hp hq => (exteriorGrid_subset C n m hq).2 hp

theorem mem_exteriorGrid_iff (hm : 0 < m) :
    p ∈ exteriorGrid C n m ↔ p ∈ hexBox R ∧ p ∉ (twoWingChain C n).diskUnion ∧
      ∃ (i j : ℤ) (k : Fin 6), hexVertex R m i j k = p := by
  classical
  simp only [exteriorGrid, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc, Finset.mem_univ, and_true, mem_sdiff]
  constructor
  · rintro ⟨⟨⟨i, j, k⟩, _, he⟩, hp, hK⟩
    exact ⟨hp, hK, i, j, k, he⟩
  · rintro ⟨hp, hK, i, j, k, rfl⟩
    obtain ⟨hi, hj⟩ := hexVertex_indices hm hp
    exact ⟨⟨⟨i, j, k⟩, ⟨abs_le.mp hi, abs_le.mp hj⟩, rfl⟩, hp, hK⟩

theorem hexVertex_mem_exteriorGrid_iff (hm : 0 < m) :
    hexVertex R m i j k ∈ exteriorGrid C n m ↔
      hexVertex R m i j k ∈ hexBox R \ (twoWingChain C n).diskUnion := by
  rw [mem_exteriorGrid_iff C hm]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, i, j, k, rfl⟩⟩

def hexSites (n m : ℕ) : Finset Pt := railSamples C n m ∪ exteriorGrid C n m

theorem railSamples_subset_hexSites (n m : ℕ) : railSamples C n m ⊆ hexSites C n m :=
  Finset.subset_union_left

theorem exteriorGrid_subset_hexSites (n m : ℕ) : exteriorGrid C n m ⊆ hexSites C n m :=
  Finset.subset_union_right

theorem leftTerminal_mem_hexSites (n : ℕ) (hm : 0 < m) :
    leftTerminal R n ∈ hexSites C n m :=
  railSamples_subset_hexSites C n m (pos_tag_mem_railSamples C hm 0 upper)

theorem rightTerminal_mem_hexSites (n : ℕ) (hm : 0 < m) :
    rightTerminal R n ∈ hexSites C n m := by
  apply railSamples_subset_hexSites C n m
  simpa only [tag_last, twoWingChain_sink] using
    pos_tag_mem_railSamples C hm (n := n) (Fin.last _) upper

theorem hexSites_sdiff_diskUnion (n : ℕ) (hm : 0 < m) :
    (hexSites C n m : Set Pt) \ (twoWingChain C n).diskUnion = (exteriorGrid C n m : Set Pt) := by
  ext p
  rw [mem_sdiff, Finset.mem_coe, hexSites, Finset.mem_union, Finset.mem_coe]
  refine ⟨fun h => h.1.resolve_left fun hs => h.2 ?_,
    fun h => ⟨Or.inr h, (exteriorGrid_subset C n m h).2⟩⟩
  exact railCurve_subset_diskUnion C n (railSamples_subset_railCurve C hm hs)

theorem disjoint_openDisk_hexSites (hn : 0 < n) (hm : 0 < m)
    (a : Fin (wingCount R n + wingCount R n + 1)) :
    Disjoint ((twoWingChain C n).disk a).openDisk (hexSites C n m : Set Pt) := by
  rw [hexSites, Finset.coe_union]
  exact disjoint_openDisk_railSamples_union C hn hm (disjoint_diskUnion_exteriorGrid C n m) a

theorem boundarySites_hexSites (hn : 0 < n) (hm : 0 < m)
    (a : Fin (wingCount R n + wingCount R n + 1)) :
    ((twoWingChain C n).disk a).boundarySites (hexSites C n m) = (circleSamples C n m a : Set Pt) :=
  boundarySites_railSamples_union C hn hm (disjoint_diskUnion_exteriorGrid C n m) a

def hexWitness (R : ODERootData) (m : ℕ) : Pt :=
  (rootDisk R).center + !₂[1 / (m : ℝ), 2 * √3]

theorem x_hexWitness (R : ODERootData) (m : ℕ) : x (hexWitness R m) = 1 / (m : ℝ) :=
  zero_add _

theorem y_hexWitness (R : ODERootData) (m : ℕ) : y (hexWitness R m) + R.y₀ = 2 * √3 := by
  change -R.y₀ + 2 * √3 + R.y₀ = 2 * √3
  ring

theorem hexVertex_witness (R : ODERootData) (hm : 0 < m) :
    hexVertex R m 0 (2 * (m : ℤ)) 0 = hexWitness R m := by
  apply pt_ext
  · rw [x_hexVertex, x_hexWitness]
    simp
  · rw [← add_left_inj R.y₀, y_hexVertex, y_hexWitness, div_eq_iff (Nat.cast_pos.mpr hm).ne']
    simp
    ring

theorem hexWitness_mem_hexBox (R : ODERootData) (hm : 0 < m) : hexWitness R m ∈ hexBox R := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  have hs : √3 ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  constructor
  · rw [x_hexWitness]
    exact ⟨(by norm_num : (-10 : ℝ) ≤ 0).trans (by positivity),
      (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by linarith only [hm₁])⟩
  · rw [y_hexWitness]
    exact ⟨by linarith only [sqrt_nonneg 3], by linarith only [hs]⟩

theorem hexWitness_notMem_diskUnion (hn : 0 < n) (m : ℕ) :
    hexWitness R m ∉ (twoWingChain C n).diskUnion := by
  intro h
  have hy := (diskUnion_coordinate_bounds C hn h).2.2
  rw [y_hexWitness] at hy
  have hs : 1 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  linarith only [hy, hs]

theorem hexWitness_mem_exteriorGrid (hn : 0 < n) (hm : 0 < m) :
    hexWitness R m ∈ exteriorGrid C n m :=
  (mem_exteriorGrid_iff C hm).mpr ⟨hexWitness_mem_hexBox R hm, hexWitness_notMem_diskUnion C hn m,
    0, 2 * (m : ℤ), 0, hexVertex_witness R hm⟩

theorem hexWitness_mem_hexSites (hn : 0 < n) (hm : 0 < m) :
    hexWitness R m ∈ hexSites C n m :=
  exteriorGrid_subset_hexSites C n m (hexWitness_mem_exteriorGrid C hn hm)

theorem exists_rootTriangle (n : ℕ) (hm : 2 ≤ m) :
    ∃ T : Triangle, T.vertices ⊆ hexSites C n m ∧ T.circumdisk = rootDisk R := by
  have hm' : 0 < m := by omega
  let a := rootIndex (wingCount R n)
  have hc : 3 ≤ (circleSamples C n m a).card :=
    (Nat.succ_le_succ hm).trans (card_circleSamples_ge C hm' a)
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hc
  have ho := circleSamples_subset_circle C hm' a
  rw [show (twoWingChain C n).disk a = rootDisk R from disk_root C n] at ho
  exact ⟨⟨s, hcard, rootDisk R, fun _ hp => ho (hs hp)⟩,
    fun _ hp => railSamples_subset_hexSites C n m (circleSamples_subset_railSamples C m a (hs hp)),
    rfl⟩

theorem hexSites_noncollinear (n : ℕ) (hm : 2 ≤ m) :
    ¬Collinear ℝ (hexSites C n m : Set Pt) := by
  obtain ⟨T, hT, _⟩ := exists_rootTriangle C n hm
  exact fun h => T.noncollinear (h.subset hT)

theorem hexSites_not_cospherical (hn : 0 < n) (hm : 2 ≤ m) :
    ¬EuclideanGeometry.Cospherical (hexSites C n m : Set Pt) := by
  rintro ⟨o, r, hr⟩
  have hm' : 0 < m := by omega
  have hrpos : 0 < r := by
    have hd := dist_triangle_right (leftTerminal R n) (rightTerminal R n) o
    rw [hr _ (leftTerminal_mem_hexSites C n hm'), hr _ (rightTerminal_mem_hexSites C n hm')] at hd
    linarith only [hd, dist_terminals_gt C n]
  let O : Disk := ⟨o, r, hrpos⟩
  have hall : (hexSites C n m : Set Pt) ⊆ O.circle := fun p hp => hr p hp
  obtain ⟨T, hT, hroot⟩ := exists_rootTriangle C n hm
  have he : T.circumdisk = O := T.circumdisk_eq_of_vertices_subset_circle fun _ hp => hall (hT hp)
  rw [← he, hroot] at hall
  have hK := (twoWingChain C n).closedDisk_subset_diskUnion (rootIndex _)
  rw [disk_root] at hK
  exact hexWitness_notMem_diskUnion C hn m
    (hK (Metric.sphere_subset_closedBall (hall (hexWitness_mem_hexSites C hn hm'))))

end DelaunayStretch.LowerBound.TwoWingChain
