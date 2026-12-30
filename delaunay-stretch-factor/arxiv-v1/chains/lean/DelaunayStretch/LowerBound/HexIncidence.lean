module

public import DelaunayStretch.LowerBound.HexCircumdisks
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import DelaunayStretch.LowerBound.PolygonNeighbors
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Real Set
open scoped Fin.CommRing EuclideanGeometry

variable {R : ODERootData} {m : ℕ} {i j a b : ℤ} {k l : Fin 6} {p q r : Pt}

def hexStep : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

theorem hexStep_mem (k : Fin 6) : hexStep k ∈ hexNeighborOffsets := by
  revert k
  decide

theorem mem_hexNeighborOffsets_iff {z : ℤ × ℤ} :
    z ∈ hexNeighborOffsets ↔ ∃ k, hexStep k = z := by
  have h : ∀ w ∈ hexNeighborOffsets, ∃ k, hexStep k = w := by decide
  exact ⟨h z, by rintro ⟨k, rfl⟩; exact hexStep_mem k⟩

theorem hexLattice_hexStep (k : Fin 6) :
    hexLattice (hexStep k).1 (hexStep k).2 = hexOffset k + hexOffset (k + 1) := by
  fin_cases k <;> apply pt_ext <;>
    norm_num [hexStep, hexLattice, hexOffset_zero, hexOffset_one,
      hexOffset_two, hexOffset_three, hexOffset_four, hexOffset_five, x, y] <;> ring

theorem hexOffset_prev_add_next (k : Fin 6) :
    hexOffset (k - 1) + hexOffset (k + 1) = hexOffset k := by
  fin_cases k <;> apply pt_ext <;>
    norm_num [hexOffset_zero, hexOffset_one, hexOffset_two, hexOffset_three,
      hexOffset_four, hexOffset_five, show hexOffset (-1) = _ from hexOffset_five, x, y]

def hexAcross (R : ODERootData) (m : ℕ) (i j : ℤ) (k : Fin 6) : Pt :=
  hexCenter R m (i + (hexStep k).1) (j + (hexStep k).2)

theorem hexAcross_eq (R : ODERootData) (m : ℕ) (i j : ℤ) (k : Fin 6) :
    hexAcross R m i j k =
      hexVertex R m i j k + hexVertex R m i j (k + 1) - hexCenter R m i j := by
  rw [hexAcross, hexCenter_add, hexLattice_hexStep, smul_add, hexVertex, hexVertex]
  abel

theorem hexCenter_ne_hexAcross (R : ODERootData) (hm : 0 < m) (i j : ℤ) (k : Fin 6) :
    hexCenter R m i j ≠ hexAcross R m i j k := by
  rw [hexAcross, Ne, hexCenter_eq_iff R hm, ← Prod.mk.injEq]
  exact ne_add_hexNeighbor i j (hexStep_mem k)

theorem hexVertex_mem_circle_across_iff (hm : 0 < m) :
    hexVertex R m i j l ∈
      (hexCircumdisk R hm (i + (hexStep k).1) (j + (hexStep k).2)).circle ↔
        l = k ∨ l = k + 1 := by
  let O := hexCircumdisk R hm i j
  let B := hexCircumdisk R hm (i + (hexStep k).1) (j + (hexStep k).2)
  have hne : O ≠ B := fun h => hexCenter_ne_hexAcross R hm i j k (congrArg Disk.center h)
  have h₀ : hexVertex R m i j k ∈ B.circle := by
    change dist _ (hexAcross R m i j k) = 1 / (m : ℝ)
    rw [hexAcross_eq, add_sub_assoc, dist_self_add_right, ← dist_eq_norm,
      dist_hexVertex_hexCenter]
  have h₁ : hexVertex R m i j (k + 1) ∈ B.circle := by
    change dist _ (hexAcross R m i j k) = 1 / (m : ℝ)
    rw [hexAcross_eq, add_comm (hexVertex _ _ _ _ k), add_sub_assoc, dist_self_add_right,
      ← dist_eq_norm, dist_hexVertex_hexCenter]
  have hinj := hexVertex_injective R hm i j
  constructor
  · intro hl
    exact (Disk.eq_or_eq_of_mem_circles hne (hinj.ne (by simp : k ≠ k + 1))
      ⟨hexVertex_mem_circle R hm i j k, h₀⟩ ⟨hexVertex_mem_circle R hm i j (k + 1), h₁⟩
      ⟨hexVertex_mem_circle R hm i j l, hl⟩).imp (fun h => hinj h) (fun h => hinj h)
  · rintro (rfl | rfl)
    · exact h₀
    · exact h₁

theorem hexVertex_mem_hexTile_across_iff (hm : 0 < m) :
    hexVertex R m i j l ∈ hexTile R m (i + (hexStep k).1) (j + (hexStep k).2) ↔
      l = k ∨ l = k + 1 := by
  rw [hexVertex_mem_hexTile_iff hm, ← dist_hexVertex_hexCenter_eq_one_div_iff hm]
  exact hexVertex_mem_circle_across_iff hm

def nearestHexCenters (R : ODERootData) (m : ℕ) (p : Pt) : Set Pt :=
  {c | (∃ i j, hexCenter R m i j = c) ∧ ∀ a b, dist p c ≤ dist p (hexCenter R m a b)}

theorem hexCenter_mem_nearestHexCenters_iff (hm : 0 < m) :
    hexCenter R m i j ∈ nearestHexCenters R m p ↔ p ∈ hexTile R m i j := by
  rw [nearestHexCenters, mem_ofPred_eq, and_iff_right ⟨i, j, rfl⟩, mem_hexTile_iff_nearest hm]

theorem nearestHexCenters_hexVertex (R : ODERootData) (hm : 0 < m) (i j : ℤ) (k : Fin 6) :
    nearestHexCenters R m (hexVertex R m i j k) =
      {hexCenter R m i j, hexAcross R m i j k, hexAcross R m i j (k - 1)} := by
  have hp := hexVertex_mem_hexTile R m i j k
  refine Subset.antisymm ?_ (insert_subset ((hexCenter_mem_nearestHexCenters_iff hm).mpr hp)
    (insert_subset ?_ (singleton_subset_iff.mpr ?_)))
  · rintro _ ⟨⟨a, b, rfl⟩, h⟩
    have ha := (mem_hexTile_iff_nearest hm).mpr h
    by_cases he : (i, j) = (a, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inl rfl
    obtain ⟨t, ht⟩ := mem_hexNeighborOffsets_iff.mp (hexNeighbor_of_mem_hexTiles hm he hp ha)
    have ea : a = i + (hexStep t).1 := by rw [ht, add_sub_cancel]
    have eb : b = j + (hexStep t).2 := by rw [ht, add_sub_cancel]
    subst a b
    rcases (hexVertex_mem_hexTile_across_iff hm).mp ha with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · rw [add_sub_cancel_right]
      exact Or.inr (Or.inr rfl)
  · rw [hexAcross, hexCenter_mem_nearestHexCenters_iff hm, hexVertex_mem_hexTile_across_iff hm]
    exact Or.inl rfl
  · rw [hexAcross, hexCenter_mem_nearestHexCenters_iff hm, hexVertex_mem_hexTile_across_iff hm]
    exact Or.inr (sub_add_cancel k 1).symm

theorem dist_nearestHexCenters (hm : 0 < m) {c d : Pt}
    (hc : c ∈ nearestHexCenters R m p) (hd : d ∈ nearestHexCenters R m p) (hne : c ≠ d) :
    dist c d = √3 / m := by
  obtain ⟨⟨i, j, rfl⟩, hi⟩ := hc
  obtain ⟨⟨a, b, rfl⟩, ha⟩ := hd
  apply (dist_hexCenter_eq_sqrt_three_div_iff R hm i j a b).mpr
  refine hexNeighbor_of_mem_hexTiles hm ?_ ((mem_hexTile_iff_nearest hm).mpr ha)
    ((mem_hexTile_iff_nearest hm).mpr hi)
  rintro he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact hne rfl

theorem isExposed_hexTile_side (R : ODERootData) (hm : 0 < m) (i j : ℤ) (k : Fin 6) :
    IsExposed ℝ (hexTile R m i j)
      (segment ℝ (hexVertex R m i j k) (hexVertex R m i j (k + 1))) := by
  let v := hexVertex R m i j
  let O := hexCircumdisk R hm i j
  let B := hexCircumdisk R hm (i + (hexStep k).1) (j + (hexStep k).2)
  have hf (l : Fin 6) : O.powerDiff B (v l) = -B.power (v l) := by
    rw [Disk.powerDiff_apply, (O.power_eq_zero_iff _).mpr (hexVertex_mem_circle R hm i j l),
      zero_sub]
  have hz (l : Fin 6) : O.powerDiff B (v l) = 0 ↔ l = k ∨ l = k + 1 := by
    rw [hf, neg_eq_zero, Disk.power_eq_zero_iff]
    exact hexVertex_mem_circle_across_iff hm
  have hcut : range v ∩ {p | O.powerDiff B p = 0} = {v k, v (k + 1)} := by
    refine Subset.antisymm ?_ (insert_subset ⟨mem_range_self k, (hz k).mpr (Or.inl rfl)⟩
      (singleton_subset_iff.mpr ⟨mem_range_self _, (hz _).mpr (Or.inr rfl)⟩))
    rintro _ ⟨⟨l, rfl⟩, hl⟩
    exact ((hz l).mp hl).imp (congrArg v) (congrArg v)
  change IsExposed ℝ (convexHull ℝ (range v)) (segment ℝ (v k) (v (k + 1)))
  rw [← convexHull_pair, ← hcut]
  apply Transfer.isExposed_convexHull_zero
  rintro _ ⟨l, rfl⟩
  rw [hf, neg_nonpos, ← not_lt, Disk.power_neg_iff]
  exact (one_div_le_dist_hexVertex_hexCenter R hm i j l _ _).not_gt

private theorem edge_iff_of_two {O : Disk} {S : Finset Pt} {u w : Pt}
    (hu : O.IsFaceEdge S p u) (hw : O.IsFaceEdge S p w) (hne : u ≠ w) :
    O.IsFaceEdge S p q ↔ q = u ∨ q = w := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> assumption⟩
  rw [Disk.isFaceEdge_iff_clockwiseNext] at hu hw h
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · exact (hne (hu.unique hw)).elim
  · exact h.imp (fun e => e.unique hu) (fun e => e.unique_left hw)
  · exact h.symm.imp (fun e => e.unique_left hu) (fun e => e.unique hw)
  · exact (hne (hu.unique_left hw)).elim

theorem hexTile_side_iff (hm : 0 < m) :
    hexVertex R m i j k ≠ q ∧ IsExposed ℝ (hexTile R m i j)
        (segment ℝ (hexVertex R m i j k) q) ↔
      q = hexVertex R m i j (k - 1) ∨ q = hexVertex R m i j (k + 1) := by
  let O := hexCircumdisk R hm i j
  let S := (finite_range (hexVertex R m i j)).toFinset
  have hface : O.face S = hexTile R m i j := by
    rw [Disk.face, Disk.boundarySites, show (S : Set Pt) = _ from
      (finite_range (hexVertex R m i j)).coe_toFinset,
      inter_eq_self_of_subset_left (range_subset_iff.mpr (hexVertex_mem_circle R hm i j))]
    rfl
  have he (l : Fin 6) : O.IsFaceEdge S (hexVertex R m i j l) (hexVertex R m i j (l + 1)) :=
    ⟨(hexVertex_injective R hm i j).ne (by simp), by
      rw [hface]; exact isExposed_hexTile_side R hm i j l⟩
  have hprev := (he (k - 1)).symm
  rw [sub_add_cancel] at hprev
  rw [← edge_iff_of_two hprev (he k)
    ((hexVertex_injective R hm i j).ne ((by decide : ∀ t : Fin 6, t - 1 ≠ t + 1) k)), ← hface]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.ne, h.exposed⟩⟩

theorem hexTile_side_iff_reflection (hm : 0 < m) (hp : p ∈ range (hexVertex R m i j)) :
    p ≠ q ∧ IsExposed ℝ (hexTile R m i j) (segment ℝ p q) ↔
      ∃ c ∈ nearestHexCenters R m p, c ≠ hexCenter R m i j ∧ q = p + (p - c) := by
  obtain ⟨k, rfl⟩ := hp
  have h (l : Fin 6) := (hexCenter_ne_hexAcross R hm i j l).symm
  rw [hexTile_side_iff hm, nearestHexCenters_hexVertex R hm]
  rw [exists_mem_insert, exists_mem_insert, exists_mem_singleton, ne_self_iff_false, false_and,
    false_or, and_iff_right (h k), and_iff_right (h (k - 1)), hexAcross_eq, hexAcross_eq,
    sub_add_cancel]
  simp only [hexVertex, ← hexOffset_prev_add_next k, smul_add]
  abel_nf

def IsHexSide (R : ODERootData) (m : ℕ) (p q : Pt) : Prop :=
  ∃ i j, p ≠ q ∧ IsExposed ℝ (hexTile R m i j) (segment ℝ p q)

theorem IsHexSide.symm (h : IsHexSide R m p q) : IsHexSide R m q p := by
  obtain ⟨i, j, hne, he⟩ := h
  exact ⟨i, j, hne.symm, by rw [segment_symm]; exact he⟩

theorem IsHexSide.exists_hexVertex (h : IsHexSide R m p q) :
    ∃ i j k, hexVertex R m i j k = p := by
  obtain ⟨i, j, _, he⟩ := h
  have hp : p ∈ (segment ℝ p q).extremePoints ℝ := by
    rw [Transfer.extremePoints_segment]
    exact Or.inl rfl
  rw [he.isExtreme.extremePoints_eq] at hp
  exact ⟨i, j, extremePoints_convexHull_subset hp.2⟩

theorem hexSideEndpoints_hexVertex (R : ODERootData) (hm : 0 < m) (i j : ℤ) (k : Fin 6) :
    let v := hexVertex R m i j k
    {q | IsHexSide R m v q} = (fun c => v + (v - c)) '' nearestHexCenters R m v := by
  intro v
  apply Subset.antisymm
  · rintro q ⟨a, b, hne, he⟩
    have hv := (hexVertex_mem_hexTile_iff hm).mp (he.subset (left_mem_segment ℝ v q))
    obtain ⟨c, hc, _, eq⟩ := (hexTile_side_iff_reflection hm hv).mp ⟨hne, he⟩
    exact ⟨c, hc, eq.symm⟩
  · rintro _ ⟨c, hc, rfl⟩
    suffices ∃ a b, v ∈ hexTile R m a b ∧ c ≠ hexCenter R m a b by
      obtain ⟨a, b, hv, hne⟩ := this
      exact ⟨a, b, (hexTile_side_iff_reflection hm ((hexVertex_mem_hexTile_iff hm).mp hv)).mpr
        ⟨c, hc, hne, rfl⟩⟩
    by_cases h : c = hexCenter R m i j
    · subst c
      exact ⟨i + (hexStep k).1, j + (hexStep k).2,
        (hexVertex_mem_hexTile_across_iff hm).mpr (Or.inl rfl), hexCenter_ne_hexAcross R hm i j k⟩
    · exact ⟨i, j, hexVertex_mem_hexTile R m i j k, h⟩

theorem IsHexSide.exists_nearestHexCenter (h : IsHexSide R m p q) (hm : 0 < m) :
    ∃ c ∈ nearestHexCenters R m p, q = p + (p - c) ∧ dist p c = 1 / (m : ℝ) := by
  obtain ⟨i, j, k, rfl⟩ := h.exists_hexVertex
  obtain ⟨c, hc, he⟩ := (hexSideEndpoints_hexVertex R hm i j k).subset h
  refine ⟨c, hc, he.symm, ?_⟩
  obtain ⟨⟨a, b, rfl⟩, ha⟩ := hc
  exact (ha i j |>.trans_eq (dist_hexVertex_hexCenter R m i j k)).antisymm
    (one_div_le_dist_hexVertex_hexCenter R hm i j k a b)

theorem IsHexSide.dist_eq (h : IsHexSide R m p q) (hm : 0 < m) :
    dist p q = 1 / (m : ℝ) := by
  obtain ⟨c, _, rfl, hc⟩ := h.exists_nearestHexCenter hm
  rw [dist_self_add_right, ← dist_eq_norm, hc]

theorem IsHexSide.dist_eq_sqrt_three_div (hq : IsHexSide R m p q) (hr : IsHexSide R m p r)
    (hm : 0 < m) (hne : q ≠ r) : dist q r = √3 / m := by
  obtain ⟨c, hc, rfl, _⟩ := hq.exists_nearestHexCenter hm
  obtain ⟨d, hd, rfl, _⟩ := hr.exists_nearestHexCenter hm
  rw [dist_add_left, dist_sub_left]
  exact dist_nearestHexCenters hm hc hd (fun e => hne (by rw [e]))

theorem IsHexSide.dist_le_of_two (hpq : IsHexSide R m p q) (hqr : IsHexSide R m q r)
    (hm : 0 < m) : dist p r ≤ √3 / m := by
  rcases eq_or_ne p r with rfl | hne
  · rw [dist_self]
    positivity
  · exact (hpq.symm.dist_eq_sqrt_three_div hqr hm hne).le

namespace IsIntactHexTile

variable {C : LowerNumericCertificate R} {n : ℕ} {hm : 0 < m}

theorem isHexSide_of_mem_openSegment (h : IsIntactHexTile C n hm i j)
    {u v : hexSites C n m} (huv : (ParabolicLift.sideGraph (hexSites C n m)).Adj u v)
    (hp : p ∈ openSegment ℝ u.val v.val) (ht : p ∈ hexTile R m i j) :
    IsHexSide R m u.val v.val := by
  rw [← h.face] at ht
  have he := ParabolicLift.faceEdge_of_sideGraph_adj h.mem_facetDisks huv hp ht
  exact ⟨i, j, he.ne, h.face ▸ he.exposed⟩

end IsIntactHexTile

end DelaunayStretch.LowerBound.TwoWingChain
