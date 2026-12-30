module

public import DelaunayDirect.DelaunayCompletion.CornerTraversal
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

open Set

def blockFraction (l r : ℤ) (z : ℤ × ℝ) : ℝ :=
  ((z.1 : ℝ) + z.2 - l) / ((r : ℝ) - l)

theorem blockFraction_bijOn {l r : ℤ} (lr : l < r) :
    BijOn (blockFraction l r) (Ico l r ×ˢ Ico 0 1) (Ico 0 1) := by
  have pos : 0 < (r : ℝ) - l := sub_pos.mpr (Int.cast_lt.mpr lr)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, t⟩ ⟨⟨lo, hi⟩, lt, ut⟩
    have lower : (l : ℝ) ≤ k := Int.cast_le.mpr lo
    have upper : (k : ℝ) + 1 ≤ r := by exact_mod_cast (show k + 1 ≤ r from hi)
    dsimp only [blockFraction, mem_Ico]
    exact ⟨div_nonneg (by linarith) pos.le, (div_lt_one pos).mpr (by linarith)⟩
  · rintro ⟨k, t⟩ ⟨_, ht⟩ ⟨j, u⟩ ⟨_, hu⟩ eq
    simp only [blockFraction, div_left_inj₀ pos.ne', sub_left_inj] at eq
    have same := congrArg Int.floor eq
    rw [Int.floor_intCast_add, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ht,
      Int.floor_eq_zero_iff.mpr hu, add_zero, add_zero] at same
    subst j
    exact Prod.ext rfl (add_left_cancel eq)
  · rintro t ⟨lo, hi⟩
    let x := l + t * ((r : ℝ) - l)
    have hx : x < r := by dsimp [x]; linarith [mul_lt_mul_of_pos_right hi pos]
    refine ⟨(⌊x⌋, Int.fract x), ⟨⟨Int.le_floor.mpr (le_add_of_nonneg_right (mul_nonneg lo pos.le)),
      Int.floor_lt.mpr hx⟩, Int.fract_nonneg x, Int.fract_lt_one x⟩, ?_⟩
    simp only [blockFraction, Int.floor_add_fract, x, add_sub_cancel_left,
      mul_div_cancel_right₀ _ pos.ne']

variable {ι : Type*} {F : Finset (ι × ι × ι)} {M n : ℕ}
  {V : ℤ → ι} {P : ι → Pt} {h : ℝ} {β : ℤ → ℝ} {a : ℕ → ℤ}

namespace DirectionBlocks

local notation "p" => (fun i => P (V (a i)))
local notation "H" => convexHull ℝ (Set.range p)
local notation "D" => Set.prod (Ico (a 0) (a 0 + M)) (Ico (0 : ℝ) 1)

variable (b : DirectionBlocks M β n a) (c : LiftedBoundary F M V P h β)
include b c

theorem subdivision_step (i : ℕ) {z : ℤ × ℝ} (hz : z.1 ∈ Ico (a i) (a (i + 1))) :
    stepPoint (P ∘ V) z = stepPoint p (i, blockFraction (a i) (a (i + 1)) z) := by
  have lt := b.strict (Nat.lt_succ_self i)
  have ne := (sub_pos.mpr (Int.cast_lt.mpr lt : (a i : ℝ) < a (i + 1))).ne'
  have tail := b.subdivision c i (k := z.1) ⟨hz.1, hz.2.le⟩
  have head := b.subdivision c i (k := a (i + 1)) ⟨lt.le, le_rfl⟩
  simp only [stepPoint, Function.comp_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  rw [c.vector, b.constant i z.1 hz, head, sub_eq_iff_eq_add.mp tail, smul_smul,
    smul_smul, ← add_assoc, ← add_smul, blockFraction, Int.cast_sub, Int.cast_sub]
  rw [← mul_assoc, div_mul_cancel₀ _ ne]
  congr 2
  ring

theorem subdivision_orient (i : ℕ) {k : ℤ} (hk : k ∈ Ico (a i) (a (i + 1))) (q : Pt) :
    orient (p i) (p (i + 1)) q =
      ((a (i + 1) - a i : ℤ) : ℝ) * orient (P (V k)) (P (V (k + 1))) q := by
  have head := b.subdivision c i (k := a (i + 1)) ⟨(b.strict (Nat.lt_succ_self i)).le, le_rfl⟩
  rw [orient_eq_det₂, orient_eq_det₂, head, c.vector, b.constant i k hk,
    ← sub_sub_sub_cancel_right q (P (V k)) (p i), det₂_smul_left, det₂_smul_left,
    det₂_sub_right _ (q - p i), b.subdivision c i (k := k) ⟨hk.1, hk.2.le⟩, det₂_unitDir_smul,
    sub_self, Real.sin_zero, mul_zero, sub_zero, mul_assoc]

theorem exposed_interior_left {x y : ι} (e : Exposed F x y) {q : Pt} (hq : q ∈ interior H) :
    0 < orient (P x) (P y) q := by
  obtain ⟨j, hj, eq⟩ := (c.boundary.offset_steps (a 0)).surjOn
    (show (x, y) ∈ {z | Exposed F z.1 z.2} from e)
  simp only [CyclicBoundary.offset, Nat.cast_add, Nat.cast_one, ← add_assoc] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  change j < M at hj
  obtain ⟨i, _, hk⟩ := (b.partition (k := a 0 + j) ⟨by omega, by omega⟩).exists
  have left := b.interior_left c i q hq
  rw [b.subdivision_orient c i hk q] at left
  exact pos_of_mul_pos_right left (Int.cast_pos.mpr (sub_pos.mpr (b.strict i.lt_succ_self))).le

theorem subdivision_traversal : BijOn (stepPoint (P ∘ V)) D (frontier H) := by
  have full := b.corner_traversal c
  have block (i : ℕ) := blockFraction_bijOn (b.strict (Nat.lt_succ_self i))
  have locate {z : ℤ × ℝ} (hz : z ∈ D) :
      ∃ i, z.1 ∈ Ico (a i) (a (i + 1)) ∧
        (i, blockFraction (a i) (a (i + 1)) z) ∈ Iio n ×ˢ Ico (0 : ℝ) 1 := by
    obtain ⟨i, hi, hk⟩ := (b.partition hz.1).exists
    exact ⟨i, hk, hi, (block i).mapsTo ⟨hk, hz.2⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hk, hi⟩ := locate hz
    rw [b.subdivision_step c i hk]
    exact full.mapsTo hi
  · intro z hz w hw eq
    obtain ⟨i, hk, hi⟩ := locate hz
    obtain ⟨j, hl, hj⟩ := locate hw
    rw [b.subdivision_step c i hk, b.subdivision_step c j hl] at eq
    obtain ⟨rfl, same⟩ := Prod.mk.inj (full.injOn hi hj eq)
    exact (block i).injOn ⟨hk, hz.2⟩ ⟨hl, hw.2⟩ same
  · intro q hq
    obtain ⟨⟨i, t⟩, ⟨hi, ht⟩, rfl⟩ := full.surjOn hq
    obtain ⟨z, ⟨hk, hz⟩, rfl⟩ := (block i).surjOn ht
    have last : a (i + 1) ≤ a 0 + M := by
      rw [← b.period, zero_add]
      exact b.strict.monotone hi
    exact ⟨z, ⟨⟨(b.strict.monotone (Nat.zero_le i)).trans hk.1, hk.2.trans_le last⟩, hz⟩,
      b.subdivision_step c i hk⟩

end DirectionBlocks

variable [DecidableEq ι]

def positionMap (F : Finset (ι × ι × ι)) (P : ι → Pt) : (ι → ℝ) →L[ℝ] Pt :=
  ∑ i ∈ vertices F, (ContinuousLinearMap.proj (φ := fun _ : ι => ℝ) i).smulRight (P i)

theorem positionMap_apply (F : Finset (ι × ι × ι)) (P : ι → Pt) (w : ι → ℝ) :
    positionMap F P w = ∑ i ∈ vertices F, w i • P i := by
  simp [positionMap, ContinuousLinearMap.smulRight_apply]

theorem positionMap_basisVertex (P : ι → Pt) {x : ι} (hx : x ∈ vertices F) :
    positionMap F P (basisVertex x) = P x := by
  rw [positionMap_apply, Finset.sum_eq_single_of_mem x hx]
  · simp [basisVertex]
  · intro i _ hi
    simp [basisVertex, hi]

theorem positionMap_image_simplex (P : ι → Pt) {s : Finset ι} (hs : s ⊆ vertices F) :
    positionMap F P '' simplex s = convexHull ℝ (P '' (s : Set ι)) := by
  have lin : IsLinearMap ℝ (positionMap F P) := (positionMap F P).toLinearMap.isLinear
  rw [simplex_eq_convexHull, lin.image_convexHull, Set.image_image]
  exact congrArg (convexHull ℝ) (Set.image_congr fun _ hi => positionMap_basisVertex P (hs hi))

theorem CyclicBoundary.positionMap_step (c : CyclicBoundary F M V) (P : ι → Pt) (z : ℤ × ℝ) :
    positionMap F P (stepPoint (basisVertex ∘ V) z) = stepPoint (P ∘ V) z := by
  obtain ⟨hx, hy⟩ := (c.exposed z.1).ends
  simp only [stepPoint, Function.comp_apply, AffineMap.lineMap_apply_module, map_add, map_smul,
    positionMap_basisVertex P hx, positionMap_basisVertex P hy]

theorem CyclicBoundary.stepPoint_image (c : CyclicBoundary F M V) (r : ℤ) :
    stepPoint (basisVertex ∘ V) '' (Ico r (r + M) ×ˢ Ico (0 : ℝ) 1) =
      sideRealization (Exposed F) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨k, t⟩, ⟨_, ht⟩, rfl⟩
    exact ⟨_, _, c.exposed k, lineMap_mem_segment ℝ _ _ ⟨ht.1, ht.2.le⟩⟩
  · rintro w ⟨x, y, e, hw⟩
    obtain ⟨i, hi, eq⟩ := (c.offset_steps r).surjOn (show (x, y) ∈ {p | Exposed F p.1 p.2} from e)
    change i < M at hi
    simp only [offset, Nat.cast_add, Nat.cast_one, ← add_assoc] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ⟨lo, up⟩, rfl⟩ := hw
    rcases up.eq_or_lt with rfl | lt
    · have rep : ∃ k ∈ Ico r (r + M), V k = V (r + i + 1) := by
        by_cases last : r + i + 1 = r + M
        · exact ⟨r, ⟨le_rfl, by omega⟩, by rw [last, c.periodic]⟩
        · exact ⟨_, ⟨by omega, by omega⟩, rfl⟩
      obtain ⟨k, hk, same⟩ := rep
      exact ⟨(k, 0), ⟨hk, le_rfl, zero_lt_one⟩, by simp [stepPoint, same]⟩
    · exact ⟨(r + i, t), ⟨⟨by omega, by omega⟩, lo, lt⟩, rfl⟩

namespace DirectionBlocks

local notation "H" => convexHull ℝ (Set.range (fun i => P (V (a i))))

variable (b : DirectionBlocks M β n a) (c : LiftedBoundary F M V P h β)
include b c

theorem boundary_bijOn : BijOn (positionMap F P) (sideRealization (Exposed F)) (frontier H) := by
  have bij : BijOn (positionMap F P ∘ stepPoint (basisVertex ∘ V))
      (Ico (a 0) (a 0 + M) ×ˢ Ico (0 : ℝ) 1) (frontier H) :=
    (b.subdivision_traversal c).congr fun z _ => (c.boundary.positionMap_step P z).symm
  rw [← c.boundary.stepPoint_image (a 0)]
  exact (bijOn_comp_iff bij.injOn.of_comp).mp bij

theorem boundary_hull : convexHull ℝ (range (P ∘ V)) = H := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (by rintro _ ⟨i, rfl⟩; exact ⟨a i, rfl⟩))
  rintro _ ⟨k, rfl⟩
  have e := c.boundary.exposed k
  have mem : basisVertex (V k) ∈ sideRealization (Exposed F) :=
    ⟨_, _, e, left_mem_segment ℝ _ _⟩
  have hit := (b.boundary_bijOn c).mapsTo mem
  rw [positionMap_basisVertex P e.ends.1] at hit
  exact (b.compact_cornerHull c).isClosed.frontier_subset hit

end DirectionBlocks

theorem SortedDisk.boundary_homeomorph {b : ℕ} {s : ExchangeState ι}
    {rs : List ℤ} {ws : List ι} (d : SortedDisk F P b M h β s rs ws) :
    let t := s.run M rs ws
    let H := convexHull ℝ (range (t.P ∘ t.V))
    let B := sideRealization (Exposed t.faces)
    IsCompact H ∧ (interior H).Nonempty ∧ BijOn (positionMap t.faces t.P) B (frontier H) ∧
      ∃ e : B ≃ₜ frontier H, ∀ w : B, (e w).val = positionMap t.faces t.P w := by
  obtain ⟨n, a, _, blocks⟩ := d.directionBlocks
  intro t H B
  have hull : H = convexHull ℝ (range (fun i => t.P (t.V (a i)))) :=
    blocks.boundary_hull d.lifted
  have bij : BijOn (positionMap t.faces t.P) B (frontier H) := by
    rw [hull]
    exact blocks.boundary_bijOn d.lifted
  refine ⟨hull.symm ▸ blocks.compact_cornerHull d.lifted,
    hull.symm ▸ blocks.interior_cornerHull d.lifted, bij, ?_⟩
  let : CompactSpace B := d.disk.disk.circleChart.symm.compactSpace
  let e : B ≃ frontier H := Equiv.ofBijective _ bij.bijective
  have cont : Continuous e :=
    ((positionMap t.faces t.P).continuous.comp continuous_subtypeVal).subtype_mk _
  exact ⟨cont.homeoOfEquivCompactToT2, fun _ => rfl⟩

end DelaunayDirect.DelaunayCompletion.IndexedFaces
