module

public import DelaunayDirect.DelaunayCompletion.IndexedRealization
public import DelaunayDirect.DelaunayCompletion.PlanarDisk
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

namespace IndexedFaces

variable {ι : Type*} [DecidableEq ι] {a b c : ι} {w : ι → ℝ}

theorem mem_simplex_erase_iff {s : Finset ι} (hw : w ∈ simplex s) (i : ι) :
    w ∈ simplex (s.erase i) ↔ w i = 0 := by
  refine ⟨fun h => h.2.1 i (Finset.notMem_erase _ _), fun hi => ?_⟩
  refine ⟨hw.1, fun j hj => ?_, (Finset.sum_erase s hi).trans hw.2.2⟩
  by_cases hji : j = i
  · exact hji.symm ▸ hi
  · exact hw.2.1 j fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)

def triangleSides (a b c : ι) : Set (ι → ℝ) :=
  segment ℝ (basisVertex a) (basisVertex b) ∪ segment ℝ (basisVertex b) (basisVertex c) ∪
    segment ℝ (basisVertex c) (basisVertex a)

theorem triangleSides_subset (a b c : ι) :
    triangleSides a b c ⊆ realization {(a, b, c)} := by
  rw [realization_singleton, corners, triangleSides, ← simplex_pair, ← simplex_pair,
    ← simplex_pair, Set.union_subset_iff, Set.union_subset_iff]
  exact ⟨⟨simplex_mono (by simp [Finset.insert_subset_iff]), simplex_mono (by simp)⟩,
    simplex_mono (by simp [Finset.insert_subset_iff])⟩

theorem triangle_side_iff (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : w ∈ simplex {a, b, c}) :
    (w ∈ segment ℝ (basisVertex a) (basisVertex b) ↔ w c = 0) ∧
    (w ∈ segment ℝ (basisVertex b) (basisVertex c) ↔ w a = 0) ∧
    (w ∈ segment ℝ (basisVertex c) (basisVertex a) ↔ w b = 0) := by
  simp only [← simplex_pair]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Finset.erase_insert_of_ne hac, Finset.erase_insert_of_ne hbc,
      Finset.erase_singleton, Finset.insert_empty] using mem_simplex_erase_iff hw c
  · simpa only [Finset.erase_insert (show a ∉ ({b, c} : Finset ι) by simp [hab, hac])]
      using mem_simplex_erase_iff hw a
  · rw [Finset.pair_comm c a]
    simpa only [Finset.erase_insert_of_ne hab,
      Finset.erase_insert (show b ∉ ({c} : Finset ι) by simp [hbc])]
      using mem_simplex_erase_iff hw b

theorem triangle_sum (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : w ∈ simplex {a, b, c}) : w a + (w b + w c) = 1 := by
  simpa [hab, hac, hbc] using hw.2.2

def triangleWeights (a b c : ι) (p : Pt) : ι → ℝ :=
  (1 - (p 0 + p 1)) • basisVertex a + (p 0 • basisVertex b + p 1 • basisVertex c)

theorem triangleWeights_corners (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (p : Pt) :
    triangleWeights a b c p a = 1 - (p 0 + p 1) ∧
    triangleWeights a b c p b = p 0 ∧ triangleWeights a b c p c = p 1 := by
  simp [triangleWeights, basisVertex, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

theorem triangleWeights_mem (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p : Pt} (hp : p ∈ unitTriangle) : triangleWeights a b c p ∈ simplex {a, b, c} := by
  have h (i j : ι) : 0 ≤ basisVertex j i :=
    (basisVertex_mem_simplex.mpr (Finset.mem_singleton_self j)).1 i
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.2) (h i a))
    (add_nonneg (mul_nonneg hp.1 (h i b)) (mul_nonneg hp.2.1 (h i c))), ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [triangleWeights, basisVertex, hi.1, hi.2.1, hi.2.2]
  · obtain ⟨ha, hb, hc⟩ := triangleWeights_corners hab hac hbc p
    simp [hab, hac, hbc, ha, hb, hc]

def triangleProjection (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    realization {(a, b, c)} ≃ₜ unitTriangle := by
  let e : realization {(a, b, c)} ≃ₜ simplex {a, b, c} :=
    Homeomorph.setCongr (realization_singleton (a, b, c))
  refine e.trans {
    toFun := fun w => ⟨!₂[w.val b, w.val c], ?_⟩
    invFun := fun p => ⟨triangleWeights a b c p.val, triangleWeights_mem hab hac hbc p.property⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · refine ⟨w.property.1 b, w.property.1 c, ?_⟩
    change w.val b + w.val c ≤ 1
    rw [← triangle_sum hab hac hbc w.property]
    exact le_add_of_nonneg_left (w.property.1 a)
  · intro w
    apply Subtype.ext
    change triangleWeights a b c !₂[w.val b, w.val c] = w.val
    have ha : 1 - (w.val b + w.val c) = w.val a :=
      sub_eq_iff_eq_add.mpr (triangle_sum hab hac hbc w.property).symm
    simpa [triangleWeights, ha, hab, hac, hbc] using sum_basisVertex w.property
  · intro p
    apply Subtype.ext
    obtain ⟨_, hb, hc⟩ := triangleWeights_corners hab hac hbc p.val
    change (!₂[triangleWeights a b c p.val b, triangleWeights a b c p.val c] : Pt) = p.val
    rw [hb, hc]
    ext i
    fin_cases i <;> rfl
  · apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply b).comp continuous_subtypeVal
    · exact (continuous_apply c).comp continuous_subtypeVal
  · apply Continuous.subtype_mk
    unfold triangleWeights
    fun_prop

theorem triangleProjection_apply (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : realization {(a, b, c)}) :
    (triangleProjection hab hac hbc w).val = !₂[w.val b, w.val c] := rfl

theorem triangleProjection_symm_apply (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p : unitTriangle) :
    ((triangleProjection hab hac hbc).symm p).val = triangleWeights a b c p.val := rfl

theorem triangleProjection_mem_frontier_iff (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : realization {(a, b, c)}) :
    (triangleProjection hab hac hbc w).val ∈ frontier unitTriangle ↔
      w.val ∈ triangleSides a b c := by
  have hw : w.val ∈ simplex {a, b, c} := by
    simpa only [realization_singleton, corners] using w.property
  obtain ⟨hab', hbc', hca'⟩ := triangle_side_iff hab hac hbc hw
  rw [mem_frontier_unitTriangle (triangleProjection hab hac hbc w).property,
    triangleProjection_apply, triangleSides, Set.mem_union, Set.mem_union, hab', hbc', hca']
  change (w.val b = 0 ∨ w.val c = 0 ∨ w.val b + w.val c = 1) ↔ _
  have := triangle_sum hab hac hbc hw
  grind

def triangleBoundaryProjection (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triangleSides a b c ≃ₜ frontier unitTriangle :=
  boundaryHomeomorph (triangleProjection hab hac hbc) (triangleSides_subset a b c)
    isClosed_unitTriangle.frontier_subset (triangleProjection_mem_frontier_iff hab hac hbc)

theorem triangleBoundaryProjection_apply (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : triangleSides a b c) :
    (triangleBoundaryProjection hab hac hbc w).val = !₂[w.val b, w.val c] := rfl

theorem triangle_disk (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsDiskWithBoundary (realization {(a, b, c)}) (triangleSides a b c) :=
  unitTriangle_disk.pullback (triangleProjection hab hac hbc) (triangleSides_subset a b c)
    (triangleProjection_mem_frontier_iff hab hac hbc)

theorem Attachment.triangle_disk {F : Finset (ι × ι × ι)} (h : Attachment F a b c) :
    IsDiskWithBoundary (realization {(b, a, c)}) (triangleSides b a c) :=
  IndexedFaces.triangle_disk h.distinct.1.symm h.distinct.2.2 h.distinct.2.1

end IndexedFaces

namespace CapIndex
open IndexedFaces

theorem apex_disk {m : ℕ} (hm : 0 < m) :
    IsDiskWithBoundary (realization (through m 1)) (triangleSides m (bSlot m 1) (aSlot m 1)) := by
  have hzb : m ≠ bSlot m 1 := by unfold bSlot; omega
  have hza : m ≠ aSlot m 1 := by unfold aSlot; omega
  have hba : bSlot m 1 ≠ aSlot m 1 := by unfold bSlot aSlot; omega
  rw [apex_realization]
  simpa only [realization_singleton, corners] using triangle_disk hzb hza hba

theorem single_disk : IsDiskWithBoundary (realization (faces 1)) (triangleSides 1 2 0) :=
  apex_disk (m := 1) Nat.one_pos

end CapIndex
end DelaunayDirect.DelaunayCompletion
