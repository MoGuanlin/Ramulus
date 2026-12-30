module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Basic

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Set

variable {G : ℝ → ℝ} {a t c : ℝ}

theorem slope_between (hat : a < t) (htc : t < c) (le : slope G a t ≤ slope G t c) :
    slope G a c ∈ Icc (slope G a t) (slope G t c) := by
  have hac := hat.trans htc
  rw [← segment_eq_Icc le, ← lineMap_slope_slope_sub_div_sub G a t c hac.ne]
  exact lineMap_mem_segment ℝ _ _
    ⟨div_nonneg (sub_nonneg.mpr htc.le) (sub_nonneg.mpr hac.le),
      (div_le_one (sub_pos.mpr hac)).mpr (sub_le_sub_left hat.le c)⟩

private theorem split_at_cut {T : Set ℝ} (clear : Disjoint (Ioo a c) T) (ht : t ∈ Ioo a c) :
    Disjoint (Ioo a t) (insert t T) ∧ Disjoint (Ioo t c) (insert t T) :=
  ⟨disjoint_insert_right.mpr ⟨right_notMem_Ioo, clear.mono_left (Ioo_subset_Ioo_right ht.2.le)⟩,
    disjoint_insert_right.mpr ⟨left_notMem_Ioo, clear.mono_left (Ioo_subset_Ioo_left ht.1.le)⟩⟩

theorem slope_mono_of_finite_cuts {T : Set ℝ} (fin : T.Finite)
    (step : ∀ ⦃a t c : ℝ⦄, 0 ≤ a → a < t → t < c → c ≤ 1 →
      Disjoint (Ioo a t) T → Disjoint (Ioo t c) T → slope G a t ≤ slope G t c) :
    ∀ ⦃a t c : ℝ⦄, 0 ≤ a → a < t → t < c → c ≤ 1 → slope G a t ≤ slope G t c := by
  induction T, fin using Set.Finite.induction_on with
  | empty =>
    exact fun _ _ _ ha hat htc hc => step ha hat htc hc (by simp) (by simp)
  | @insert u T _ _ ih =>
    apply ih
    intro a t c ha hat htc hc left right
    by_cases hu : u ∈ Ioo a t
    · obtain ⟨au, ut⟩ := split_at_cut left hu
      have tc : Disjoint (Ioo t c) (insert u T) :=
        disjoint_insert_right.mpr ⟨fun h => hu.2.not_ge h.1.le, right⟩
      have first := step ha hu.1 hu.2 (htc.le.trans hc) au ut
      exact (slope_between hu.1 hu.2 first).2.trans (step (ha.trans hu.1.le) hu.2 htc hc ut tc)
    have at' := disjoint_insert_right.mpr ⟨hu, left⟩
    by_cases hv : u ∈ Ioo t c
    · obtain ⟨tu, uc⟩ := split_at_cut right hv
      have last := step (ha.trans hat.le) hv.1 hv.2 hc tu uc
      exact (step ha hat hv.1 (hv.2.le.trans hc) at' tu).trans (slope_between hv.1 hv.2 last).1
    exact step ha hat htc hc at' (disjoint_insert_right.mpr ⟨hv, right⟩)

end DelaunayDirect.DelaunayCompletion
