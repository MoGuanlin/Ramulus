module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelLocalIsometry

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open Filter Topology
open scoped ENNReal unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y : P.vertices → ℝ} {γ : Path x y} {r s t τ : I}

theorem range_subpath_subset (hγ : Set.range γ ⊆ P.realization) (s t : I) :
    Set.range (γ.subpath s t) ⊆ P.realization := by
  rw [Path.range_subpath]
  exact (Set.image_subset_range _ _).trans hγ

theorem developedPathLength_subpath (X : P.vertices → Point) (γ : Path x y) (hst : s ≤ t) :
    developedPathLength X (γ.subpath s t) = arcLength (P.develop X ∘ γ) s t := by
  have hm : Monotone (Set.Icc.convexComb s t) := by
    intro a b hab
    rw [← Subtype.coe_le_coe] at hab hst ⊢
    rw [Set.Icc.coe_convexComb, Set.Icc.coe_convexComb]
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hst)]
  change arcLength ((P.develop X ∘ γ) ∘ Set.Icc.convexComb s t) 0 1 = _
  rw [arcLength_comp_eq_of_monotoneOn _ _ (hm.monotoneOn _) ?_,
    Set.Icc.convexComb_zero, Set.Icc.convexComb_one]
  rw [← unitInterval.univ_eq_Icc, Set.image_univ, Path.range_subpathAux, Set.uIcc_of_le hst,
    Set.Icc.convexComb_zero, Set.Icc.convexComb_one]

theorem intrinsicDist_le_arcLength (X : P.vertices → Point) (hγ : Set.range γ ⊆ P.realization)
    (hst : s ≤ t) :
    ENNReal.ofReal (intrinsicDist X (γ s) (γ t)) ≤ arcLength (P.develop X ∘ γ) s t := by
  rw [← developedPathLength_subpath X γ hst]
  exact intrinsicDist_le_developedPathLength X _ (range_subpath_subset hγ s t)

structure IsMinimizingPath (X : P.vertices → Point) (γ : Path x y) : Prop where
  range_subset : Set.range γ ⊆ P.realization
  length_eq : developedPathLength X γ = ENNReal.ofReal (intrinsicDist X x y)

theorem IsMinimizingPath.mem (h : IsMinimizingPath X γ) (t : I) : γ t ∈ P.realization :=
  h.range_subset (Set.mem_range_self t)

theorem IsMinimizingPath.arcLength_eq (h : IsMinimizingPath X γ) (hst : s ≤ t) :
    arcLength (P.develop X ∘ γ) s t = ENNReal.ofReal (intrinsicDist X (γ s) (γ t)) := by
  let d (a b : I) := ENNReal.ofReal (intrinsicDist X (γ a) (γ b))
  have hf (a b : I) : d a b ≠ ∞ := ENNReal.ofReal_ne_top
  have htri (a b c : I) : d a c ≤ d a b + d b c := by
    unfold d
    rw [← ENNReal.ofReal_add (intrinsicDist_nonneg ..) (intrinsicDist_nonneg ..)]
    exact ENNReal.ofReal_le_ofReal (intrinsicDist_triangle X (h.mem a) (h.mem b) (h.mem c))
  have htotal : arcLength (P.develop X ∘ γ) 0 1 = d 0 1 := by
    unfold d
    rw [γ.source, γ.target]
    exact h.length_eq
  refine le_antisymm (ENNReal.le_of_add_le_add_left (hf 0 s)
    (ENNReal.le_of_add_le_add_right (hf t 1) ?_)) (intrinsicDist_le_arcLength X h.range_subset hst)
  calc
    _ ≤ arcLength (P.develop X ∘ γ) 0 s + arcLength (P.develop X ∘ γ) s t +
        arcLength (P.develop X ∘ γ) t 1 :=
      add_le_add (add_le_add (intrinsicDist_le_arcLength X h.range_subset unitInterval.nonneg')
        le_rfl) (intrinsicDist_le_arcLength X h.range_subset unitInterval.le_one')
    _ = d 0 1 := by
      rw [arcLength_add_arcLength _ unitInterval.nonneg' hst,
        arcLength_add_arcLength _ unitInterval.nonneg' unitInterval.le_one', htotal]
    _ ≤ _ := (htri 0 t 1).trans (add_le_add (htri 0 s t) le_rfl)

theorem IsMinimizingPath.intrinsicDist_add (h : IsMinimizingPath X γ) (hrs : r ≤ s) (hst : s ≤ t) :
    intrinsicDist X (γ r) (γ s) + intrinsicDist X (γ s) (γ t) = intrinsicDist X (γ r) (γ t) := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (add_nonneg (intrinsicDist_nonneg ..)
    (intrinsicDist_nonneg ..)) (intrinsicDist_nonneg ..),
    ENNReal.ofReal_add (intrinsicDist_nonneg ..) (intrinsicDist_nonneg ..),
    ← h.arcLength_eq hrs, ← h.arcLength_eq hst, ← h.arcLength_eq (hrs.trans hst)]
  exact arcLength_add_arcLength _ hrs hst

theorem IsMinimizingPath.intrinsicDist_eq_sub (h : IsMinimizingPath X γ) (hst : s ≤ t) :
    intrinsicDist X (γ s) (γ t) = intrinsicDist X x (γ t) - intrinsicDist X x (γ s) := by
  have he := h.intrinsicDist_add unitInterval.nonneg' hst
  rw [γ.source] at he
  exact eq_sub_of_add_eq' he

theorem IsMinimizingPath.monotone_intrinsicDist (h : IsMinimizingPath X γ) :
    Monotone (fun t => intrinsicDist X x (γ t)) :=
  fun _ _ hst => sub_nonneg.mp ((intrinsicDist_nonneg ..).trans_eq (h.intrinsicDist_eq_sub hst))

theorem IsMinimizingPath.continuous_intrinsicDist (h : IsMinimizingPath X γ) :
    Continuous (fun t => intrinsicDist X x (γ t)) :=
  (continuousOn_intrinsicDist X).comp_continuous (continuous_const.prodMk γ.continuous)
    fun t => ⟨h.range_subset ⟨0, γ.source⟩, h.mem t⟩

theorem IsMinimizingPath.range_intrinsicDist (h : IsMinimizingPath X γ) :
    Set.range (fun t => intrinsicDist X x (γ t)) = Set.Icc 0 (intrinsicDist X x y) := by
  have he := h.continuous_intrinsicDist.continuousOn.image_Icc_of_monotoneOn
    (show (0 : I) ≤ 1 from zero_le_one) (h.monotone_intrinsicDist.monotoneOn _)
  simpa only [← unitInterval.univ_eq_Icc, Set.image_univ, γ.source, γ.target,
    intrinsicDist_self X (h.range_subset ⟨0, γ.source⟩)] using he

theorem IsMinimizingPath.intrinsicDist_eq_abs_sub (h : IsMinimizingPath X γ) (s t : I) :
    intrinsicDist X (γ s) (γ t) = |intrinsicDist X x (γ s) - intrinsicDist X x (γ t)| := by
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h.monotone_intrinsicDist hst)),
      h.intrinsicDist_eq_sub hst]
  · rw [intrinsicDist_comm X (h.mem s) (h.mem t), h.intrinsicDist_eq_sub hts,
      abs_of_nonneg (sub_nonneg.mpr (h.monotone_intrinsicDist hts))]

theorem IsMinimizingPath.intrinsicDist_eq_iff (h : IsMinimizingPath X γ)
    (hX : P.Nondegenerate X) :
    intrinsicDist X x (γ s) = intrinsicDist X x (γ t) ↔ γ s = γ t := by
  rw [← intrinsicDist_eq_zero_iff hX (h.mem s) (h.mem t), h.intrinsicDist_eq_abs_sub,
    abs_eq_zero, sub_eq_zero]

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
