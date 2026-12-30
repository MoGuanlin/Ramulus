module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.IntrinsicTravelLength
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.EMetricSpace.PathLength
public import Mathlib.Topology.Subpath
import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open scoped ENNReal unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {x y z : P.vertices → ℝ}
  {u v : P.faces} {p : P.dual.Walk u v} {n : ℕ}

def developedPathLength (X : P.vertices → Point) (γ : Path x y) : ℝ≥0∞ :=
  (γ.map (P.develop X).continuous).length

@[simp] theorem developedPathLength_refl (X : P.vertices → Point) (x : P.vertices → ℝ) :
    developedPathLength X (.refl x) = 0 :=
  Path.length_refl (P.develop X x)

@[simp] theorem developedPathLength_symm (X : P.vertices → Point) (γ : Path x y) :
    developedPathLength X γ.symm = developedPathLength X γ :=
  Path.length_symm (γ.map (P.develop X).continuous)

theorem developedPathLength_trans (X : P.vertices → Point) (γ : Path x y) (η : Path y z) :
    developedPathLength X (γ.trans η) = developedPathLength X γ + developedPathLength X η := by
  rw [developedPathLength, Path.map_trans, Path.length_trans]
  rfl

theorem developedLength_le_arcLength (X : P.vertices → Point) (γ : I → P.vertices → ℝ)
    {τ : Fin (n + 1) → I} (hτ : Monotone τ) :
    ENNReal.ofReal (developedLength X (γ ∘ τ)) ≤
      arcLength (P.develop X ∘ γ) (τ 0) (τ (Fin.last n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := hτ (Fin.zero_le (Fin.succ 0))
    have h₂ := hτ (Fin.le_last (Fin.succ 0))
    rw [developedLength_succ, ENNReal.ofReal_add dist_nonneg (developedLength_nonneg ..),
      ← edist_dist, ← arcLength_add_arcLength _ h₁ h₂]
    exact add_le_add (edist_le_arcLength (P.develop X ∘ γ) h₁)
      (ih (τ := Fin.tail τ) (hτ.comp Fin.strictMono_succ.monotone))

theorem developedLength_le_developedPathLength (X : P.vertices → Point) (γ : Path x y)
    {τ : Fin (n + 1) → I} (hτ : Monotone τ) :
    ENNReal.ofReal (developedLength X (γ ∘ τ)) ≤ developedPathLength X γ :=
  (developedLength_le_arcLength X γ hτ).trans
    (eVariationOn.mono _ (Set.Icc_subset_Icc unitInterval.nonneg' unitInterval.le_one'))

theorem walkMinLength_le_developedPathLength (X : P.vertices → Point) (hp : p.IsPath)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val)
    (γ : Path x y) (hγ : Set.range γ ⊆ P.realization) :
    ENNReal.ofReal (walkMinLength X p x y) ≤ developedPathLength X γ := by
  have h := walkMinLength_le_firstHitTimes (γ := γ) X hp γ.continuous
    (Set.range_subset_iff.mp hγ) (by rwa [γ.source]) (by rwa [γ.target])
  rw [γ.source, γ.target] at h
  exact (ENNReal.ofReal_le_ofReal h).trans
    (developedLength_le_developedPathLength X γ (monotone_firstHitTimes hp γ))

theorem length_segment_eq_edist (a b : Point) : (Path.segment a b).length = edist a b := by
  refine le_antisymm ?_ (Path.segment a b).edist_le_length
  rw [Path.length_eq_eVariationOn_extend, eVariationOn.congr (Path.eqOn_extend_segment a b)]
  have h := (lipschitzWith_lineMap (𝕜 := ℝ) a b).lipschitzOnWith.comp_eVariationOn_le
    (Set.mapsTo_id (Set.Icc (0 : ℝ) 1))
  simpa using h

@[simp] theorem map_develop_segment (X : P.vertices → Point) (x y : P.vertices → ℝ) :
    (Path.segment x y).map (P.develop X).continuous =
      Path.segment (P.develop X x) (P.develop X y) :=
  Path.ext (funext fun t => develop_lineMap X x y t)

@[simp] theorem developedPathLength_segment (X : P.vertices → Point) (x y : P.vertices → ℝ) :
    developedPathLength X (Path.segment x y) = edist (P.develop X x) (P.develop X y) := by
  rw [developedPathLength, map_develop_segment, length_segment_eq_edist]

def segmentPath (q : Fin (n + 1) → P.vertices → ℝ) : Path (q 0) (q (Fin.last n)) :=
  Path.concat q fun i => Path.segment (q i.castSucc) (q i.succ)

@[simp] theorem segmentPath_zero (q : Fin 1 → P.vertices → ℝ) :
    segmentPath q = .refl (q 0) :=
  Path.concat_zero q _

theorem segmentPath_succ (q : Fin (n + 2) → P.vertices → ℝ) :
    segmentPath q = (segmentPath (q ∘ Fin.castSucc)).trans
      (Path.segment (q (Fin.last n).castSucc) (q (Fin.last (n + 1)))) :=
  Path.concat_succ q _

theorem range_segmentPath (q : Fin (n + 2) → P.vertices → ℝ) :
    Set.range (segmentPath q) = ⋃ i : Fin (n + 1), segment ℝ (q i.castSucc) (q i.succ) := by
  induction n with
  | zero =>
    rw [segmentPath_succ, segmentPath_zero, Path.trans_range, Path.refl_range,
      Path.range_segment, Set.iUnion_fin_add_one_eq_iUnion_castSucc, Set.iUnion_of_empty,
      Set.empty_union, Fin.succ_last, Set.union_eq_right]
    exact Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _)
  | succ n ih =>
    erw [segmentPath_succ, Path.trans_range, Path.range_segment,
      Set.iUnion_fin_add_one_eq_iUnion_castSucc, ih]
    rfl

theorem Facewise.range_segmentPath_subset {q : Fin (p.darts.length + 2) → P.vertices → ℝ}
    (hq : Facewise p q) : Set.range (segmentPath q) ⊆ P.realization := by
  rw [range_segmentPath]
  exact Set.iUnion_subset hq.segment_subset_realization

theorem developedLength_succ_last (X : P.vertices → Point) (q : Fin (n + 2) → P.vertices → ℝ) :
    developedLength X q = developedLength X (q ∘ Fin.castSucc) +
      dist (P.develop X (q (Fin.last n).castSucc)) (P.develop X (q (Fin.last (n + 1)))) := by
  rw [developedLength, Fin.sum_univ_castSucc]
  rfl

theorem developedPathLength_segmentPath (X : P.vertices → Point)
    (q : Fin (n + 1) → P.vertices → ℝ) :
    developedPathLength X (segmentPath q) = ENNReal.ofReal (developedLength X q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    erw [segmentPath_succ, developedPathLength_trans, ih, developedPathLength_segment,
      edist_dist, developedLength_succ_last, ENNReal.ofReal_add (developedLength_nonneg ..)
        dist_nonneg]
    rfl

def developedPathLengths (X : P.vertices → Point) (x y : P.vertices → ℝ) : Set ℝ≥0∞ :=
  developedPathLength X '' {γ : Path x y | Set.range γ ⊆ P.realization}

theorem walkMinLength_mem_developedPathLengths (X : P.vertices → Point) (p : P.dual.Walk u v)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) :
    ENNReal.ofReal (walkMinLength X p x y) ∈ developedPathLengths X x y := by
  obtain ⟨w, _, hq, he, _⟩ := exists_minimizing_hingeChoices X p hx hy
  refine ⟨(segmentPath (withEndpoints x w y)).cast (withEndpoints_zero ..).symm
    (withEndpoints_last ..).symm, hq.range_segmentPath_subset, ?_⟩
  exact (developedPathLength_segmentPath X _).trans (congrArg ENNReal.ofReal he)

theorem isLeast_developedPathLengths (X : P.vertices → Point) (hp : p.IsPath)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) :
    IsLeast (developedPathLengths X x y) (ENNReal.ofReal (walkMinLength X p x y)) := by
  refine ⟨walkMinLength_mem_developedPathLengths X p hx hy, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact walkMinLength_le_developedPathLength X hp hx hy γ hγ

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
