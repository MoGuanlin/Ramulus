module

public import DelaunayDirect.Basic
public import Mathlib.Analysis.Convex.Side
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set AffineMap

variable {S : Finset Point} {X Q A B : S} {Y : Point}

namespace Consecutive

theorem symm (h : Consecutive X Q) : Consecutive Q X :=
  ⟨h.1.symm, fun Z hz => h.2 Z hz.symm⟩

theorem sbtw_of_mem_segment (h : Consecutive X Q) (hy : Sbtw ℝ (X : Point) Y (Q : Point))
    (hab : Y ∈ segment ℝ (A : Point) (B : Point)) :
    Sbtw ℝ (A : Point) Y (B : Point) := by
  have hne (Z : S) : Y ≠ Z := fun he => h.2 Z (he ▸ hy)
  exact ⟨mem_segment_iff_wbtw.mp hab, hne A, hne B⟩

private theorem endpoint_of_overlap (h : Consecutive X Q) (hab : Consecutive A B)
    (hy : Sbtw ℝ (X : Point) Y (Q : Point)) (hz : Sbtw ℝ (A : Point) Y (B : Point))
    (hx : (X : Point) ∈ line[ℝ, (A : Point), (B : Point)]) : X = A ∨ X = B := by
  by_contra! hne
  have hxa := Subtype.coe_ne_coe.mpr hne.1
  have hxb := Subtype.coe_ne_coe.mpr hne.2
  rcases (collinear_insert_of_mem_affineSpan_pair hx).wbtw_or_wbtw_or_wbtw with hw | hw | hw
  · exact h.2 A (hy.wbtw.trans_sbtw_left
      ⟨hw.trans_right_left hz.wbtw, hxa.symm, hz.left_ne⟩)
  · exact h.2 B (hy.wbtw.trans_sbtw_left
      ⟨hw.symm.trans_right_left hz.symm.wbtw, hxb.symm, hz.right_ne⟩)
  · exact hab.2 X ⟨hw.symm, hxa, hxb⟩

theorem eq_of_collinear_overlap (h : Consecutive X Q) (hab : Consecutive A B)
    (hy : Sbtw ℝ (X : Point) Y (Q : Point)) (hz : Sbtw ℝ (A : Point) Y (B : Point))
    (hx : (X : Point) ∈ line[ℝ, (A : Point), (B : Point)]) : s(X, Q) = s(A, B) := by
  have hq := AffineSubspace.right_mem_of_wbtw hy.wbtw hx hz.wbtw.mem_affineSpan hy.left_ne
  have hx' := h.endpoint_of_overlap hab hy hz hx
  have hq' := h.symm.endpoint_of_overlap hab hy.symm hz hq
  rw [Sym2.eq_iff]
  grind [h.1]

theorem opposite_of_intersection (h : Consecutive X Q) (hab : Consecutive A B)
    (hy : Sbtw ℝ (X : Point) Y (Q : Point)) (hz : Sbtw ℝ (A : Point) Y (B : Point))
    (hne : s(X, Q) ≠ s(A, B)) :
    line[ℝ, (A : Point), (B : Point)].SOppSide (X : Point) (Q : Point) :=
  hy.sOppSide_of_notMem_of_mem (fun hx => hne (h.eq_of_collinear_overlap hab hy hz hx))
    hz.wbtw.mem_affineSpan

end Consecutive

namespace TerminalRefinement

variable {D : LegalDelaunay S} {t u : ℝ} {C E : S}

def crossingFractions (D : LegalDelaunay S) (X Q : S) : Set ℝ :=
  {t | t ∈ Ioo (0 : ℝ) 1 ∧ ∃ A B : S, D.graph.Adj A B ∧
    lineMap (X : Point) (Q : Point) t ∈ segment ℝ (A : Point) (B : Point)}

structure Crossing (D : LegalDelaunay S) (X Q A B : S) (t : ℝ) : Prop where
  edge : D.graph.Adj A B
  onQuery : Sbtw ℝ (X : Point) (lineMap (X : Point) (Q : Point) t) (Q : Point)
  onEdge : Sbtw ℝ (A : Point) (lineMap (X : Point) (Q : Point) t) (B : Point)

namespace Crossing

theorem of_mem_segment (h : Consecutive X Q) (ht : t ∈ Ioo (0 : ℝ) 1) (e : D.graph.Adj A B)
    (hy : lineMap (X : Point) (Q : Point) t ∈ segment ℝ (A : Point) (B : Point)) :
    Crossing D X Q A B t := by
  have hq := sbtw_lineMap_iff.mpr ⟨Subtype.coe_ne_coe.mpr h.1, ht⟩
  exact ⟨e, hq, h.sbtw_of_mem_segment hq hy⟩

variable (c : Crossing D X Q A B t)
include c

theorem fraction : t ∈ Ioo (0 : ℝ) 1 := (sbtw_lineMap_iff.mp c.onQuery).2

theorem mem : t ∈ crossingFractions D X Q :=
  ⟨c.fraction, A, B, c.edge, c.onEdge.wbtw.mem_segment⟩

theorem swap : Crossing D X Q B A t := ⟨c.edge.symm, c.onQuery, c.onEdge.symm⟩

theorem transverse (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    line[ℝ, (A : Point), (B : Point)].SOppSide (X : Point) (Q : Point) ∧
    line[ℝ, (X : Point), (Q : Point)].SOppSide (A : Point) (B : Point) := by
  have hd : s(X, Q) ≠ s(A, B) := fun he => hne ((D.graph.adj_congr_of_sym2 he).mpr c.edge)
  exact ⟨h.opposite_of_intersection (D.clear c.edge) c.onQuery c.onEdge hd,
    (D.clear c.edge).opposite_of_intersection h c.onEdge c.onQuery hd.symm⟩

theorem fraction_eq_of_mem_line (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (hu : lineMap (X : Point) (Q : Point) u ∈ line[ℝ, (A : Point), (B : Point)]) :
    t = u := by
  by_contra htu
  have hdiff := (lineMap_injective ℝ (Subtype.coe_ne_coe.mpr h.1)).ne htu
  have h₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne c.onQuery.wbtw.mem_affineSpan
    (lineMap_mem_affineSpan_pair u _ _) hdiff
  have h₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne c.onEdge.wbtw.mem_affineSpan hu hdiff
  apply (c.transverse h hne).1.left_notMem
  rw [← h₂, h₁]
  exact left_mem_affineSpan_pair _ _ _

theorem fraction_eq (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q)
    (d : Crossing D X Q C E u) (he : s(A, B) = s(C, E)) : t = u := by
  apply c.fraction_eq_of_mem_line h hne
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact d.onEdge.wbtw.mem_affineSpan
  · exact d.swap.onEdge.wbtw.mem_affineSpan

end Crossing

theorem mem_crossingFractions_iff (h : Consecutive X Q) :
    t ∈ crossingFractions D X Q ↔ ∃ A B : S, Crossing D X Q A B t := by
  constructor
  · rintro ⟨ht, A, B, e, hy⟩
    exact ⟨A, B, Crossing.of_mem_segment h ht e hy⟩
  · rintro ⟨A, B, c⟩
    exact c.mem

theorem crossingFractions_nonempty (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    (crossingFractions D X Q).Nonempty := by
  by_contra hempty
  apply hne
  refine D.maximal h ?_
  intro A B e Y hq hy
  obtain ⟨t, ht, rfl⟩ := hq.mem_image_Ioo
  exact (hempty ⟨t, ht, A, B, e, hy.wbtw.mem_segment⟩).elim

theorem crossingFractions_finite (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    (crossingFractions D X Q).Finite := by
  have he : crossingFractions D X Q = ⋃ A : S, ⋃ B : S, {t | Crossing D X Q A B t} := by
    ext t
    simp only [mem_crossingFractions_iff h, mem_iUnion, mem_ofPred_eq]
  rw [he]
  refine finite_iUnion fun A => finite_iUnion fun B => Set.Subsingleton.finite ?_
  intro t c u d
  exact Crossing.fraction_eq c h hne d rfl

structure OrderedCuts (D : LegalDelaunay S) (X Q : S) (n : ℕ) where
  pos : 0 < n
  fraction : Fin (n + 1) ↪o ℝ
  range_eq : range fraction = insert 1 (crossingFractions D X Q)

theorem exists_orderedCuts (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ n, Nonempty (OrderedCuts D X Q n) := by
  have hf := crossingFractions_finite h hne
  have hp := Finset.card_pos.mpr (hf.toFinset_nonempty.mpr (crossingFractions_nonempty h hne))
  have h1 : 1 ∉ hf.toFinset := fun hm => (lt_irrefl _) (hf.mem_toFinset.mp hm).1.2
  refine ⟨_, ⟨⟨hp, (insert 1 hf.toFinset).orderEmbOfFin (Finset.card_insert_of_notMem h1), ?_⟩⟩⟩
  rw [Finset.range_orderEmbOfFin, Finset.coe_insert, hf.coe_toFinset]

theorem disjoint_crossingFractions_iff (D : LegalDelaunay S) (X Q : S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Disjoint (Ioo a b) (crossingFractions D X Q) ↔
      ∀ ⦃A B : S⦄, D.graph.Adj A B →
        Disjoint (openSegment ℝ (lineMap (X : Point) (Q : Point) a)
          (lineMap (X : Point) (Q : Point) b)) (segment ℝ (A : Point) (B : Point)) := by
  have him := image_openSegment ℝ (lineMap (X : Point) (Q : Point)) a b
  rw [openSegment_eq_Ioo hab] at him
  constructor
  · intro hd A B e
    rw [← him, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hy
    exact disjoint_left.mp hd ht ⟨Ioo_subset_Ioo ha hb ht, A, B, e, hy⟩
  · intro hd
    rw [disjoint_left]
    rintro t ht ⟨_, A, B, e, hy⟩
    exact disjoint_left.mp (hd e) (him ▸ mem_image_of_mem _ ht) hy

namespace OrderedCuts

variable {n : ℕ} (s : OrderedCuts D X Q n)

def point (j : Fin (n + 1)) : Point := lineMap (X : Point) (Q : Point) (s.fraction j)

theorem point_injective (h : Consecutive X Q) : Function.Injective s.point :=
  (lineMap_injective ℝ (Subtype.coe_ne_coe.mpr h.1)).comp s.fraction.injective

theorem le_one (j : Fin (n + 1)) : s.fraction j ≤ 1 := by
  have hm := s.range_eq ▸ (mem_range_self (f := s.fraction) j)
  exact (mem_insert_iff.mp hm).elim Eq.le fun ht => ht.1.2.le

theorem last : s.fraction (Fin.last n) = 1 := by
  obtain ⟨j, hj⟩ : 1 ∈ range s.fraction := s.range_eq.symm ▸ mem_insert _ _
  exact le_antisymm (s.le_one _) (hj.symm.trans_le (s.fraction.monotone (Fin.le_last j)))

theorem point_last : s.point (Fin.last n) = Q := by
  rw [point, s.last, lineMap_apply_one]

theorem mem (i : Fin n) : s.fraction i.castSucc ∈ crossingFractions D X Q := by
  have hm := s.range_eq ▸ (mem_range_self (f := s.fraction) i.castSucc)
  exact (mem_insert_iff.mp hm).resolve_left
    ((s.fraction.strictMono i.castSucc_lt_last).trans_eq s.last).ne

theorem first : IsLeast (crossingFractions D X Q) (s.fraction 0) := by
  refine ⟨s.mem ⟨0, s.pos⟩, ?_⟩
  intro t ht
  obtain ⟨j, rfl⟩ : t ∈ range s.fraction := s.range_eq.symm ▸ mem_insert_of_mem 1 ht
  exact s.fraction.monotone (Fin.zero_le j)

theorem between (i : Fin n) : Wbtw ℝ (s.point i.castSucc) (s.point i.succ) (Q : Point) := by
  have hw := Wbtw.of_le_of_le (s.fraction.monotone i.castSucc_le_succ) (s.le_one i.succ)
  simpa only [point, lineMap_apply_one] using hw.map (lineMap (X : Point) (Q : Point))

theorem gap (i : Fin n) :
    Disjoint (Ioo (s.fraction i.castSucc) (s.fraction i.succ)) (crossingFractions D X Q) := by
  refine disjoint_left.mpr ?_
  intro t ht hm
  obtain ⟨j, rfl⟩ : t ∈ range s.fraction := s.range_eq.symm ▸ mem_insert_of_mem 1 hm
  exact (s.fraction.lt_iff_lt.mp ht.2).not_ge
    (Fin.castSucc_lt_iff_succ_le.mp (s.fraction.lt_iff_lt.mp ht.1))

theorem clear (i : Fin n) (e : D.graph.Adj A B) :
    Disjoint (openSegment ℝ (s.point i.castSucc) (s.point i.succ))
      (segment ℝ (A : Point) (B : Point)) :=
  (disjoint_crossingFractions_iff D X Q (s.mem i).1.1.le
    (s.fraction.strictMono Fin.castSucc_lt_succ) (s.le_one i.succ)).mp (s.gap i) e

theorem first_clear (e : D.graph.Adj A B) :
    Disjoint (openSegment ℝ (X : Point) (s.point 0)) (segment ℝ (A : Point) (B : Point)) := by
  have ht : s.fraction 0 ∈ Ioo (0 : ℝ) 1 := s.first.1.1
  have hd : Disjoint (Ioo 0 (s.fraction 0)) (crossingFractions D X Q) :=
    disjoint_left.mpr fun _ hu hm => hu.2.not_ge (s.first.2 hm)
  simpa only [point, lineMap_apply_zero] using
    (disjoint_crossingFractions_iff D X Q le_rfl ht.1 ht.2.le).mp hd e

end OrderedCuts

theorem exists_first_crossing (h : Consecutive X Q) (hne : ¬ D.graph.Adj X Q) :
    ∃ (t : ℝ) (A B : S), Crossing D X Q A B t ∧ IsLeast (crossingFractions D X Q) t ∧
      ∀ ⦃C E : S⦄, D.graph.Adj C E →
        Disjoint (openSegment ℝ (X : Point) (lineMap (X : Point) (Q : Point) t))
          (segment ℝ (C : Point) (E : Point)) := by
  obtain ⟨n, ⟨s⟩⟩ := exists_orderedCuts h hne
  obtain ⟨A, B, c⟩ := (mem_crossingFractions_iff h).mp s.first.1
  exact ⟨_, A, B, c, s.first, fun _ _ e => s.first_clear e⟩

end TerminalRefinement

end DelaunayDirect
