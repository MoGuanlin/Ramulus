module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourney
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryHinges
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryNormalization
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set AffineMap TerminalRefinement

variable {A B X Y Z : ℂ}

theorem isMinOn_line_of_openSegment {f : ℂ → ℝ} (hf : ConvexOn ℝ univ f)
    (hz : Z ∈ openSegment ℝ A B) (hm : IsMinOn f (segment ℝ A B) Z) :
    IsMinOn f (line[ℝ, A, B] : Set ℂ) Z := by
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have h : IsMinOn (f ∘ lineMap A B) (Icc (0 : ℝ) 1) t :=
    hm.comp_of_mapsTo (fun _ hu => lineMap_mem_segment ℝ A B hu) rfl
  have hc : ConvexOn ℝ univ (f ∘ lineMap A B) := hf.comp_affineMap _
  have hall := IsMinOn.of_isLocalMin_of_convex_univ (h.isLocalMin (Icc_mem_nhds ht.1 ht.2)) hc
  refine isMinOn_iff.mpr fun W hw => ?_
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hw
  exact hall u

theorem isMinOn_line_dist_add_dist_iff (hop : line[ℝ, A, B].WOppSide X Y) :
    IsMinOn (fun W => dist X W + dist W Y) (line[ℝ, A, B] : Set ℂ) Z ↔ Wbtw ℝ X Z Y := by
  constructor
  · intro hm
    obtain ⟨W, hw, hb⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.mp hop
    exact dist_add_dist_eq_iff.mp (le_antisymm
      ((isMinOn_iff.mp hm W hw).trans_eq hb.dist_add_dist) (dist_triangle _ _ _))
  · exact fun hb => isMinOn_iff.mpr fun W _ => hb.dist_add_dist.trans_le (dist_triangle X W Y)

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ}

theorem journeyLength_pair (r : Fin n) (p : Fin (n + 2) → ℂ) :
    journeyLength r.castSucc r.succ p =
      dist (p r.castSucc.castSucc) (p r.castSucc.succ) +
      dist (p r.castSucc.succ) (p r.succ.succ) := by
  rw [journeyLength_split (r := r) le_rfl le_rfl, journeyLength_singleton,
    journeyLength_singleton, Fin.succ_castSucc]

theorem internal_cut_mem (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    r.castSucc.succ ∈ Ioo i.castSucc j.succ :=
  ⟨Fin.castSucc_lt_succ_iff.mpr hi, Fin.castSucc_lt_succ_iff.mpr hj⟩

namespace Journey

variable (h : D.Journey i j p) (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
include h hi hj

theorem mem_separator :
    p r.castSucc.succ ∈ segment ℝ (D.separator r).L (D.separator r).U := by
  rw [← D.closedCut_internal]
  exact h.mark_mem _ (internal_cut_mem hi hj)

theorem mem_openSeparator_of_ne (hl : p r.castSucc.succ ≠ (D.separator r).L)
    (hu : p r.castSucc.succ ≠ (D.separator r).U) :
    p r.castSucc.succ ∈ openSegment ℝ (D.separator r).L (D.separator r).U :=
  mem_openSegment_of_ne_left_right hl.symm hu.symm (h.mem_separator hi hj)

theorem update_mark (hz : Z ∈ segment ℝ (D.separator r).L (D.separator r).U) :
    D.Journey i j (Function.update p r.castSucc.succ Z) := by
  have hc := internal_cut_mem hi hj
  refine ⟨h.le, ?_, ?_, fun a ha => ?_⟩
  · rw [Function.update_of_ne hc.1.ne]
    exact h.start_mem
  · rw [Function.update_of_ne hc.2.ne']
    exact h.end_mem
  · by_cases he : a = r.castSucc.succ
    · subst a
      rwa [Function.update_self, D.closedCut_internal]
    · rw [Function.update_of_ne he]
      exact h.mark_mem a ha

end Journey

namespace ShortestJourney

variable (h : D.ShortestJourney i j p) (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
include h hi hj

theorem isMinOn_separator :
    IsMinOn (fun Z => dist (p r.castSucc.castSucc) Z + dist Z (p r.succ.succ))
      (segment ℝ (D.separator r).L (D.separator r).U) (p r.castSucc.succ) := by
  refine isMinOn_iff.mpr fun Z hz => ?_
  have hp := h.restrict hi r.castSucc_le_succ hj
  have hq := hp.toJourney.update_mark le_rfl le_rfl hz
  have hc := internal_cut_mem (r := r) le_rfl le_rfl
  have hm := hp.minimal hq (Function.update_of_ne hc.1.ne _ _)
    (Function.update_of_ne hc.2.ne' _ _)
  rwa [journeyLength_pair, journeyLength_pair, Function.update_self,
    Function.update_of_ne hc.1.ne, Function.update_of_ne hc.2.ne'] at hm

variable (hz : p r.castSucc.succ ∈ openSegment ℝ (D.separator r).L (D.separator r).U)
include hz

theorem isMinOn_separator_line :
    IsMinOn (fun Z => dist (p r.castSucc.castSucc) Z + dist Z (p r.succ.succ))
      (line[ℝ, (D.separator r).L, (D.separator r).U] : Set ℂ) (p r.castSucc.succ) := by
  refine isMinOn_line_of_openSegment ?_ hz (h.isMinOn_separator hi hj)
  simp_rw [dist_comm (p r.castSucc.castSucc)]
  exact (convexOn_univ_dist _).add (convexOn_univ_dist _)

theorem wbtw_of_openSegment :
    Wbtw ℝ (p r.castSucc.castSucc) (p r.castSucc.succ) (p r.succ.succ) := by
  have hp := h.restrict hi r.castSucc_le_succ hj
  exact (isMinOn_line_dist_add_dist_iff (D.wOppSide_hulls r hp.start_mem hp.end_mem)).mp
    (h.isMinOn_separator_line hi hj hz)

end ShortestJourney

theorem segment_subset_separator_iff (D : AuxiliaryDevelopment n) (r : Fin n)
    (hx : X ∈ (D.cell r.castSucc).hull) (hy : Y ∈ (D.cell r.succ).hull) :
    segment ℝ X Y ⊆ segment ℝ (D.separator r).L (D.separator r).U ↔
      transitDet (Y - X) ((D.separator r).U - (D.separator r).L) = 0 := by
  have area (A B : ℂ) : transitDet (Y - X) (B - A) = sideDet A B X - sideDet A B Y := by
    simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
    ring
  rw [area, sub_eq_zero]
  constructor
  · intro hs
    have zero {W : ℂ} (hw : W ∈ segment ℝ X Y) :=
      sideDet_eq_zero_of_mem_line (mem_segment_iff_wbtw.mp (hs hw)).mem_affineSpan
    exact (zero (left_mem_segment ℝ X Y)).trans (zero (right_mem_segment ℝ X Y)).symm
  · intro he
    have hzero := le_antisymm (he.trans_le (D.sideDet_nonpos_of_mem_entry_cell r hy))
      (D.sideDet_nonneg_of_mem_exit_cell r hx)
    have hl := (D.separator r).mem_line_iff_sideDet_eq_zero.mpr hzero
    have hr := (D.separator r).mem_line_iff_sideDet_eq_zero.mpr (he.symm.trans hzero)
    apply (convex_segment _ _).segment_subset
    · rw [← (D.exit_endpoints r).1, ← (D.exit_endpoints r).2] at hl ⊢
      exact (D.cell r.castSucc).mem_side_of_mem_line _ hx hl
    · rw [AffineSubspace.affineSpan_pair_comm] at hr
      rw [segment_symm]
      rw [← (D.entry_endpoints r).1, ← (D.entry_endpoints r).2] at hr ⊢
      exact (D.cell r.succ).mem_side_of_mem_line _ hy hr

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
