module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourneyContacts
import DelaunayDirect.UpperDirect.TerminalCyclicTransfer

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment

open Set AffineMap TerminalRefinement

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j k : Fin (n + 1)} {r : Fin n}
  {p : Fin (n + 2) → ℂ} {x y : D.boundary.Vertex}

theorem ShortestJourney.transitDet_sub (h : D.ShortestJourney i j p)
    (ho : D.InteriorMarks i j p) {a b : Fin (n + 2)}
    (ha : a ∈ Icc i.castSucc j.succ) (hb : b ∈ Icc i.castSucc j.succ) (V : ℂ) :
    transitDet (p b - p a) V =
      (journeyFraction i j p b - journeyFraction i j p a) *
        transitDet (p j.succ - p i.castSucc) V := by
  rw [← (h.journeyFraction_spec ho hb).2, ← (h.journeyFraction_spec ho ha).2,
    lineMap_apply_module', lineMap_apply_module', add_sub_add_right_eq_sub, ← sub_smul]
  simp only [transitDet, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_assoc, mul_sub]

theorem ShortestJourney.neighbors_along_of_parallel (h : D.ShortestJourney i j p)
    (ho : D.InteriorMarks i j p) (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (ht : transitDet (p j.succ - p i.castSucc) ((D.separator r).U - (D.separator r).L) = 0) :
    segment ℝ (p r.castSucc.castSucc) (p r.succ.succ) ⊆
      segment ℝ (D.separator r).L (D.separator r).U := by
  have hp := h.restrict hi r.castSucc_le_succ hj
  have hl := Fin.castSucc_le_castSucc_iff.mpr hi
  have hr := Fin.succ_le_succ_iff.mpr hj
  have hm := (Fin.castSucc_lt_succ_iff.mpr r.castSucc_le_succ).le
  rw [D.segment_subset_separator_iff r hp.start_mem hp.end_mem,
    h.transitDet_sub ho ⟨hl, hm.trans hr⟩ ⟨hl.trans hm, hr⟩, ht, mul_zero]

theorem InteriorMarks.end_cells_of_along (ho : D.InteriorMarks i j p)
    (hi : i ≤ r.castSucc) (hj : r.succ ≤ j)
    (hs : segment ℝ (p r.castSucc.castSucc) (p r.succ.succ) ⊆
      segment ℝ (D.separator r).L (D.separator r).U) :
    i = r.castSucc ∧ j = r.succ := by
  constructor
  · refine hi.eq_or_lt.resolve_right fun hlt => ?_
    have hx := hs (left_mem_segment ℝ _ _)
    rw [← (D.exit_endpoints r).1, ← (D.exit_endpoints r).2] at hx
    let A := D.cell r.castSucc
    exact Set.disjoint_left.mp
      (A.ordered.openSide_disjoint_side A.center A.radius_pos A.size A.entry_ne_exit)
      (ho.mem_open_entry hlt (r.castSucc_le_succ.trans hj)) hx
  · symm
    refine hj.eq_or_lt.resolve_right fun hlt => ?_
    have hy := hs (right_mem_segment ℝ _ _)
    rw [segment_symm, ← (D.entry_endpoints r).1, ← (D.entry_endpoints r).2] at hy
    let B := D.cell r.succ
    exact Set.disjoint_left.mp
      (B.ordered.openSide_disjoint_side B.center B.radius_pos B.size B.entry_ne_exit.symm)
      (ho.mem_open_exit (hi.trans r.castSucc_le_succ) hlt) hy

theorem mem_sideMap_iff (hx : x ∈ range (D.vertexMap k)) (a : (D.cell k).Vertex) :
    x ∈ D.sideMap k a ↔
      D.develop x ∈ segment ℝ ((D.cell k).vertex a) ((D.cell k).vertex (a + 1)) := by
  obtain ⟨b, rfl⟩ := hx
  rw [sideMap, Sym2.mem_iff, D.develop_vertexMap,
    (D.cell k).vertex_mem_segment_iff b ((D.cell k).vertex_mem _) ((D.cell k).vertex_mem _)]
  simp only [(D.vertexMap_injective k).eq_iff, (D.cell k).vertex_injective.eq_iff]

namespace ShortestCornerJourney

variable (h : D.ShortestCornerJourney i j p x y)
include h

theorem segment_eq_of_joiningSide (he : s(x, y) = D.boundary.joiningSide r) :
    segment ℝ (p i.castSucc) (p j.succ) = segment ℝ (D.separator r).L (D.separator r).U := by
  rw [h.start_eq, h.end_eq, segment_eq_of_pair D.develop he,
    D.develop_joinLower, D.develop_joinUpper]

variable (ho : D.InteriorMarks i j p)
include ho

theorem d_H_eq_journeyLength_of_joiningSide (he : s(x, y) = D.boundary.joiningSide r) :
    D.boundary.d_H D.develop x y = journeyLength i j p := by
  have hadj := (D.boundary.adj_iff x y).mpr (he ▸ D.boundary.joiningSide_mem_edges r)
  rw [D.boundary.d_H_eq_dist_of_adj D.develop hadj, h.toShortestJourney.journeyLength_eq_dist ho,
    h.start_eq, h.end_eq]

variable (hne : p i.castSucc ≠ p j.succ)
include hne

theorem tangency_iff (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    transitDet (p j.succ - p i.castSucc) ((D.separator r).U - (D.separator r).L) = 0 ↔
      i = r.castSucc ∧ j = r.succ ∧ s(x, y) = D.boundary.joiningSide r := by
  constructor
  · intro ht
    have hs := h.toShortestJourney.neighbors_along_of_parallel ho hi hj ht
    obtain ⟨rfl, rfl⟩ := ho.end_cells_of_along hi hj hs
    have hxy : x ≠ y := fun e =>
      hne (h.start_eq.trans ((congrArg D.develop e).trans h.end_eq.symm))
    refine ⟨rfl, rfl, ((Sym2.mem_and_mem_iff hxy).mp ⟨?_, ?_⟩).symm⟩
    · rw [← D.sideMap_exit, mem_sideMap_iff h.start_incident, (D.exit_endpoints r).1,
        (D.exit_endpoints r).2, ← h.start_eq]
      exact hs (left_mem_segment ℝ _ _)
    · rw [← D.sideMap_entry, mem_sideMap_iff h.end_incident, (D.entry_endpoints r).1,
        (D.entry_endpoints r).2, segment_symm, ← h.end_eq]
      exact hs (right_mem_segment ℝ _ _)
  · rintro ⟨rfl, rfl, he⟩
    exact (D.segment_subset_separator_iff r h.start_mem h.end_mem).mp
      (h.segment_eq_of_joiningSide he).subset

end ShortestCornerJourney

def TransverseMarks (D : AuxiliaryDevelopment n) (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : Prop :=
  ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j →
    TransverseCrossing (p i.castSucc) (p j.succ) (D.separator r).L (D.separator r).U
      (journeyFraction i j p r.castSucc.succ)

namespace ShortestCornerJourney

variable (h : D.ShortestCornerJourney i j p x y) (ho : D.InteriorMarks i j p)
  (hne : p i.castSucc ≠ p j.succ)
include h ho hne

theorem transverseCrossing_iff (hi : i ≤ r.castSucc) (hj : r.succ ≤ j) :
    TransverseCrossing (p i.castSucc) (p j.succ) (D.separator r).L (D.separator r).U
      (journeyFraction i j p r.castSucc.succ) ↔
      ¬ (i = r.castSucc ∧ j = r.succ ∧ s(x, y) = D.boundary.joiningSide r) := by
  rw [← h.tangency_iff ho hne hi hj]
  have ha := internal_cut_mem hi hj
  refine ⟨fun hc => hc.transverse, fun hd => ⟨h.journeyFraction_mem_Ioo ho hne ha, ?_, hd⟩⟩
  rw [(h.toShortestJourney.journeyFraction_spec ho (Ioo_subset_Icc_self ha)).2]
  exact ho r hi hj

theorem tangency_or_transverse :
    (∃ r : Fin n, i = r.castSucc ∧ j = r.succ ∧ s(x, y) = D.boundary.joiningSide r ∧
      segment ℝ (p i.castSucc) (p j.succ) = segment ℝ (D.separator r).L (D.separator r).U ∧
      D.boundary.d_H D.develop x y = journeyLength i j p) ∨
    (StrictMonoOn (journeyFraction i j p) (Icc i.castSucc j.succ) ∧ D.TransverseMarks i j p) := by
  by_cases ht : D.TransverseMarks i j p
  · exact Or.inr ⟨h.strictMonoOn_journeyFraction ho hne, ht⟩
  simp only [TransverseMarks, not_forall] at ht
  obtain ⟨r, hi, hj, hc⟩ := ht
  rw [h.transverseCrossing_iff ho hne hi hj, not_not] at hc
  obtain ⟨hl, hr, he⟩ := hc
  exact Or.inl ⟨r, hl, hr, he, h.segment_eq_of_joiningSide he,
    h.d_H_eq_journeyLength_of_joiningSide ho he⟩

omit ho hne in
theorem d_H_le_of_transverse_portions {C : ℝ} (hC : 1 ≤ C)
    (bound : ∀ ⦃k l : Fin (n + 1)⦄, i ≤ k → l ≤ j → ∀ ⦃u v : D.boundary.Vertex⦄,
      D.ShortestCornerJourney k l p u v → D.InteriorMarks k l p → p k.castSucc ≠ p l.succ →
        D.TransverseMarks k l p →
          D.boundary.d_H D.develop u v ≤ C * dist (p k.castSucc) (p l.succ)) :
    D.boundary.d_H D.develop x y ≤ C * journeyLength i j p := by
  apply h.d_H_le_of_nonconstant_portions
  intro k l hik hlj u v g hm hn
  rcases g.tangency_or_transverse hm hn with ⟨_, _, _, _, _, hd⟩ | ⟨_, ht⟩
  · rw [hd, g.toShortestJourney.journeyLength_eq_dist hm]
    exact le_mul_of_one_le_left dist_nonneg hC
  · exact bound hik hlj g hm hn ht

end ShortestCornerJourney

end DelaunayDirect.SaturatedPrice.AuxiliaryDevelopment
