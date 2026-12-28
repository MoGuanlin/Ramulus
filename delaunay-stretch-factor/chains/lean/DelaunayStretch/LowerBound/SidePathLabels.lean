module

public import DelaunayStretch.LowerBound.SidePathExterior
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Topology.Order.Compact

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain.SidePathLimit
open Set AffineMap

variable {R : ODERootData} {C : LowerNumericCertificate R} {n : ℕ} {hn : 0 < n}
  (γ : SidePathLimit C hn) {c d s t : ℝ}

def visitTimes : Set ℝ := Icc 0 (sideLiminf C n) ∩ γ.curve ⁻¹' excursionSet C hn

theorem mem_visitTimes_iff :
    t ∈ γ.visitTimes ↔ t ∈ Icc 0 (sideLiminf C n) ∧ γ.curve t ∈ excursionSet C hn :=
  Iff.rfl

theorem isClosed_visitTimes : IsClosed γ.visitTimes := by
  have hc := γ.lipschitzOnWith.continuousOn.mono
    (Icc_subset_Icc_right (sideLiminf_mem_Ioo C hn).2.le)
  exact hc.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_excursionSet C hn).isClosed

theorem isCompact_visitTimes : IsCompact γ.visitTimes :=
  isCompact_Icc.of_isClosed_subset γ.isClosed_visitTimes inter_subset_left

@[simp] theorem zero_mem_visitTimes : 0 ∈ γ.visitTimes := by
  rw [mem_visitTimes_iff, curve_zero]
  exact ⟨left_mem_Icc.mpr (sideLiminf_mem_Ioo C hn).1.le,
    railCurve_subset_excursionSet C hn (pos_tag_mem_railCurve C 0 .upper)⟩

@[simp] theorem arrival_mem_visitTimes : sideLiminf C n ∈ γ.visitTimes := by
  rw [mem_visitTimes_iff, curve_arrival]
  exact ⟨right_mem_Icc.mpr (sideLiminf_mem_Ioo C hn).1.le,
    railCurve_subset_excursionSet C hn (Or.inl (Or.inr (rightTerminal_mem_rightRail C n .upper)))⟩

def prevVisit (t : ℝ) : ℝ := sSup (γ.visitTimes ∩ Iic t)

def nextVisit (t : ℝ) : ℝ := sInf (γ.visitTimes ∩ Ici t)

theorem isGreatest_prevVisit (ht : 0 ≤ t) :
    IsGreatest (γ.visitTimes ∩ Iic t) (γ.prevVisit t) :=
  (γ.isCompact_visitTimes.inter_right isClosed_Iic).isGreatest_sSup
    ⟨0, γ.zero_mem_visitTimes, ht⟩

theorem isLeast_nextVisit (ht : t ≤ sideLiminf C n) :
    IsLeast (γ.visitTimes ∩ Ici t) (γ.nextVisit t) :=
  (γ.isCompact_visitTimes.inter_right isClosed_Ici).isLeast_sInf
    ⟨sideLiminf C n, γ.arrival_mem_visitTimes, ht⟩

theorem prevVisit_of_mem (ht : t ∈ γ.visitTimes) : γ.prevVisit t = t :=
  (γ.isGreatest_prevVisit ht.1.1).unique ⟨⟨ht, le_rfl⟩, fun _ hu => hu.2⟩

theorem nextVisit_of_mem (ht : t ∈ γ.visitTimes) : γ.nextVisit t = t :=
  (γ.isLeast_nextVisit ht.1.2).unique ⟨⟨ht, le_rfl⟩, fun _ hu => hu.2⟩

structure IsGap (c d : ℝ) : Prop where
  left_mem : c ∈ γ.visitTimes
  right_mem : d ∈ γ.visitTimes
  lt : c < d
  no_visit : ∀ ⦃t⦄, t ∈ Ioo c d → t ∉ γ.visitTimes

theorem gap_of_notMem_visitTimes (ht : t ∈ Icc 0 (sideLiminf C n)) (he : t ∉ γ.visitTimes) :
    γ.IsGap (γ.prevVisit t) (γ.nextVisit t) ∧ t ∈ Ioo (γ.prevVisit t) (γ.nextVisit t) := by
  have hp := γ.isGreatest_prevVisit ht.1
  have hq := γ.isLeast_nextVisit ht.2
  have hl : γ.prevVisit t < t := lt_of_le_of_ne hp.1.2 fun h => he (h ▸ hp.1.1)
  have hr : t < γ.nextVisit t := lt_of_le_of_ne hq.1.2 fun h => he (h.symm ▸ hq.1.1)
  refine ⟨⟨hp.1.1, hq.1.1, hl.trans hr, ?_⟩, hl, hr⟩
  intro s hs hv
  rcases le_total s t with h | h
  · exact hs.1.not_ge (hp.2 ⟨hv, h⟩)
  · exact hs.2.not_ge (hq.2 ⟨hv, h⟩)

namespace IsGap

variable {γ} (hg : γ.IsGap c d)

include hg

theorem Icc_subset : Icc c d ⊆ Icc 0 (sideLiminf C n) :=
  Icc_subset_Icc hg.left_mem.1.1 hg.right_mem.1.2

theorem mapsTo_compl : MapsTo γ.curve (Ioo c d) (excursionSet C hn)ᶜ :=
  fun _ ht hF => hg.no_visit ht ⟨hg.Icc_subset (Ioo_subset_Icc_self ht), hF⟩

theorem endpoints (ht : t ∈ Ioo c d) : γ.prevVisit t = c ∧ γ.nextVisit t = d := by
  have hm := hg.Icc_subset (Ioo_subset_Icc_self ht)
  refine ⟨(γ.isGreatest_prevVisit hm.1).unique ⟨⟨hg.left_mem, ht.1.le⟩, ?_⟩,
    (γ.isLeast_nextVisit hm.2).unique ⟨⟨hg.right_mem, ht.2.le⟩, ?_⟩⟩
  · intro s hs
    exact le_of_not_gt fun h => hg.no_visit ⟨h, lt_of_le_of_lt hs.2 ht.2⟩ hs.1
  · intro s hs
    exact le_of_not_gt fun h => hg.no_visit ⟨lt_of_lt_of_le ht.1 hs.2, h⟩ hs.1

end IsGap

def pathLabel (t : ℝ) : ℝ :=
  lineMap (excursionLabel C hn (γ.curve (γ.prevVisit t)))
    (excursionLabel C hn (γ.curve (γ.nextVisit t)))
    ((t - γ.prevVisit t) / (γ.nextVisit t - γ.prevVisit t))

theorem pathLabel_of_mem (ht : t ∈ γ.visitTimes) :
    γ.pathLabel t = excursionLabel C hn (γ.curve t) := by
  rw [pathLabel, γ.prevVisit_of_mem ht, γ.nextVisit_of_mem ht, lineMap_same_apply]

@[simp] theorem pathLabel_zero : γ.pathLabel 0 = 0 := by
  rw [γ.pathLabel_of_mem γ.zero_mem_visitTimes, curve_zero, excursionLabel_leftTerminal]

@[simp] theorem pathLabel_arrival : γ.pathLabel (sideLiminf C n) = (twoWingChain C n).P := by
  rw [γ.pathLabel_of_mem γ.arrival_mem_visitTimes, curve_arrival, excursionLabel_rightTerminal]

namespace IsGap

variable {γ} (hg : γ.IsGap c d)

include hg

theorem pathLabel_eq (ht : t ∈ Icc c d) :
    γ.pathLabel t = lineMap (γ.pathLabel c) (γ.pathLabel d) ((t - c) / (d - c)) := by
  rcases ht.1.eq_or_lt with h | hl
  · subst t
    rw [sub_self, zero_div, lineMap_apply_zero]
  rcases ht.2.eq_or_lt with h | hr
  · subst t
    rw [div_self (sub_ne_zero.mpr hg.lt.ne'), lineMap_apply_one]
  obtain ⟨hp, hq⟩ := hg.endpoints ⟨hl, hr⟩
  rw [γ.pathLabel_of_mem hg.left_mem, γ.pathLabel_of_mem hg.right_mem, pathLabel, hp, hq]

theorem pathLabel_sub (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) :
    γ.pathLabel s - γ.pathLabel t = (s - t) * slope γ.pathLabel c d := by
  rw [hg.pathLabel_eq hs, hg.pathLabel_eq ht, lineMap_apply_ring', lineMap_apply_ring',
    add_sub_add_right_eq_sub, ← sub_mul, ← sub_div, sub_sub_sub_cancel_right,
    div_mul_eq_mul_div, mul_div_assoc, slope_def_field]

theorem abs_slope_pathLabel_le (hn₂ : 2 ≤ n) : |slope γ.pathLabel c d| ≤ 1 := by
  have hpos := sub_pos.mpr hg.lt
  rw [slope_def_field, abs_div, abs_of_pos hpos, div_le_one hpos, abs_sub_comm,
    γ.pathLabel_of_mem hg.left_mem, γ.pathLabel_of_mem hg.right_mem]
  exact γ.abs_excursionLabel_sub_le_of_gap hn₂ hg.left_mem.1.1 hg.lt
    (hg.right_mem.1.2.trans (sideLiminf_mem_Ioo C hn).2.le) hg.mapsTo_compl
    hg.left_mem.2 hg.right_mem.2

theorem dist_pathLabel_le (hn₂ : 2 ≤ n) (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) :
    dist (γ.pathLabel s) (γ.pathLabel t) ≤ dist s t := by
  rw [Real.dist_eq, Real.dist_eq, hg.pathLabel_sub hs ht, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg.abs_slope_pathLabel_le hn₂)

end IsGap

theorem exists_visit_between (hn₂ : 2 ≤ n) (ht : t ∈ γ.visitTimes)
    (hs : s ∈ Icc 0 (sideLiminf C n)) :
    ∃ r ∈ γ.visitTimes, r ∈ uIcc t s ∧ dist (γ.pathLabel r) (γ.pathLabel s) ≤ dist r s := by
  by_cases he : s ∈ γ.visitTimes
  · exact ⟨s, he, right_mem_uIcc, by simp⟩
  obtain ⟨hg, hi⟩ := γ.gap_of_notMem_visitTimes hs he
  have hm := Ioo_subset_Icc_self hi
  rcases le_total t s with h | h
  · exact ⟨_, hg.left_mem, mem_uIcc_of_le ((γ.isGreatest_prevVisit hs.1).2 ⟨ht, h⟩) hi.1.le,
      hg.dist_pathLabel_le hn₂ (left_mem_Icc.mpr hg.lt.le) hm⟩
  · exact ⟨_, hg.right_mem, mem_uIcc_of_ge hi.2.le ((γ.isLeast_nextVisit hs.2).2 ⟨ht, h⟩),
      hg.dist_pathLabel_le hn₂ (right_mem_Icc.mpr hg.lt.le) hm⟩

end DelaunayStretch.LowerBound.TwoWingChain.SidePathLimit
