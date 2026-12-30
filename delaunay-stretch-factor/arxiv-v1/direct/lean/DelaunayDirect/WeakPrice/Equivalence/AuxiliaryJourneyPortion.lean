module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryJourneyStraight
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set AffineMap

namespace TerminalRefinement.Ordered

variable {n : ℕ} {θ : Fin (n + 1) → ℝ} {ρ : ℝ} {i j : Fin (n + 1)}
  (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (hn : 3 ≤ n + 1) (hij : i ≠ j)
include hθ hρ hn hij

theorem sideDet_pos_of_mem_openSide {X : ℂ}
    (hx : X ∈ openSegment ℝ (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1)))) :
    0 < sideDet (circleMap c ρ (θ j)) (circleMap c ρ (θ (j + 1))) X := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [sideDet_lineMap]
  have h k := hθ.sideDet_nonneg c hρ j (vertex_mem_polygonHull c ρ θ k)
  by_cases he : i = j + 1
  · have hne : i + 1 ≠ j := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_add_one, Fin.val_last] at he ⊢
      split_ifs at * <;> omega
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (h i))
      (mul_pos ht.1 (hθ.sideDet_pos c hρ hne (fun e => hij (add_right_cancel e))))
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (hθ.sideDet_pos c hρ hij he))
      (mul_nonneg ht.1.le (h (i + 1)))

theorem openSide_disjoint_side :
    Disjoint (openSegment ℝ (circleMap c ρ (θ i)) (circleMap c ρ (θ (i + 1))))
      (segment ℝ (circleMap c ρ (θ j)) (circleMap c ρ (θ (j + 1)))) := by
  refine Set.disjoint_left.mpr fun X hx hy => ?_
  exact (hθ.sideDet_pos_of_mem_openSide c hρ hn hij hx).ne'
    (sideDet_eq_zero_of_mem_line (mem_segment_iff_wbtw.mp hy).mem_affineSpan)

end TerminalRefinement.Ordered

namespace SaturatedPrice.AuxiliaryDevelopment

variable {n : ℕ} {D : AuxiliaryDevelopment n} {i j k l : Fin (n + 1)}
  {p : Fin (n + 2) → ℂ} {a b c : Fin (n + 2)}

def InteriorMarks (D : AuxiliaryDevelopment n) (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) : Prop :=
  ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j →
    p r.castSucc.succ ∈ openSegment ℝ (D.separator r).L (D.separator r).U

theorem Journey.interiorMarks_iff (h : D.Journey i j p) :
    D.InteriorMarks i j p ↔ ∀ r : Fin n, i ≤ r.castSucc → r.succ ≤ j →
      p r.castSucc.succ ≠ (D.separator r).L ∧ p r.castSucc.succ ≠ (D.separator r).U := by
  constructor
  · intro ho r hi hj
    have hz := ho r hi hj
    rw [openSegment_eq_image_lineMap] at hz
    exact (sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨hz, (D.separator r).ne⟩).2
  · intro hn r hi hj
    exact h.mem_openSeparator_of_ne hi hj (hn r hi hj).1 (hn r hi hj).2

namespace InteriorMarks

variable (ho : D.InteriorMarks i j p)
include ho

theorem mem_open_entry (hi : i < k) (hj : k ≤ j) :
    p k.castSucc ∈ openSegment ℝ ((D.cell k).vertex (D.cell k).entry)
      ((D.cell k).vertex ((D.cell k).entry + 1)) := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
  · exact (hi.not_ge (Fin.zero_le _)).elim
  rw [(D.entry_endpoints r).1, (D.entry_endpoints r).2, openSegment_symm]
  exact ho r (Fin.le_castSucc_iff.mpr hi) hj

theorem mem_open_exit (hi : i ≤ k) (hj : k < j) :
    p k.succ ∈ openSegment ℝ ((D.cell k).vertex (D.cell k).exit)
      ((D.cell k).vertex ((D.cell k).exit + 1)) := by
  rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
  · rw [(D.exit_endpoints r).1, (D.exit_endpoints r).2]
    exact ho r hi (Fin.castSucc_lt_iff_succ_le.mp hj)
  · exact (hj.not_ge j.le_last).elim

theorem piece_pos (hi : i < k) (hj : k < j) : 0 < dist (p k.castSucc) (p k.succ) := by
  have hd := (D.cell k).ordered.openSide_disjoint_side (D.cell k).center (D.cell k).radius_pos
    (D.cell k).size (D.cell k).entry_ne_exit
  refine dist_pos.mpr fun he => ?_
  have hx := ho.mem_open_entry hi hj.le
  rw [he] at hx
  exact Set.disjoint_left.mp hd hx (openSegment_subset_segment ℝ _ _ (ho.mem_open_exit hi.le hj))

end InteriorMarks

namespace ShortestJourney

variable (h : D.ShortestJourney i j p) (ho : D.InteriorMarks i j p)
include h ho

theorem wbtw_piece (hi : i ≤ k) (hj : k ≤ j) :
    Wbtw ℝ (p i.castSucc) (p k.castSucc) (p k.succ) := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl := hi.antisymm (Fin.zero_le _)
    exact wbtw_self_left _ _ _
  | succ r ih =>
    rcases hi.eq_or_lt with rfl | hlt
    · exact wbtw_self_left _ _ _
    have hr := Fin.le_castSucc_iff.mpr hlt
    have hb := h.wbtw_of_openSegment hr hj (ho r hr hj)
    rcases hr.eq_or_lt with he | hmid
    · rw [he]
      exact hb
    have hrj := r.castSucc_lt_succ.trans_le hj
    exact (ih hr hrj.le).trans_expand_right hb (dist_pos.mp (ho.piece_pos hmid hrj))

theorem wbtw_from_start (ha : i.castSucc ≤ a) (hab : a ≤ b) (hb : b ≤ j.succ) :
    Wbtw ℝ (p i.castSucc) (p a) (p b) := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl := hab.antisymm (Fin.zero_le _)
    exact wbtw_self_right _ _ _
  | succ k ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact wbtw_self_right _ _ _
    have hak := Fin.le_castSucc_iff.mpr hlt
    have hk := Fin.castSucc_le_castSucc_iff.mp (ha.trans hak)
    exact (h.wbtw_piece ho hk (Fin.succ_le_succ_iff.mp hb)).trans_left
      (ih hak (k.castSucc_le_succ.trans hb))

theorem wbtw_of_le (ha : i.castSucc ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ j.succ) :
    Wbtw ℝ (p a) (p b) (p c) :=
  (h.wbtw_from_start ho (ha.trans hab) hbc hc).trans_left_right
    (h.wbtw_from_start ho ha hab (hbc.trans hc))

theorem journeyLength_subblock_eq_dist (hik : i ≤ k) (hkl : k ≤ l) (hlj : l ≤ j) :
    journeyLength k l p = dist (p k.castSucc) (p l.succ) := by
  have ht := Fin.sum_Icc_sub hkl (fun a => dist (p k.castSucc) (p a))
  rw [dist_self, sub_zero] at ht
  rw [← ht]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hkm, hml⟩ := Finset.mem_Icc.mp hm
  have hb := h.wbtw_of_le ho (Fin.castSucc_le_castSucc_iff.mpr hik)
    (Fin.castSucc_le_castSucc_iff.mpr hkm) m.castSucc_le_succ
    (Fin.succ_le_succ_iff.mpr (hml.trans hlj))
  rw [← hb.dist_add_dist, add_sub_cancel_left]

theorem journeyLength_eq_dist :
    journeyLength i j p = dist (p i.castSucc) (p j.succ) :=
  h.journeyLength_subblock_eq_dist ho le_rfl h.le le_rfl

end ShortestJourney

def journeyFraction (i j : Fin (n + 1)) (p : Fin (n + 2) → ℂ) (a : Fin (n + 2)) : ℝ :=
  dist (p i.castSucc) (p a) / dist (p i.castSucc) (p j.succ)

namespace ShortestJourney

variable (h : D.ShortestJourney i j p) (ho : D.InteriorMarks i j p)
include h ho

theorem journeyFraction_spec (ha : a ∈ Icc i.castSucc j.succ) :
    journeyFraction i j p a ∈ Icc (0 : ℝ) 1 ∧
      lineMap (p i.castSucc) (p j.succ) (journeyFraction i j p a) = p a := by
  have hb := h.wbtw_from_start ho ha.1 ha.2 le_rfl
  by_cases he : p i.castSucc = p j.succ
  · rw [he, wbtw_self_iff] at hb
    simp [journeyFraction, he, hb]
  obtain ⟨t, ht, ht'⟩ := hb
  have hf : journeyFraction i j p a = t := by
    rw [journeyFraction, ← ht', dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1,
      mul_div_cancel_right₀ _ (dist_pos.mpr he).ne']
  rw [hf]
  exact ⟨ht, ht'⟩

theorem monotoneOn_journeyFraction :
    MonotoneOn (journeyFraction i j p) (Icc i.castSucc j.succ) := by
  intro a ha b hb hab
  have he := (h.wbtw_from_start ho ha.1 hab hb.2).dist_add_dist
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_right dist_nonneg).trans_eq he) dist_nonneg

theorem journeyFraction_lt_iff (ha : i.castSucc ≤ a) (hab : a ≤ b) (hb : b ≤ j.succ) :
    journeyFraction i j p a < journeyFraction i j p b ↔ p a ≠ p b := by
  have ha' : a ∈ Icc i.castSucc j.succ := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Icc i.castSucc j.succ := ⟨ha.trans hab, hb⟩
  rw [(h.monotoneOn_journeyFraction ho ha' hb' hab).lt_iff_ne]
  refine not_congr ⟨fun he => ?_, fun he => ?_⟩
  · rw [← (h.journeyFraction_spec ho ha').2, ← (h.journeyFraction_spec ho hb').2, he]
  · rw [journeyFraction, journeyFraction, he]

end ShortestJourney

end SaturatedPrice.AuxiliaryDevelopment

end DelaunayDirect
