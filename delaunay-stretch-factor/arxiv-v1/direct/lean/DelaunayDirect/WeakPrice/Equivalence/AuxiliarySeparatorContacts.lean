module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySeparatorLimits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Affine

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SeparatorLimits

open Set Filter AffineMap TerminalRefinement AuxiliaryDevelopment
open scoped Topology

variable {M B n : ℕ} {r₀ : ℝ} (D : SeparatorLimits M B r₀ n)
  {i j : Fin n} {X : ℂ}

theorem tendsto_sidePoint (i : Fin n) (t : ℝ) :
    Tendsto (fun k => lineMap ((D.test k).separator i).L ((D.test k).separator i).U t)
      atTop (𝓝 (lineMap (D.L i) (D.U i) t)) :=
  (D.tendsto_L i).lineMap (D.tendsto_U i) tendsto_const_nhds

theorem sideDet_nonpos_of_next (hij : i.succ = j.castSucc)
    (hx : X ∈ segment ℝ (D.L j) (D.U j)) : sideDet (D.L i) (D.U i) X ≤ 0 := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have hv := (D.tendsto_U i).sub (D.tendsto_L i)
  have hw := (D.tendsto_sidePoint j t).sub (D.tendsto_L i)
  refine le_of_tendsto' ((hv.re.mul hw.im).sub (hv.im.mul hw.re)) fun k => ?_
  apply (D.test k).sideDet_nonpos_of_mem_entry_cell i
  rw [hij]
  apply (D.test k).closedCut_succ_subset j.castSucc
  rw [(D.test k).closedCut_internal]
  exact lineMap_mem_segment ℝ _ _ ht

theorem sideDet_eq_zero_of_contact (hij : i.succ = j.castSucc)
    (hi : X ∈ line[ℝ, D.L i, D.U i]) (hj : X ∈ openSegment ℝ (D.L j) (D.U j)) :
    sideDet (D.L i) (D.U i) (D.L j) = 0 ∧ sideDet (D.L i) (D.U i) (D.U j) = 0 := by
  rw [openSegment_eq_image_lineMap] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  have he := sideDet_eq_zero_of_mem_line hi
  rw [sideDet_lineMap] at he
  have hl := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le)
    (D.sideDet_nonpos_of_next hij (left_mem_segment ℝ _ _))
  have hu := mul_nonpos_of_nonneg_of_nonpos ht.1.le
    (D.sideDet_nonpos_of_next hij (right_mem_segment ℝ _ _))
  obtain ⟨hl', hu'⟩ := (add_eq_zero_iff_of_nonneg (α := ℝᵒᵈ) hl hu).mp he
  exact ⟨(mul_eq_zero.mp hl').resolve_left (sub_pos.mpr ht.2).ne',
    (mul_eq_zero.mp hu').resolve_left ht.1.ne'⟩

theorem transitDet_eq_zero_of_inter (hij : i.succ = j.castSucc)
    (hi : X ∈ openSegment ℝ (D.L i) (D.U i)) (hj : X ∈ openSegment ℝ (D.L j) (D.U j)) :
    transitDet (D.U i - D.L i) (D.U j - D.L j) = 0 := by
  obtain ⟨hl, hu⟩ := D.sideDet_eq_zero_of_contact hij
    (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ hi)).mem_affineSpan hj
  calc
    _ = sideDet (D.L i) (D.U i) (D.U j) - sideDet (D.L i) (D.U i) (D.L j) := by
      simp only [sideDet, transitDet, Complex.sub_re, Complex.sub_im]
      ring
    _ = 0 := by rw [hl, hu, sub_zero]

theorem line_eq_of_inter (hij : i.succ = j.castSucc)
    (hi : X ∈ openSegment ℝ (D.L i) (D.U i)) (hj : X ∈ openSegment ℝ (D.L j) (D.U j)) :
    line[ℝ, D.L i, D.U i] = line[ℝ, D.L j, D.U j] := by
  open SegmentNormalization in
  have mem {Y : ℂ} (h : sideDet (D.L i) (D.U i) Y = 0) : Y ∈ line[ℝ, D.L i, D.U i] := by
    have hy := im_sub_im (D.L i) (D.U i) (D.L i) Y
    rw [toUnit_source, Complex.zero_im, sub_zero, ← sideDet, h, zero_div] at hy
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      ⟨(toUnit (D.L i) (D.U i) Y).re, toUnit_injective (D.ne i) ?_⟩
    rw [toUnit_lineMap (D.ne i)]
    exact Complex.ext rfl hy.symm
  obtain ⟨hl, hu⟩ := D.sideDet_eq_zero_of_contact hij
    (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ hi)).mem_affineSpan hj
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (mem hl) (mem hu) (D.ne j)).symm

section

variable {α : Type*} [Zero α] [One α]

def withTips (p : Fin n → α) : Fin (n + 2) → α := Fin.cons 0 (Fin.snoc p 1)

@[simp] theorem withTips_zero (p : Fin n → α) : withTips p 0 = 0 := Fin.cons_zero _ _

@[simp] theorem withTips_last (p : Fin n → α) : withTips p (Fin.last _) = 1 := by
  rw [withTips, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem withTips_internal (p : Fin n → α) (i : Fin n) :
    withTips p i.castSucc.succ = p i := by
  rw [withTips, Fin.cons_succ, Fin.snoc_castSucc]

end

def fractionJourney (t : Fin n → ℝ) (k : ℕ) : Fin (n + 2) → ℂ :=
  withTips fun i => lineMap ((D.test k).separator i).L ((D.test k).separator i).U (t i)

theorem fractionJourney_mem {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc 0 1) (k : ℕ) :
    D.fractionJourney t k ∈ (D.test k).fullJourneys := by
  rw [(D.test k).mem_fullJourneys_iff, fractionJourney]
  refine ⟨withTips_zero _, withTips_last _, fun i => ?_⟩
  rw [withTips_internal]
  exact lineMap_mem_segment ℝ _ _ (ht i)

theorem tendsto_fractionJourney {t : Fin n → ℝ} {p : Fin n → ℂ}
    (hp : ∀ i, lineMap (D.L i) (D.U i) (t i) = p i) :
    Tendsto (D.fractionJourney t) atTop (𝓝 (withTips p)) := by
  refine tendsto_pi_nhds.mpr fun a => ?_
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
  · simp only [fractionJourney, withTips_zero]
    exact tendsto_const_nhds
  rcases Fin.eq_castSucc_or_eq_last b with ⟨i, rfl⟩ | rfl
  · simp only [fractionJourney, withTips_internal, ← hp i]
    exact D.tendsto_sidePoint i (t i)
  · simp only [Fin.succ_last, fractionJourney, withTips_last]
    exact tendsto_const_nhds

theorem journeyLength_ge_of_contact {p : Fin n → ℂ}
    (hp : ∀ i, p i ∈ segment ℝ (D.L i) (D.U i)) (hv : p i = D.L i ∨ p i = D.U i) :
    1 + 2 * separatorClearance M B r₀ ≤ journeyLength 0 (Fin.last n) (withTips p) := by
  simp only [segment_eq_image_lineMap, mem_image] at hp
  choose t ht he using hp
  have htip : t i = 0 ∨ t i = 1 := by
    have hinj := lineMap_injective ℝ (D.ne i)
    refine (or_congr hinj.eq_iff hinj.eq_iff).mp ?_
    rwa [he i, lineMap_apply_zero, lineMap_apply_one]
  have hlim := (continuous_journeyLength 0 (Fin.last n)).continuousAt.tendsto.comp
    (D.tendsto_fractionJourney he)
  refine ge_of_tendsto' hlim fun k =>
    journeyLength_ge_of_endpoint (r := i) D.prices D.reserve (D.mem k)
      (D.fractionJourney_mem ht k) ?_
  rw [fractionJourney, withTips_internal]
  rcases htip with h | h
  · exact .inl (by rw [h, lineMap_apply_zero])
  · exact .inr (by rw [h, lineMap_apply_one])

variable {x : Fin n → ℝ}

theorem monotone_withTips (hx : Monotone x) (hb : ∀ i, x i ∈ Icc 0 1) :
    Monotone (withTips x) := by
  suffices ∀ a b : Fin (n + 1), a = b → withTips x a.castSucc ≤ withTips x b.succ from
    Fin.monotone_iff_le_succ.mpr fun a => this a a rfl
  intro a b e
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  · rw [Fin.castSucc_zero, withTips_zero, withTips_internal]
    exact (hb j).1
  · rw [Fin.castSucc_zero, withTips_zero, Fin.succ_last, withTips_last]
    exact zero_le_one
  · rw [← Fin.succ_castSucc, withTips_internal, withTips_internal]
    exact hx (Fin.succ_le_castSucc_iff.mp e.le).le
  · rw [← Fin.succ_castSucc, withTips_internal, Fin.succ_last, withTips_last]
    exact (hb i).2

theorem journeyLength_of_monotone (hx : Monotone x) (hb : ∀ i, x i ∈ Icc 0 1) :
    journeyLength 0 (Fin.last n) (withTips fun i => (x i : ℂ)) = 1 := by
  have hcoe (a : Fin (n + 2)) :
      withTips (fun i => (x i : ℂ)) a = Complex.ofReal (withTips x a) := by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
    · simp
    rcases Fin.eq_castSucc_or_eq_last b with ⟨i, rfl⟩ | rfl
    · rw [withTips_internal, withTips_internal]
    · simp
  have hsum := Fin.sum_Icc_sub (Fin.zero_le (Fin.last n)) (withTips x)
  rw [Fin.castSucc_zero, Fin.succ_last, withTips_zero, withTips_last, sub_zero] at hsum
  rw [journeyLength, ← hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcoe, hcoe, Complex.isometry_ofReal.dist_eq, dist_comm, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (monotone_withTips hx hb a.castSucc_le_succ))]

theorem ne_endpoints_of_monotone (hx : Monotone x) (hb : ∀ i, x i ∈ Icc 0 1)
    (hs : ∀ i, (x i : ℂ) ∈ segment ℝ (D.L i) (D.U i)) (i : Fin n) :
    (x i : ℂ) ≠ D.L i ∧ (x i : ℂ) ≠ D.U i := by
  rw [← not_or]
  intro hv
  have h := D.journeyLength_ge_of_contact (p := fun j => (x j : ℂ)) hs hv
  rw [journeyLength_of_monotone hx hb] at h
  linarith only [D.clearance_pos, h]

end DelaunayDirect.SaturatedPrice.SeparatorLimits
