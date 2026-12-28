module

public import DelaunayDirect.NumericInterface.UpperProfileAffinePhase
import DelaunayDirect.NumericInterface.UpperWallCapTaylorGrid
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

namespace ODERootData

variable (R : ODERootData) {δ t : ℝ}

def profileAffineStep : ℝ := R.profileAffineWidth / 32768

def profileAffineNode (i : ℕ) : ℝ := i * R.profileAffineStep

def profileAffineCell (i : ℕ) : Set ℝ :=
  Icc (R.profileAffineNode i) (R.profileAffineNode (i + 1))

def profileAffineCut : ℝ := 96 * R.profileAffineStep

theorem profileAffineStep_pos : 0 < R.profileAffineStep :=
  div_pos R.profileAffineWidth_pos (by norm_num)

theorem profileAffineNode_zero : R.profileAffineNode 0 = 0 := by simp [profileAffineNode]

theorem profileAffineNode_succ (i : ℕ) :
    R.profileAffineNode (i + 1) = R.profileAffineNode i + R.profileAffineStep := by
  simp [profileAffineNode, add_mul]

theorem profileAffineNode_cut : R.profileAffineNode 96 = R.profileAffineCut := by
  norm_num [profileAffineNode, profileAffineCut]

theorem profileAffineNode_last : R.profileAffineNode 32768 = R.profileAffineWidth := by
  norm_num [profileAffineNode, profileAffineStep]
  ring

theorem strictMono_profileAffineNode : StrictMono R.profileAffineNode :=
  fun _ _ hij => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) R.profileAffineStep_pos

theorem profileAffineCut_mem : R.profileAffineCut ∈ Ioo 0 R.profileAffineWidth := by
  rw [← R.profileAffineNode_cut, ← R.profileAffineNode_zero, ← R.profileAffineNode_last]
  exact ⟨R.strictMono_profileAffineNode (by decide), R.strictMono_profileAffineNode (by decide)⟩

theorem profileAffineContact_subset : Icc 0 R.profileAffineCut ⊆ Icc 0 R.profileAffineWidth :=
  Icc_subset_Icc_right R.profileAffineCut_mem.2.le

theorem profileAffineCells_cover (m n : ℕ) [NeZero n] :
    (⋃ i : Fin n, R.profileAffineCell (m + i.val)) =
      Icc (R.profileAffineNode m) (R.profileAffineNode (m + n)) := by
  have hm : Monotone (fun i : Fin (n + 1) => R.profileAffineNode (m + i.val)) :=
    fun _ _ h => R.strictMono_profileAffineNode.monotone (Nat.add_le_add_left h m)
  simpa only [ODE.TaylorGrid.cell, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last,
    Nat.add_zero, ← Nat.add_assoc, profileAffineCell] using ODE.TaylorGrid.iUnion_cell hm

theorem profileAffineContact_cover :
    (⋃ i : Fin 96, R.profileAffineCell i.val) = Icc 0 R.profileAffineCut := by
  simpa only [Nat.zero_add, R.profileAffineNode_zero, R.profileAffineNode_cut] using
    R.profileAffineCells_cover 0 96

theorem profileP_zero_gt : 0.18 < R.profileP 0 := by
  have hd := R.upperProfilePolynomialCert.d_bounds.2
  have hg := R.upperProfilePolynomialCert.line_gap
  rw [profileLine] at hg
  have hh : 1.0731 < R.profileH := by
    by_contra! h
    linarith only [hd, hg, mul_le_mul_of_nonneg_right h (add_pos one_pos R.profileD_pos).le]
  simp [profileP]
  rw [lt_div_iff₀ (sq_pos_of_pos R.profileD_pos)]
  linarith only [hh, pow_le_pow_left₀ R.profileD_pos.le hd.le 2]

theorem profileAffineContact_constants :
    0.62 < R.profileD ∧ 0.58 ^ 2 < 4 * 0.230 * R.profileP 0.62 ∧
      0.58 * R.profileAffineCut < (R.profileD - 0.62) * R.profileP 0 := by
  have hd := R.upperProfilePolynomialCert.d_bounds.1
  refine ⟨by linarith only [hd], ?_, ?_⟩
  · have h := R.profileP_zero_gt
    unfold profileP at h ⊢
    linarith only [h]
  · have hc : R.profileAffineCut < 0.003 := by
      unfold profileAffineCut profileAffineStep profileAffineWidth profileEnd
      linarith only [pi_lt_d2, R.D_bracket.2]
    calc
      _ < (0.636 - 0.62 : ℝ) * 0.18 := by linarith only [hc]
      _ ≤ _ := mul_le_mul (sub_le_sub hd.le le_rfl) R.profileP_zero_gt.le
        (by norm_num) (by linarith only [hd])

theorem profileAffineContact_quadratic (hδ : δ ∈ Icc 0 R.profileAffineCut)
    (ht : t ∈ Icc 0 R.profileD) :
    0 ≤ 0.230 * δ ^ 2 - 0.58 * δ * (R.profileD - t) + (R.profileD - t) ^ 2 * R.profileP t := by
  obtain ⟨_, hp, hg⟩ := R.profileAffineContact_constants
  have hm := R.strictMonoOn_profileP.monotoneOn
  rcases le_total t 0.62 with hl | hu
  · have h : 0.58 * δ ≤ (R.profileD - t) * R.profileP t := by
      calc
        _ ≤ 0.58 * R.profileAffineCut := mul_le_mul_of_nonneg_left hδ.2 (by norm_num)
        _ ≤ _ := hg.le.trans (mul_le_mul (sub_le_sub_left hl _)
          (hm (mem_Ici.mpr le_rfl) ht.1 ht.1) (R.profileP_pos le_rfl).le (sub_nonneg.mpr ht.2))
    linarith only [sq_nonneg δ, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.2)]
  · have h := hp.trans_le (mul_le_mul_of_nonneg_left
      (hm (mem_Ici.mpr (by norm_num)) ht.1 hu) (by norm_num))
    linarith only [sq_nonneg (2 * 0.230 * δ - 0.58 * (R.profileD - t)),
      mul_le_mul_of_nonneg_right h.le (sq_nonneg (R.profileD - t))]

end ODERootData

structure UpperProfileAffineContactCert (R : ODERootData) : Prop where
  deltaSlope : ∀ i : Fin 96, ∀ δ ∈ R.profileAffineCell i.val,
    R.profileAffineDeltaSlope δ ∈ Ioo 0 0.58
  halfSecond : ∀ i : Fin 96, ∀ δ ∈ R.profileAffineCell i.val,
    0.230 < R.profileAffineCSecond δ / 2

namespace UpperProfileAffineContactCert

private theorem exists_slope_from_zero {f f' : ℝ → ℝ} {w x : ℝ}
    (hf : ∀ y ∈ Icc 0 w, HasDerivAt f (f' y) y) (h₀ : f 0 = 0) (hx : x ∈ Ioc 0 w) :
    ∃ y ∈ Ioc 0 w, f x = f' y * x := by
  have hs : Icc 0 x ⊆ Icc 0 w := Icc_subset_Icc_right hx.2
  obtain ⟨y, hy, h⟩ := exists_hasDerivAt_eq_slope f f' hx.1
    (fun z hz => (hf z (hs hz)).continuousAt.continuousWithinAt)
    (fun z hz => hf z (hs (Ioo_subset_Icc_self hz)))
  rw [h₀, sub_zero, sub_zero, eq_div_iff hx.1.ne'] at h
  exact ⟨y, ⟨hy.1, hy.2.le.trans hx.2⟩, h.symm⟩

variable {R : ODERootData} (C : UpperProfileAffineContactCert R) {δ t : ℝ}
include C

theorem profileAffineContact_tests (hδ : δ ∈ Icc 0 R.profileAffineCut) :
    R.profileAffineDeltaSlope δ ∈ Ioo 0 0.58 ∧ 0.230 < R.profileAffineCSecond δ / 2 := by
  rw [← R.profileAffineContact_cover] at hδ
  obtain ⟨i, hi⟩ := mem_iUnion.mp hδ
  exact ⟨C.deltaSlope i δ hi, C.halfSecond i δ hi⟩

theorem profileAffineDelta_strict (hδ : δ ∈ Ioc 0 R.profileAffineCut) :
    R.profileAffineDelta δ ∈ Ioo 0 (0.58 * δ) := by
  obtain ⟨x, hx, he⟩ := exists_slope_from_zero
    (fun _ hy => R.hasDerivAt_profileAffineDelta (R.profileAffineContact_subset hy))
    R.profileAffineDelta_zero hδ
  have hd := (C.profileAffineContact_tests (mem_Icc_of_Ioc hx)).1
  rw [he]
  exact ⟨mul_pos hd.1 hδ.1, mul_lt_mul_of_pos_right hd.2 hδ.1⟩

theorem profileAffineDelta_bounds (hδ : δ ∈ Icc 0 R.profileAffineCut) :
    R.profileAffineDelta δ ∈ Icc 0 (0.58 * δ) := by
  rcases hδ.1.eq_or_lt with rfl | hp
  · simp [R.profileAffineDelta_zero]
  exact Ioo_subset_Icc_self (C.profileAffineDelta_strict ⟨hp, hδ.2⟩)

theorem profileAffineCSlope_gt (hδ : δ ∈ Ioc 0 R.profileAffineCut) :
    0.46 * δ < R.profileAffineCSlope δ := by
  obtain ⟨x, hx, he⟩ := exists_slope_from_zero
    (fun _ hy => R.hasDerivAt_profileAffineCSlope (R.profileAffineContact_subset hy))
    R.profileAffineCSlope_zero hδ
  rw [he]
  exact mul_lt_mul_of_pos_right
    (by linarith only [(C.profileAffineContact_tests (mem_Icc_of_Ioc hx)).2]) hδ.1

theorem profileAffineC_gt (hδ : δ ∈ Ioc 0 R.profileAffineCut) :
    0.230 * δ ^ 2 < R.profileAffineC δ := by
  have hd : ∀ x ∈ Icc 0 R.profileAffineCut,
      HasDerivAt (fun y => R.profileAffineC y - 0.230 * y ^ 2)
        (R.profileAffineCSlope x - 0.46 * x) x := by
    intro x hx
    refine ((R.hasDerivAt_profileAffineC (R.profileAffineContact_subset hx)).fun_sub
      (((hasDerivAt_id' x).fun_pow 2).const_mul 0.230)).congr_deriv ?_
    norm_num
    ring
  obtain ⟨x, hx, he⟩ := exists_slope_from_zero hd (by simp [R.profileAffineC_zero]) hδ
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr (C.profileAffineCSlope_gt hx)) hδ.1)

theorem profileAffineC_ge (hδ : δ ∈ Icc 0 R.profileAffineCut) :
    0.230 * δ ^ 2 ≤ R.profileAffineC δ := by
  rcases hδ.1.eq_or_lt with rfl | hp
  · simp [R.profileAffineC_zero]
  exact (C.profileAffineC_gt ⟨hp, hδ.2⟩).le

theorem profileAffineF_contact_lower (hδ : δ ∈ Icc 0 R.profileAffineCut) (ht : t ≤ R.profileD) :
    R.profileAffineC δ - 0.58 * δ * (R.profileD - t) + (R.profileD - t) ^ 2 * R.profileP t ≤
      R.profileAffineF δ t := by
  rw [R.profileAffineF_eq_C]
  linarith only [mul_le_mul_of_nonneg_right (C.profileAffineDelta_bounds hδ).2 (sub_nonneg.mpr ht)]

theorem profileAffineF_contact_nonneg (hδ : δ ∈ Icc 0 R.profileAffineCut)
    (ht : t ∈ Icc 0 R.profileD) : 0 ≤ R.profileAffineF δ t := by
  apply (R.profileAffineContact_quadratic hδ ht).trans
  apply le_trans _ (C.profileAffineF_contact_lower hδ ht.2)
  exact add_le_add_left (sub_le_sub (C.profileAffineC_ge hδ) le_rfl) _

theorem profileAffineF_contact_eq_zero_iff (hδ : δ ∈ Icc 0 R.profileAffineCut)
    (ht : t ∈ Icc 0 R.profileD) :
    R.profileAffineF δ t = 0 ↔ δ = 0 ∧ t = R.profileD := by
  rcases hδ.1.eq_or_lt with rfl | hp
  · simp only [R.profileAffineF_zero_eq_zero_iff ht.1, true_and]
  have h : 0 < R.profileAffineF δ t := by
    linarith only [C.profileAffineC_gt ⟨hp, hδ.2⟩, R.profileAffineContact_quadratic hδ ht,
      C.profileAffineF_contact_lower hδ ht.2]
  exact iff_of_false h.ne' (fun he => hp.ne' he.1)

end UpperProfileAffineContactCert

end DelaunayDirect
