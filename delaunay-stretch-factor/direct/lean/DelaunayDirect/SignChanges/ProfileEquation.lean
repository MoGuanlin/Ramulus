module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace DelaunayDirect.SignChanges.ProfileRoot

open Real Set

noncomputable section

def F (A B w p : ℝ) :=
  A * p / 2 + p ^ 2 * (p - B) / (1 - p ^ 2) - (1 + p ^ 2) / (2 * p) * w

def Fp (A B w p : ℝ) :=
  A / 2 + p * (3 * p - 2 * B - p ^ 3) / (1 - p ^ 2) ^ 2 + w * (1 - p ^ 2) / (2 * p ^ 2)

def Np (B w p : ℝ) :=
  2 * ((B - 1) * (1 + 3 * p ^ 2) + (1 - p) ^ 3) / (1 - p ^ 2) ^ 3 + w / p ^ 3

structure IsRoot (A B w p : ℝ) : Prop where
  mem : p ∈ Ioo 0 1
  eq_zero : Fp A B w p = 0

variable {β A B w p q : ℝ}

theorem z_pos (hp : p ∈ Ioo 0 1) : 0 < 1 - p ^ 2 :=
  sub_pos.mpr (pow_lt_one₀ hp.1.le hp.2 (by decide))

theorem angle_mem (hp : p ∈ Ioo 0 1) : 2 * arctan p ∈ Ioo 0 (π / 2) := by
  have h := arctan_strictMono hp.2
  rw [arctan_one] at h
  exact ⟨mul_pos two_pos (arctan_pos.mpr hp.1), by linarith⟩

theorem half_spec (hβ : β ∈ Ioo 0 (π / 2)) :
    tan (β / 2) ∈ Ioo 0 1 ∧ 2 * arctan (tan (β / 2)) = β := by
  have he := arctan_tan (x := β / 2) (by linarith [hβ.1, pi_pos]) (by linarith [hβ.2, pi_pos])
  rw [mem_Ioo, ← arctan_pos, ← arctan_lt_arctan_iff (y := 1), he, arctan_one]
  exact ⟨⟨by linarith [hβ.1], by linarith [hβ.2]⟩, by ring⟩

theorem dF (A B w : ℝ) (hp : p ∈ Ioo 0 1) : HasDerivAt (F A B w) (Fp A B w p) p := by
  have h := hasDerivAt_id' p
  have hp₀ := hp.1
  have hz := z_pos hp
  have ht := ((h.pow 2).mul (h.sub_const B)).div ((h.pow 2).const_sub 1) hz.ne'
  have hv := ((h.pow 2).const_add 1).div (h.const_mul 2) (mul_pos two_pos hp₀).ne'
  refine ((((h.const_mul A).div_const 2).add ht).sub (hv.mul_const w)).congr_deriv ?_
  norm_num [Fp]
  field_simp
  ring

theorem dFp (A B w : ℝ) (hp : p ∈ Ioo 0 1) : HasDerivAt (Fp A B w) (-Np B w p) p := by
  have h := hasDerivAt_id' p
  have hp₀ := hp.1
  have hz := z_pos hp
  have hd := (h.pow 2).const_sub 1
  have ht := (h.mul (((h.const_mul 3).sub_const (2 * B)).sub (h.pow 3))).div
    (hd.pow 2) (sq_pos_of_pos hz).ne'
  have hv := (hd.const_mul w).div ((h.pow 2).const_mul 2)
    (mul_pos two_pos (sq_pos_of_pos hp₀)).ne'
  refine ((ht.const_add (A / 2)).add hv).congr_deriv ?_
  norm_num [Np]
  field_simp
  ring

theorem Np_pos (hB : 1 < B) (hw : 0 < w) (hp : p ∈ Ioo 0 1) : 0 < Np B w p := by
  have hB₁ := sub_pos.mpr hB
  have hp₁ := sub_pos.mpr hp.2
  have hz := z_pos hp
  have hp₀ := hp.1
  unfold Np
  positivity

theorem Fp_strictAntiOn (A : ℝ) (hB : 1 < B) (hw : 0 < w) :
    StrictAntiOn (Fp A B w) (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun _ hp => (dFp A B w hp).continuousAt.continuousWithinAt
  · intro p hp
    have hm := interior_subset hp
    rw [(dFp A B w hm).deriv]
    exact neg_neg_of_pos (Np_pos hB hw hm)

theorem IsRoot.unique (hp : IsRoot A B w p) (hq : IsRoot A B w q) (hB : 1 < B) (hw : 0 < w) :
    p = q :=
  (Fp_strictAntiOn A hB hw).injOn hp.mem hq.mem (hp.eq_zero.trans hq.eq_zero.symm)

def fp_num (A B w p : ℝ) :=
  let s := p ^ 2
  let z := 1 - s
  (A * s + w * z) * z ^ 2 + 2 * s * p * (3 * p - 2 * B - s * p)

theorem fp_num_eq (A B w : ℝ) (hp : p ∈ Ioo 0 1) :
    fp_num A B w p = 2 * p ^ 2 * (1 - p ^ 2) ^ 2 * Fp A B w p := by
  have hp₀ := hp.1
  have hz := z_pos hp
  unfold fp_num Fp
  dsimp only
  field_simp
  ring

theorem factor_pos (hp : p ∈ Ioo 0 1) : 0 < 2 * p ^ 2 * (1 - p ^ 2) ^ 2 :=
  mul_pos (mul_pos two_pos (sq_pos_of_pos hp.1)) (sq_pos_of_pos (z_pos hp))

theorem IsRoot.fp_num_zero (hp : IsRoot A B w p) : fp_num A B w p = 0 := by
  rw [fp_num_eq _ _ _ hp.mem, hp.eq_zero, mul_zero]

theorem existsUnique_root (A : ℝ) (hB : 1 < B) (hw : 0 < w) : ∃! p, IsRoot A B w p := by
  have hc : Continuous (fp_num A B w) := by unfold fp_num; fun_prop
  have hl : 0 < fp_num A B w 0 := by simpa [fp_num] using hw
  have hu : fp_num A B w 1 < 0 := by
    simp only [fp_num, one_pow, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), mul_one]
    linarith
  obtain ⟨p, hp, he⟩ := intermediate_value_Ioo' zero_le_one hc.continuousOn ⟨hu, hl⟩
  rw [fp_num_eq _ _ _ hp, mul_eq_zero_iff_left (factor_pos hp).ne'] at he
  have hr : IsRoot A B w p := ⟨hp, he⟩
  exact ⟨p, hr, fun _ hq => hq.unique hr hB hw⟩

theorem IsRoot.fp_num_pos_iff (hp : IsRoot A B w p) (hB : 1 < B) (hw : 0 < w)
    (hq : q ∈ Ioo 0 1) : 0 < fp_num A B w q ↔ q < p := by
  rw [fp_num_eq _ _ _ hq, mul_pos_iff_of_pos_left (factor_pos hq), ← hp.eq_zero,
    (Fp_strictAntiOn A hB hw).lt_iff_gt hp.mem hq]

theorem IsRoot.fp_num_neg_iff (hp : IsRoot A B w p) (hB : 1 < B) (hw : 0 < w)
    (hq : q ∈ Ioo 0 1) : fp_num A B w q < 0 ↔ p < q := by
  rw [fp_num_eq _ _ _ hq, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (factor_pos hq),
    neg_pos, ← hp.eq_zero, (Fp_strictAntiOn A hB hw).lt_iff_gt hq hp.mem]

variable {A' B' w' : ℝ}

theorem fp_num_mono (hp : p ∈ Ioo 0 1) (hA : A ≤ A') (hB : B' ≤ B) (hw : w ≤ w') :
    fp_num A B w p ≤ fp_num A' B' w' p := by
  have hp₀ := hp.1
  have hz := z_pos hp
  have ha := sub_nonneg.mpr hA
  have hb := sub_nonneg.mpr hB
  have hv := sub_nonneg.mpr hw
  rw [← sub_nonneg, show fp_num A' B' w' p - fp_num A B w p =
      ((A' - A) * p ^ 2 + (w' - w) * (1 - p ^ 2)) * (1 - p ^ 2) ^ 2 +
        4 * p ^ 3 * (B - B') by unfold fp_num; ring]
  positivity

theorem IsRoot.le_of_params (hp : IsRoot A B w p) (hq : IsRoot A' B' w' q)
    (hB : 1 < B') (hw : 0 < w) (ha : A ≤ A') (hb : B' ≤ B) (hv : w ≤ w') : p ≤ q := by
  have h := fp_num_mono hp.mem ha hb hv
  rw [hp.fp_num_zero] at h
  exact le_of_not_gt fun hlt => ((hq.fp_num_neg_iff hB (hw.trans_le hv) hp.mem).mpr hlt).not_ge h

end

end DelaunayDirect.SignChanges.ProfileRoot
