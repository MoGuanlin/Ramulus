module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect.MediumAngles

open Set

noncomputable section

def profileF (A B w p : ℝ) : ℝ :=
  A * p / 2 + p ^ 2 * (p - B) / (1 - p ^ 2) - (1 + p ^ 2) / (2 * p) * w

def profileFp (A B w p : ℝ) : ℝ :=
  A / 2 + p * (3 * p - 2 * B - p ^ 3) / (1 - p ^ 2) ^ 2 + w * (1 - p ^ 2) / (2 * p ^ 2)

def profileNp (B w p : ℝ) : ℝ :=
  2 * ((B - 1) * (1 + 3 * p ^ 2) + (1 - p) ^ 3) / (1 - p ^ 2) ^ 3 + w / p ^ 3

def profileFpNum (A B w p : ℝ) : ℝ :=
  (A * p ^ 2 + w * (1 - p ^ 2)) * (1 - p ^ 2) ^ 2 +
    2 * p ^ 2 * p * (3 * p - 2 * B - p ^ 2 * p)

variable {A B w p q : ℝ}

theorem profileZ_pos (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < 1 - p ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff₀ hp.1.le).mpr hp.2)

theorem profileF_hasDerivAt (A B w : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (profileF A B w) (profileFp A B w p) p := by
  have hi := hasDerivAt_id' p
  have hs := hi.fun_pow 2
  have hz := profileZ_pos hp
  have h₁ := (hs.fun_mul (hi.sub_const B)).fun_div (hs.const_sub 1) hz.ne'
  have h₂ := (hs.const_add 1).fun_div (hi.const_mul 2) (mul_pos two_pos hp.1).ne'
  refine ((((hi.const_mul A).div_const 2).fun_add h₁).fun_sub (h₂.mul_const w)).congr_deriv ?_
  norm_num [profileFp]
  field_simp [hp.1.ne']
  ring

theorem profileFp_hasDerivAt (A B w : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (profileFp A B w) (-profileNp B w p) p := by
  have hi := hasDerivAt_id' p
  have hs := hi.fun_pow 2
  have hz := hs.const_sub 1
  have hpos := profileZ_pos hp
  have hn := hi.fun_mul (((hi.const_mul 3).sub_const (2 * B)).fun_sub (hi.fun_pow 3))
  have h₁ := hn.fun_div (hz.fun_pow 2) (pow_ne_zero 2 hpos.ne')
  have h₂ := (hz.const_mul w).fun_div (hs.const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp.1.ne'))
  refine ((h₁.const_add (A / 2)).fun_add h₂).congr_deriv ?_
  norm_num [profileNp]
  field_simp [hp.1.ne']
  ring

theorem profileNp_pos (hB : 1 < B) (hw : 0 < w) (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < profileNp B w p := by
  have hb := sub_pos.mpr hB
  have hu := sub_pos.mpr hp.2
  have hz := profileZ_pos hp
  have hl := hp.1
  unfold profileNp
  positivity

theorem profileFp_strictAnti (A : ℝ) (hB : 1 < B) (hw : 0 < w) :
    StrictAntiOn (profileFp A B w) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo ..)
    (fun p hp => (profileFp_hasDerivAt A B w hp).continuousAt.continuousWithinAt) ?_
  intro p hp
  have hm := interior_subset hp
  rw [(profileFp_hasDerivAt A B w hm).deriv]
  exact neg_neg_of_pos (profileNp_pos hB hw hm)

theorem profileFpNum_eq (A B w : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    profileFpNum A B w p = 2 * p ^ 2 * (1 - p ^ 2) ^ 2 * profileFp A B w p := by
  unfold profileFpNum profileFp
  field_simp [hp.1.ne', (profileZ_pos hp).ne']
  ring

theorem profileF_sub (A B w : ℝ) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ q ∈ uIcc m p, profileF A B w p - profileF A B w m =
      (p - m) * profileFpNum A B w q / (2 * (q * (1 - q ^ 2)) ^ 2) := by
  obtain ⟨q, hq, he⟩ := domain_mvt
    (fun _ hx => (profileF_hasDerivAt A B w hx).hasFDerivAt.hasFDerivWithinAt)
    (convex_Ioo (0 : ℝ) 1) hm hp
  have hq' := (convex_Ioo (0 : ℝ) 1).segment_subset hm hp hq
  change profileF A B w p - profileF A B w m = (p - m) * profileFp A B w q at he
  refine ⟨q, segment_subset_uIcc m p hq, ?_⟩
  rw [he, profileFpNum_eq A B w hq']
  field_simp [hq'.1.ne', (profileZ_pos hq').ne']

theorem profileFpNum_mono {A' B' w' : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hA : A ≤ A') (hB : B' ≤ B) (hw : w ≤ w') :
    profileFpNum A B w p ≤ profileFpNum A' B' w' p := by
  have h₁ := mul_le_mul_of_nonneg_right hA (sq_nonneg p)
  have h₂ := mul_le_mul_of_nonneg_right hw (profileZ_pos hp).le
  have h₃ := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg p)) hp.1.le
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (by linarith only [hB]) h₃)

structure IsProfileRoot (A B w p : ℝ) : Prop where
  one_lt : 1 < B
  pos : 0 < w
  mem : p ∈ Ioo 0 1
  zero : profileFp A B w p = 0

namespace IsProfileRoot

variable (h : IsProfileRoot A B w p)
include h

theorem unique (hq : q ∈ Ioo (0 : ℝ) 1) (he : profileFp A B w q = 0) : q = p :=
  (profileFp_strictAnti A h.one_lt h.pos).injOn hq h.mem (he.trans h.zero.symm)

theorem signs (hq : q ∈ Ioo (0 : ℝ) 1) :
    (0 < profileFpNum A B w q ↔ q < p) ∧ (profileFpNum A B w q < 0 ↔ p < q) := by
  have ha := profileFp_strictAnti A h.one_lt h.pos
  have hs : 0 < 2 * q ^ 2 * (1 - q ^ 2) ^ 2 :=
    mul_pos (mul_pos two_pos (pow_pos hq.1 _)) (pow_pos (profileZ_pos hq) _)
  have he : 0 = 2 * q ^ 2 * (1 - q ^ 2) ^ 2 * profileFp A B w p := by rw [h.zero, mul_zero]
  rw [profileFpNum_eq A B w hq, he]
  constructor
  · exact (mul_lt_mul_iff_right₀ hs).trans (ha.lt_iff_gt h.mem hq)
  · exact (mul_lt_mul_iff_right₀ hs).trans (ha.lt_iff_gt hq h.mem)

theorem bracket {l u : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hlo : 0 < profileFpNum A B w l) (hhi : profileFpNum A B w u < 0) : p ∈ Ioo l u :=
  ⟨(h.signs hl).1.mp hlo, (h.signs hu).2.mp hhi⟩

theorem bracket_of_bounds {l u Al Au Bl Bu wl wu : ℝ}
    (hA : A ∈ Icc Al Au) (hB : B ∈ Icc Bl Bu) (hw : w ∈ Icc wl wu)
    (hl : l ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hlo : 0 < profileFpNum Al Bu wl l) (hhi : profileFpNum Au Bl wu u < 0) :
    p ∈ Ioo l u :=
  h.bracket hl hu (hlo.trans_le (profileFpNum_mono hl hA.1 hB.2 hw.1))
    (lt_of_le_of_lt (profileFpNum_mono hu hA.2 hB.1 hw.2) hhi)

end IsProfileRoot

end

end DelaunayDirect.MediumAngles
