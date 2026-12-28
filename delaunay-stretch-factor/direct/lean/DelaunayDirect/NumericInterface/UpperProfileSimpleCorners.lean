module

public import DelaunayDirect.NumericInterface.UpperProfileMatch
public import DelaunayDirect.NumericInterface.UpperProfileDifferentialCover
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace DelaunayDirect

open Real Set

namespace ProfileMatch

noncomputable section

open ContactSide

def back (b m x : ℝ) : ℝ := m + (b - sin b - m - sin m) / (1 + cos x)

variable {b l h m u v : ℝ}

theorem exists_back_eq (hb : b ∈ Icc 0 π) (he : e b ∈ Icc l h) (hm : m ∈ Icc l h)
    (hd : ∀ x ∈ Icc l h, 0 < 1 + cos x) :
    ∃ x ∈ Icc l h, back b m x = e b := by
  obtain ⟨x, hx, hx'⟩ := domain_mvt
    (fun y _ => (outgoing.hasStrictDerivAt_coord y).hasDerivAt.hasFDerivAt.hasFDerivWithinAt)
    (convex_Icc l h) hm he
  have hx₀ := (convex_Icc l h).segment_subset hm he hx
  have hval : e b + sin (e b) - (m + sin m) = (e b - m) * (1 + cos x) := by
    simpa only [coord, w, sign, neg_one_mul, sub_neg_eq_add,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hx'
  refine ⟨x, hx₀, ?_⟩
  rw [back, ← match_eq hb, ← sub_add_eq_sub_sub, hval, mul_div_cancel_right₀ _ (hd x hx₀).ne',
    add_sub_cancel]

theorem mem_back_inter (hb : b ∈ Icc 0 π) (he : e b ∈ Icc l h)
    (hd : ∀ x ∈ Icc l h, 0 < 1 + cos x)
    (hc : ∀ x ∈ Icc l h, back b ((l + h) / 2) x ∈ Icc u v) :
    e b ∈ Icc l h ∩ Icc u v := by
  have hm : (l + h) / 2 ∈ Icc l h := by constructor <;> linarith only [he.1, he.2]
  obtain ⟨x, hx, hx'⟩ := exists_back_eq hb he hm hd
  exact ⟨he, hx' ▸ hc x hx⟩

def StepTest (I : Set ℝ) (E F : ℝ × ℝ) : Prop :=
  (∀ x ∈ Icc E.1 E.2, 0 < 1 + cos x) ∧
  ∃ u v : ℝ, (∀ b ∈ I, ∀ x ∈ Icc E.1 E.2, back b ((E.1 + E.2) / 2) x ∈ Icc u v) ∧
    F.1 ≤ max E.1 u ∧ min E.2 v ≤ F.2

def Steps (I : Set ℝ) (E : Fin 7 → ℝ × ℝ) : Prop :=
  (E 0).1 ≤ 0 ∧ 1 ≤ (E 0).2 ∧ ∀ i : Fin 6, StepTest I (E i.castSucc) (E i.succ)

variable {I : Set ℝ} {E : Fin 7 → ℝ × ℝ}

theorem Steps.mem (hs : Steps I E) (hi : b ∈ I) (hb : b ∈ Icc 0 π)
    (he : e b ∈ Icc 0 1) (j : Fin 7) : e b ∈ Icc (E j).1 (E j).2 := by
  induction j using Fin.induction with
  | zero => exact Icc_subset_Icc hs.1 hs.2.1 he
  | succ i ih =>
    obtain ⟨hd, u, v, hc, hl, hh⟩ := hs.2.2 i
    have h := mem_back_inter hb ih hd (hc b hi)
    rw [Icc_inter_Icc] at h
    exact Icc_subset_Icc hl hh h

theorem small_mem (hb : b ∈ Ioc 0 0.1) : b ∈ Ioo 0 π :=
  ⟨hb.1, by linarith only [hb.2, pi_gt_three]⟩

theorem small_e (hb : b ∈ Ioc 0 0.1) :
    e b ≤ b - sin b ∧ b - sin b ≤ b ^ 3 / 6 := by
  have h := small_mem hb
  refine ⟨?_, by linarith only [sin_gt_sub_cube hb.1]⟩
  rw [← match_eq (Ioo_subset_Icc_self h)]
  exact le_add_of_nonneg_right (sin_b_pos (e_mem_Ioo h)).le

theorem small_L (hb : b ∈ Ioc 0 0.1) : L b ∈ Icc (b - b ^ 3 / 6) b := by
  have he := small_e hb
  exact ⟨sub_le_sub_left (he.1.trans he.2) _, sub_le_self _ (e_mem_Ioo (small_mem hb)).1.le⟩

theorem small_k (hb : b ∈ Ioc 0 0.1) :
    k b ≤ b ^ 2 / (6 - b ^ 2) ∧ b ^ 2 / (6 - b ^ 2) ≤ b ^ 2 / 5 := by
  have h := small_mem hb
  have he := small_e hb
  have hd : 5 ≤ 6 - b ^ 2 := by linarith only [pow_le_pow_left₀ hb.1.le hb.2 2]
  refine ⟨?_, div_le_div_of_nonneg_left (sq_nonneg b) (by norm_num) hd⟩
  have hd' : 0 < 6 - b ^ 2 := lt_of_lt_of_le (by norm_num) hd
  rw [k, div_le_div_iff₀ (sin_b_pos h) hd']
  calc
    _ ≤ b ^ 3 / 6 * (6 - b ^ 2) :=
      mul_le_mul_of_nonneg_right ((sin_lt (e_mem_Ioo h).1).le.trans (he.1.trans he.2)) hd'.le
    _ = b ^ 2 * (b - b ^ 3 / 6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sin_gt_sub_cube hb.1).le (sq_nonneg b)

end

end ProfileMatch

namespace ProfileGrid

inductive Cuts where
  | leaf
  | split (left right : Cuts)

namespace Cuts

def leaves : Cuts → ℕ → ℕ → List (ℕ × ℕ)
  | .leaf, i, n => [(i, n)]
  | .split p q, i, n => p.leaves (2 * i) (n + 1) ++ q.leaves (2 * i + 1) (n + 1)

theorem iUnion_leaves (p : Cuts) {l h : ℝ} (hlh : l ≤ h) (i n : ℕ) :
    (⋃ j ∈ p.leaves i n, cell l h j.1 j.2) = cell l h i n := by
  induction p generalizing i n with
  | leaf => simp [leaves]
  | split p q hp hq =>
    simp only [leaves, List.mem_append, iUnion_or, iUnion_union_distrib]
    rw [hp, hq, cell_split hlh]

theorem cover (p : Cuts) {l h : ℝ} (hlh : l ≤ h) :
    (⋃ j ∈ p.leaves 0 0, cell l h j.1 j.2) = Icc l h := by
  rw [p.iUnion_leaves hlh, cell_root]

def two := split leaf leaf
def four := split two two
def eight := split four four
def leftPrefix := split eight (split (split two leaf) two)

def negLeft : Cuts :=
  let p := split four two
  let q := split leaf (split leaf (split leaf two))
  let r := split two (split two (split two q))
  split (split (split (split leftPrefix p) p) p) (split four (split two (split two (split two r))))

def negMiddle : Cuts :=
  let p := split leaf two
  split eight (split four (split p (split p (split two (split two (split two p))))))

def posLeft : Cuts :=
  let p := split (split leftPrefix eight) (split eight four)
  split (split p (split eight (split four (split two leaf)))) (split eight eight)

def posMiddle : Cuts := leaf

def posRight : Cuts :=
  let p := split leaf two
  split (split (split (split (split two leaf) leaf) two) four)
    (split four (split four (split p (split two (split two p)))))

def Test (p : Cuts) (l h : ℝ) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ j ∈ p.leaves 0 0, ∃ E : Fin 7 → ℝ × ℝ, ProfileMatch.Steps (cell l h j.1 j.2) E ∧
    ∀ b ∈ cell l h j.1 j.2, ∀ a ∈ Icc (E 6).1 (E 6).2, P b a

theorem Test.sound {p : Cuts} {l h b : ℝ} {P : ℝ → ℝ → Prop}
    (ht : p.Test l h P) (R : ODERootData) (hl : 0 ≤ l) (hh : h ≤ R.profileEnd)
    (hb : b ∈ Icc l h) : P b (ProfileMatch.e b) := by
  have he := R.profileMatch_unit (Icc_subset_Icc hl hh hb)
  have hb' : b ∈ Icc 0 π := ⟨hl.trans hb.1, hb.2.trans (hh.trans R.profileEnd_mem.2.le)⟩
  rw [← p.cover (hb.1.trans hb.2)] at hb
  obtain ⟨j, hj, hi⟩ := mem_iUnion₂.mp hb
  obtain ⟨E, hs, hp⟩ := ht j hj
  exact hp b hi _ (hs.mem hi hb' he 6)

end Cuts

end ProfileGrid

open ProfileMatch

namespace ODERootData

variable (R : ODERootData) {b t : ℝ}

theorem profileSmallConstants :
    R.D + 0.1 < π / 2 ∧ 1 < R.U_star * cos (R.D + 0.1) ∧
    2 + 2 * R.profileH < 4.15 ∧
    (2 + 2 * R.profileH) / 500 < (1 - R.profileD) * (R.profileH - 1) := by
  have hh := R.upperProfilePolynomialCert.H_bounds
  have hd := R.upperProfilePolynomialCert.d_bounds
  refine ⟨by linarith only [R.D_mem.2, pi_gt_three], ?_, by linarith only [hh.2], ?_⟩
  · have hx : R.D + 0.1 ≤ 0.84 := by linarith only [R.D_bracket.2]
    have hc : 0.64 ≤ cos (R.D + 0.1) := by
      refine le_trans ?_ one_sub_sq_div_two_le_cos
      linarith only [pow_le_pow_left₀ (by linarith only [R.D_mem.1] : 0 ≤ R.D + 0.1) hx 2]
    have hu : 1.59 ≤ R.U_star := by linarith only [R.price_bracket.1]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul hu hc (by norm_num) R.price_pos.le)
  · have h₁ : 0.363 ≤ 1 - R.profileD := by linarith only [hd.2]
    have h₂ : 0.07 ≤ R.profileH - 1 := by linarith only [hh.1]
    exact lt_of_lt_of_le (by linarith only [hh.2])
      (mul_le_mul h₁ h₂ (by norm_num) (sub_nonneg.mpr R.profileD_lt_one.le))

theorem profileSmallSin (ht : t ∈ Icc 0 0.1) :
    t ≤ R.U_star * sin (t + R.D) - R.profileH := by
  have hm : t + R.D ∈ Icc R.D (R.D + 0.1) := by constructor <;> linarith only [ht.1, ht.2]
  have hd : R.D ∈ Icc R.D (R.D + 0.1) := left_mem_Icc.mpr (by linarith)
  have hc := convex_Icc (𝕜 := ℝ) R.D (R.D + 0.1)
  obtain ⟨x, hx, he⟩ := domain_mvt
    (fun y _ => ((hasDerivAt_sin y).const_mul R.U_star).hasFDerivAt.hasFDerivWithinAt) hc hd hm
  have hx' := hc.segment_subset hd hm hx
  have ha := R.profileSmallConstants
  have hcos := cos_le_cos_of_nonneg_of_le_pi (R.D_mem.1.le.trans hx'.1)
    (ha.1.le.trans (half_le_self pi_pos.le)) hx'.2
  change R.U_star * sin (t + R.D) - R.profileH = (t + R.D - R.D) * (R.U_star * cos x) at he
  rw [he, add_sub_cancel_right]
  exact le_mul_of_one_le_right ht.1
    (ha.2.1.le.trans (mul_le_mul_of_nonneg_left hcos R.price_pos.le))

theorem profileSmallCorners (hb : b ∈ Ioc 0 0.1) :
    k b * (2 + 2 * R.profileH) < R.U_star * sin (L b + R.D) - R.profileH ∧
    k b * (2 + 2 * R.profileH) < (1 - R.profileD) * (R.U_star * sin (L b + R.D) - 1) := by
  have hk := (small_k hb).1.trans (small_k hb).2
  have hL := small_L hb
  have hl : 0 < L b := sub_pos.mpr (e_lt (small_mem hb))
  have hs := R.profileSmallSin ⟨hl.le, hL.2.trans hb.2⟩
  obtain ⟨_, _, hg, hgap⟩ := R.profileSmallConstants
  constructor
  · have h : b ^ 2 / 5 * 4.15 < b - b ^ 3 / 6 := by
      nlinarith only [hb.1, mul_le_mul_of_nonneg_left hb.2 hb.1.le,
        mul_le_mul_of_nonneg_left hb.2 (sq_nonneg b)]
    exact ((mul_lt_mul_of_pos_left hg (k_pos (small_mem hb))).trans_le
      (mul_le_mul_of_nonneg_right hk (by norm_num))).trans (h.trans_le (hL.1.trans hs))
  · have hk' : k b ≤ 1 / 500 := by linarith only [hk, pow_le_pow_left₀ hb.1.le hb.2 2]
    have hg' : 0 ≤ 2 + 2 * R.profileH := by linarith only [R.upperProfilePolynomialCert.H_bounds.1]
    have hx : R.profileH - 1 ≤ R.U_star * sin (L b + R.D) - 1 := by linarith only [hs, hl]
    calc
      _ ≤ 1 / 500 * (2 + 2 * R.profileH) := mul_le_mul_of_nonneg_right hk' hg'
      _ = (2 + 2 * R.profileH) / 500 := by ring
      _ < _ := hgap.trans_le (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr R.profileD_lt_one.le))

end ODERootData

open ProfileGrid

structure UpperProfileSimpleCornersCert (R : ODERootData) : Prop where
  neg_left : Cuts.negLeft.Test 0.1 1.1 fun b a =>
    0.013 < R.U_star * sin (b - a + R.D) - R.profileH - sin a / sin b * (2 + 2 * R.profileH)
  neg_middle : Cuts.negMiddle.Test 1.1 1.4 fun b a =>
    1.238 < R.U_star * sin (b - a) ∧ 0.053 < R.U_star * sin (b - a) - 1 - sin a / sin b * 2.037
  pos_left : Cuts.posLeft.Test 0.1 0.6 fun b a =>
    0 < (1 - R.profileD) * (R.U_star * sin (b - a + R.D) - 1) - sin a / sin b * (2 + 2 * R.profileH)
  pos_middle : Cuts.posMiddle.Test 1.1 (π / 2) fun b a => b - a - R.D ∈ Ioo 0 π
  pos_right : Cuts.posRight.Test (π / 2) R.profileEnd fun b a =>
    b - a - R.D ∈ Ioo 0 π ∧ 0.14 < R.U_star * sin (b - a - R.D) - 1 + 0.33 * sin b ^ 5

namespace UpperProfileSimpleCornersCert

variable {R : ODERootData} (C : UpperProfileSimpleCornersCert R) {b : ℝ}
include C

theorem profileNegLeft_closed (hb : b ∈ Icc 0.1 1.1) :
    0.013 < R.U_star * sin (L b + R.D) - R.profileH - k b * (2 + 2 * R.profileH) :=
  C.neg_left.sound R (by norm_num) (by linarith only [R.profileEnd_mem.1, pi_gt_three]) hb

theorem profileNegMiddle (hb : b ∈ Icc 1.1 1.4) :
    1.238 < R.U_star * sin (L b) ∧ 0.053 < R.U_star * sin (L b) - 1 - 2.037 * k b := by
  rw [mul_comm 2.037]
  exact C.neg_middle.sound R (by norm_num) (by linarith only [R.profileEnd_mem.1, pi_gt_three]) hb

theorem profilePosLeft_closed (hb : b ∈ Icc 0.1 0.6) :
    0 < (1 - R.profileD) * (R.U_star * sin (L b + R.D) - 1) - k b * (2 + 2 * R.profileH) :=
  C.pos_left.sound R (by norm_num) (by linarith only [R.profileEnd_mem.1, pi_gt_three]) hb

theorem profilePosMiddle (hb : b ∈ Icc 1.1 (π / 2)) : L b - R.D ∈ Ioo 0 π :=
  C.pos_middle.sound R (by norm_num) R.profileEnd_mem.1.le hb

theorem profilePosRight (hb : b ∈ Icc (π / 2) R.profileEnd) :
    L b - R.D ∈ Ioo 0 π ∧ 0.14 < R.U_star * sin (L b - R.D) - 1 + 0.33 * sin b ^ 5 :=
  C.pos_right.sound R pi_div_two_pos.le le_rfl hb

theorem profileNegLeft (hb : b ∈ Ioc 0 1.1) :
    k b * (2 + 2 * R.profileH) < R.U_star * sin (L b + R.D) - R.profileH := by
  rcases le_total b 0.1 with h | h
  · exact (R.profileSmallCorners ⟨hb.1, h⟩).1
  · exact sub_pos.mp (lt_trans (by norm_num) (C.profileNegLeft_closed ⟨h, hb.2⟩))

theorem profilePosLeft (hb : b ∈ Ioc 0 0.6) :
    k b * (2 + 2 * R.profileH) < (1 - R.profileD) * (R.U_star * sin (L b + R.D) - 1) := by
  rcases le_total b 0.1 with h | h
  · exact (R.profileSmallCorners ⟨hb.1, h⟩).2
  · exact sub_pos.mp (C.profilePosLeft_closed ⟨h, hb.2⟩)

variable (S : UpperSectorSpanCert) (H : UpperSectorTraceCert R) (T : UpperTraceCert R)
include S H T

theorem profileNegLeft_D (hb : b ∈ Ioc 0 1.1) :
    k b * R.combinedG R.D < R.U_star * sin (L b + R.D) - R.profileH := by
  rw [S.combinedG_D H T]
  exact C.profileNegLeft hb

theorem profilePosLeft_D (hb : b ∈ Ioc 0 0.6) :
    k b * R.combinedG R.D ∈ Ioo 0 ((1 - R.profileD) * (R.U_star * sin (L b + R.D) - 1)) := by
  rw [S.combinedG_D H T]
  exact ⟨mul_pos (k_pos ⟨hb.1, by linarith only [hb.2, pi_gt_three]⟩)
    (by linarith only [R.upperProfilePolynomialCert.H_bounds.1]), C.profilePosLeft hb⟩

end UpperProfileSimpleCornersCert

end DelaunayDirect
