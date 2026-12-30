import DelaunayDirect.EndRegions.ProfileRowArithmetic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set
open scoped Pointwise

theorem profileRoot_signs : 7 / 10 < cos (7 / 10) ∧ cos (75 / 100) < 75 / 100 := by
  constructor
  · linarith [one_sub_sq_div_two_le_cos (x := 7 / 10)]
  · linarith [cos_le_one_sub_sq_div_two_add_pow_four (75 / 100)]

theorem profileRoot_strictMonoOn :
    StrictMonoOn (fun x => x - cos x) (Icc (7 / 10) (75 / 100)) := by
  intro x hx y hy h
  exact sub_lt_sub h (cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.1])
    (by linarith [hy.2, pi_gt_three]) h)

theorem profileRoot_existsUnique : ∃! a, IsCosineRoot a := by
  obtain ⟨hl, hu⟩ := profileRoot_signs
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo (show (7 : ℝ) / 10 ≤ 75 / 100 by norm_num)
    (continuous_id.sub continuous_cos).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨sub_neg.mpr hl, sub_pos.mpr hu⟩)
  have h : cos a = a := (sub_eq_zero.mp he).symm
  refine ⟨a, ⟨ha.1, ha.2, h⟩, fun b hb => profileRoot_strictMonoOn.injOn
    ⟨hb.1.le, hb.2.1.le⟩ (Ioo_subset_Icc_self ha) ?_⟩
  simp only [hb.2.2, h, sub_self]

theorem profileRoot_existsUnique_closed :
    ∃! a ∈ Icc (7 / 10 : ℝ) (75 / 100), cos a = a := by
  obtain ⟨a, ha⟩ := profileRoot_existsUnique.exists
  have hm : a ∈ Icc (7 / 10 : ℝ) (75 / 100) := ⟨ha.1.le, ha.2.1.le⟩
  refine ⟨a, ⟨hm, ha.2.2⟩, fun b hb => profileRoot_strictMonoOn.injOn hb.1 hm ?_⟩
  simp only [hb.2, ha.2.2, sub_self]

structure IsProfileRootNewtonStep (P F G Q : ProfileInterval) : Prop where
  numerator : P.center - cos P.center ∈ F
  slope : ∀ x ∈ P, 1 + sin x ∈ G
  pos : 0 < G.fst
  update : (P : Set ℝ) ∩ ({P.center} - (F : Set ℝ) / (G : Set ℝ)) ⊆ (Q : Set ℝ)

theorem IsProfileRootNewtonStep.mem {P F G Q : ProfileInterval} {a : ℝ}
    (h : IsProfileRootNewtonStep P F G Q) (ha : IsCosineRoot a) (hp : a ∈ P) : a ∈ Q := by
  have hm : P.center ∈ P := by
    unfold ProfileInterval.center
    constructor <;> linarith only [P.fst_le_snd]
  have hd (x : ℝ) : HasDerivAt (fun y => y - cos y) (1 + sin x) x := by
    rw [← sub_neg_eq_add]
    exact (hasDerivAt_id' x).sub (hasDerivAt_cos x)
  obtain ⟨x, hx, he⟩ := domain_mvt (fun y _ => (hd y).hasFDerivAt.hasFDerivWithinAt)
    (convex_Icc P.fst P.snd) hp hm
  have hg := h.slope x ((convex_Icc _ _).segment_subset hp hm hx)
  have hn := (h.pos.trans_le hg.1).ne'
  have he' : P.center - cos P.center = (P.center - a) * (1 + sin x) := by
    simpa only [ha.2.2, sub_self, sub_zero, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul] using he
  refine h.update ⟨hp, ?_⟩
  have hi := Set.sub_mem_sub (mem_singleton P.center) (Set.div_mem_div h.numerator hg)
  rwa [he', mul_div_cancel_right₀ _ hn, sub_sub_cancel] at hi

lemma profileRoot_intersection {P F G Q : ProfileInterval} (hg : 0 < G.fst)
    (h₁ : (P.center - Q.snd) * G.fst ≤ F.fst) (h₂ : (P.center - Q.snd) * G.snd ≤ F.fst)
    (h₃ : F.snd ≤ (P.center - Q.fst) * G.fst) (h₄ : F.snd ≤ (P.center - Q.fst) * G.snd) :
    (P : Set ℝ) ∩ ({P.center} - (F : Set ℝ) / (G : Set ℝ)) ⊆ (Q : Set ℝ) := by
  rintro _ ⟨_, _, rfl, _, ⟨f, hf, g, hd, rfl⟩, rfl⟩
  have hpos := hg.trans_le hd.1
  constructor
  · rw [le_sub_comm, div_le_iff₀ hpos]
    refine hf.2.trans ?_
    rcases le_total 0 (P.center - Q.fst) with h | h
    · exact h₃.trans (mul_le_mul_of_nonneg_left hd.1 h)
    · exact h₄.trans (mul_le_mul_of_nonpos_left hd.2 h)
  · rw [sub_le_comm, le_div_iff₀ hpos]
    refine le_trans ?_ hf.1
    rcases le_total 0 (P.center - Q.snd) with h | h
    · exact (mul_le_mul_of_nonneg_left hd.2 h).trans h₂
    · exact (mul_le_mul_of_nonpos_left hd.1 h).trans h₁

abbrev ProfileRatInterval := NonemptyInterval ℚ

namespace ProfileRatInterval

def ball (m : ℤ) (e r s : ℕ) : ProfileRatInterval :=
  let c := (m : ℚ) / 2 ^ e
  let w := (r : ℚ) / 2 ^ s
  ⟨(c - w, c + w), (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))⟩

def real (B : ProfileRatInterval) : ProfileInterval :=
  ⟨(B.fst, B.snd), Rat.cast_le.mpr B.fst_le_snd⟩

def mid (B : ProfileRatInterval) := (B.fst + B.snd) / 2

lemma real_center (B : ProfileRatInterval) : B.real.center = ↑B.mid := by
  simp [real, ProfileInterval.center, mid]

def trigSum (j : ℕ) (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => trigSum j x n + (-1) ^ n * x ^ (2 * n + j) / (Nat.factorial (2 * n + j) : ℚ)

lemma cast_trigSum (j : ℕ) (x : ℚ) (n : ℕ) :
    (trigSum j x n : ℝ) =
      ∑ i ∈ Finset.range n, (-1) ^ i * (x : ℝ) ^ (2 * i + j) / (Nat.factorial (2 * i + j) : ℝ) := by
  induction n with
  | zero => simp [trigSum]
  | succ n ih => simp [trigSum, Finset.sum_range_succ, ih]

def cosLo (x : ℚ) := trigSum 0 x 26
def cosHi (x : ℚ) := trigSum 0 x 27
def sinLo (x : ℚ) := trigSum 1 x 26
def sinHi (x : ℚ) := trigSum 1 x 27

lemma cos_bounds {x : ℚ} (hx : 0 < x) :
    cos (x : ℝ) ∈ Icc (cosLo x : ℝ) (cosHi x : ℝ) := by
  have h : (x : ℝ) ≠ 0 := (show (0 : ℝ) < x by exact_mod_cast hx).ne'
  simp only [cosLo, cosHi, cast_trigSum, Nat.add_zero]
  exact ⟨(sum_lt_cos h (by decide) (by decide)).le, cos_le_sum _ (by decide)⟩

lemma sin_bounds {x : ℚ} (hx : 0 < x) :
    sin (x : ℝ) ∈ Icc (sinLo x : ℝ) (sinHi x : ℝ) := by
  have h : (0 : ℝ) < x := by exact_mod_cast hx
  rw [sinLo, sinHi, cast_trigSum, cast_trigSum]
  exact ⟨(sum_lt_sin_of_pos h (by decide) (by decide)).le, (sin_lt_sum_of_pos h (by decide)).le⟩

lemma endpoints {B : ProfileRatInterval} (hl : 0 < B.fst) (hu : B.snd ≤ 3) :
    (B.fst : ℝ) ∈ Icc 0 π ∧ (B.snd : ℝ) ∈ Icc 0 π := by
  have h₀ : (0 : ℝ) ≤ B.fst := by exact_mod_cast hl.le
  have h₁ : (B.snd : ℝ) ≤ 3 := by
    simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hu
  have h := (Rat.cast_le (K := ℝ)).mpr B.fst_le_snd
  exact ⟨⟨h₀, h.trans (h₁.trans pi_gt_three.le)⟩, h₀.trans h, h₁.trans pi_gt_three.le⟩

theorem cos_mem {B C : ProfileRatInterval} {t : ℝ} (ht : t ∈ B.real)
    (h : 0 < B.fst ∧ B.snd ≤ 3 ∧ C.fst ≤ cosLo B.snd ∧ cosHi B.fst ≤ C.snd) :
    cos t ∈ C.real := by
  obtain ⟨hl, hu, h₁, h₂⟩ := h
  obtain ⟨hx, hy⟩ := endpoints hl hu
  have hm : t ∈ Icc 0 π := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  exact ⟨((Rat.cast_le.mpr h₁).trans (cos_bounds (hl.trans_le B.fst_le_snd)).1).trans
    (strictAntiOn_cos.antitoneOn hm hy ht.2),
    (strictAntiOn_cos.antitoneOn hx hm ht.1).trans ((cos_bounds hl).2.trans (Rat.cast_le.mpr h₂))⟩

abbrev RootCheck (P F G Q : ProfileRatInterval) : Prop :=
  let m := P.mid
  0 < P.fst ∧ P.snd ≤ 1 ∧
  F.fst ≤ m - cosHi m ∧ m - cosLo m ≤ F.snd ∧
  G.fst ≤ 1 + sinLo P.fst ∧ 1 + sinHi P.snd ≤ G.snd ∧ 0 < G.fst ∧
  (m - Q.snd) * G.fst ≤ F.fst ∧ (m - Q.snd) * G.snd ≤ F.fst ∧
  F.snd ≤ (m - Q.fst) * G.fst ∧ F.snd ≤ (m - Q.fst) * G.snd

theorem RootCheck.step {P F G Q : ProfileRatInterval} (h : RootCheck P F G Q) :
    IsProfileRootNewtonStep P.real F.real G.real Q.real := by
  obtain ⟨hl, hu, hf, hf', hg, hg', hp, h₁, h₂, h₃, h₄⟩ := h
  have hm : 0 < P.mid := by unfold mid; linarith only [hl, P.fst_le_snd]
  have hpos : 0 < G.real.fst := by change (0 : ℝ) < G.fst; exact_mod_cast hp
  refine ⟨?_, ?_, hpos, ?_⟩
  · rw [real_center]
    obtain ⟨hlo, hhi⟩ := cos_bounds hm
    change _ ∈ Icc (F.fst : ℝ) (F.snd : ℝ)
    exact ⟨le_trans (by exact_mod_cast hf) (sub_le_sub_left hhi _),
      (sub_le_sub_left hlo _).trans (by exact_mod_cast hf')⟩
  · intro x hx
    have h₀ : (0 : ℝ) < P.fst := by exact_mod_cast hl
    have hπ : (P.snd : ℝ) ≤ π / 2 :=
      (show (P.snd : ℝ) ≤ 1 by exact_mod_cast hu).trans (by linarith [pi_gt_three])
    have hstart : -(π / 2) ≤ (P.fst : ℝ) := by linarith [pi_pos]
    have hs := (sin_bounds hl).1.trans (sin_le_sin_of_le_of_le_pi_div_two
      hstart (hx.2.trans hπ) hx.1)
    have ht := (sin_le_sin_of_le_of_le_pi_div_two (hstart.trans hx.1) hπ hx.2).trans
      (sin_bounds (hl.trans_le P.fst_le_snd)).2
    change _ ∈ Icc (G.fst : ℝ) (G.snd : ℝ)
    exact ⟨le_trans (by exact_mod_cast hg) (add_le_add_right hs 1),
      (add_le_add_right ht 1).trans (by exact_mod_cast hg')⟩
  · apply profileRoot_intersection hpos <;> rw [real_center] <;>
      simp only [real] <;> exact_mod_cast ‹_›

end ProfileRatInterval
end DelaunayDirect.EndRegions
