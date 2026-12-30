module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Convex.Combination

@[expose] public noncomputable section

namespace DelaunayChains.IntegerCoordinates
open Finset

def Q (p : Pt) : ℝ := ‖p‖ ^ 2

private def lift (p : Pt) : Pt × ℝ := (p, Q p)

variable {S t : Finset Pt} {z : Pt} {c : ℝ} {w : Pt → ℝ}

structure Combination (t : Finset Pt) (w : Pt → ℝ) (z : Pt) (c : ℝ) : Prop where
  nonneg : ∀ p ∈ t, 0 ≤ w p
  mass : ∑ p ∈ t, w p = 1
  proj : ∑ p ∈ t, w p • p = z
  height : ∑ p ∈ t, w p * Q p = c

private theorem lifted_mem_iff :
    (z, c) ∈ convexHull ℝ (lift '' (t : Set Pt)) ↔ ∃ w, Combination t w z c := by
  classical
  have hi : Function.Injective lift := fun _ _ h => congrArg Prod.fst h
  rw [← coe_image, mem_convexHull']
  simp only [sum_image hi.injOn, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  constructor
  · rintro ⟨f, hf, hm, hz, hc⟩
    exact ⟨f ∘ lift, fun p hp => hf _ (mem_image_of_mem _ hp), hm, hz, hc⟩
  · rintro ⟨f, hf⟩
    refine ⟨f ∘ Prod.fst, ?_, hf.mass, hf.proj, hf.height⟩
    exact forall_mem_image.mpr hf.nonneg

theorem first_zero_step {g : Pt → ℝ} (hw : ∀ p ∈ t, 0 ≤ w p)
    (hg : ∃ p ∈ t, 0 < g p) :
    ∃ i ∈ t, 0 < g i ∧ ∀ p ∈ t, 0 ≤ w p - w i / g i * g p := by
  classical
  obtain ⟨i, hi, hmin⟩ := (t.filter fun p => 0 < g p).exists_min_image
    (fun p => w p / g p) (by simpa [Finset.Nonempty] using hg)
  obtain ⟨hi, hgi⟩ := mem_filter.mp hi
  refine ⟨i, hi, hgi, fun p hp => sub_nonneg.mpr ?_⟩
  rcases lt_or_ge 0 (g p) with h | h
  · exact (le_div_iff₀ h).mp (hmin p (mem_filter.mpr ⟨hp, h⟩))
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw i hi) hgi.le) h).trans (hw p hp)

private theorem descent_direction (h : ¬AffineIndependent ℝ ((↑) : t → Pt)) :
    ∃ g : Pt → ℝ, ∑ p ∈ t, g p • p = 0 ∧ ∑ p ∈ t, g p = 0 ∧
      (∃ p ∈ t, 0 < g p) ∧ 0 ≤ ∑ p ∈ t, g p * Q p := by
  obtain ⟨g, hz, hm, hn⟩ := exists_nontrivial_relation_sum_zero_of_not_affine_ind h
  rcases le_total 0 (∑ p ∈ t, g p * Q p) with hq | hq
  · exact ⟨g, hz, hm, exists_pos_of_sum_zero_of_exists_nonzero g hm hn, hq⟩
  have hm' : ∑ p ∈ t, -g p = 0 := by rw [sum_neg_distrib, hm, neg_zero]
  refine ⟨fun p => -g p, by simp [hz], hm',
    exists_pos_of_sum_zero_of_exists_nonzero _ hm' (by simpa using hn), ?_⟩
  simpa only [neg_mul, sum_neg_distrib, neg_nonneg] using hq

private theorem minimal_support (hw : Combination t w z c)
    (hmin : ∀ u ⊆ t, ∀ f d, Combination u f z d → d ≤ c → t.card ≤ u.card) :
    (∀ p ∈ t, 0 < w p) ∧ AffineIndependent ℝ ((↑) : t → Pt) := by
  classical
  have no_zero {f d} (hf : Combination t f z d) (hd : d ≤ c) (i : Pt) (hi : i ∈ t)
      (h0 : f i = 0) : False := by
    apply (card_lt_card (erase_ssubset hi)).not_ge
    apply hmin _ (erase_subset i t) f d _ hd
    refine ⟨fun p hp => hf.nonneg p (mem_of_mem_erase hp), (t.sum_erase h0).trans hf.mass, ?_, ?_⟩
    · rw [sum_erase_eq_sub hi, hf.proj, h0, zero_smul, sub_zero]
    · rw [sum_erase_eq_sub hi, hf.height, h0, zero_mul, sub_zero]
  refine ⟨fun p hp => (hw.nonneg p hp).lt_of_ne fun he => no_zero hw le_rfl p hp he.symm, ?_⟩
  by_contra h
  obtain ⟨g, hz, hm, hg, hq⟩ := descent_direction h
  obtain ⟨i, hi, hgi, hk⟩ := first_zero_step hw.nonneg hg
  let r := w i / g i
  have hr := div_nonneg (hw.nonneg i hi) hgi.le
  apply no_zero (f := fun p => w p - r * g p) (d := c - r * ∑ p ∈ t, g p * Q p)
    _ (sub_le_self _ (mul_nonneg hr hq)) i hi (by simp [r, hgi.ne'])
  refine ⟨hk, ?_, ?_, ?_⟩
  · rw [sum_sub_distrib, ← mul_sum, hm, hw.mass, mul_zero, sub_zero]
  · simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hz, hw.proj, smul_zero, sub_zero]
  · simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, hw.height]

theorem exists_lowest_combination (hz : z ∈ convexHull ℝ (S : Set Pt)) :
    ∃ t ⊆ S, ∃ w c, Combination t w z c ∧ (∀ p ∈ t, 0 < w p) ∧
      AffineIndependent ℝ ((↑) : t → Pt) ∧
      ∀ u ⊆ S, ∀ f d, Combination u f z d → c ≤ d := by
  classical
  let K := convexHull ℝ (lift '' (S : Set Pt))
  have hc : IsCompact (K ∩ {a | a.1 = z}) :=
    ((S.finite_toSet.image lift).isCompact_convexHull ℝ).inter_right
      (isClosed_eq continuous_fst continuous_const)
  obtain ⟨f, hf, hm, hfz⟩ := mem_convexHull'.mp hz
  have hne : (K ∩ {a | a.1 = z}).Nonempty :=
    ⟨(z, ∑ p ∈ S, f p * Q p), lifted_mem_iff.mpr ⟨f, hf, hm, hfz, rfl⟩, rfl⟩
  obtain ⟨⟨x, c⟩, ⟨hcK, hx⟩, hlow⟩ := hc.exists_isMinOn hne continuous_snd.continuousOn
  change x = z at hx
  subst x
  have low (u : Finset Pt) (hu : u ⊆ S) (g d) (hg : Combination u g z d) : c ≤ d :=
    hlow (a := (z, d)) ⟨convexHull_mono (Set.image_mono (coe_subset.mpr hu))
      (lifted_mem_iff.mpr ⟨g, hg⟩), rfl⟩
  let A := S.powerset.filter fun u => ∃ w, Combination u w z c
  have hS : S ∈ A := mem_filter.mpr ⟨mem_powerset_self _, lifted_mem_iff.mp hcK⟩
  obtain ⟨t, ht, hmin⟩ := A.exists_min_image card ⟨S, hS⟩
  obtain ⟨ht, w, hw⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp ht
  have hs := minimal_support hw fun u hu g d hg hd => hmin u (mem_filter.mpr
    ⟨mem_powerset.mpr (hu.trans hsub), g, (hd.antisymm (low u (hu.trans hsub) g d hg)) ▸ hg⟩)
  exact ⟨t, hsub, w, c, hw, hs.1, hs.2, low⟩

end DelaunayChains.IntegerCoordinates
