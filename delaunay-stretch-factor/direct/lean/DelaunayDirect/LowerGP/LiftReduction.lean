module

public import DelaunayDirect.LowerGP.LiftMinimum
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.LiftMinimum

variable {S : Finset Point} {x : Point} {b d : S → ℝ}

theorem cost_sub_smul (b d : S → ℝ) (r : ℝ) :
    cost (b - r • d) = cost b - r * cost d := by
  simp only [cost, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem sub_smul_mem_feasible (hb : b ∈ feasible S x)
    (hs : ∑ v, d v = 0) (hp : ∑ v, d v • (v : Point) = 0)
    {r : ℝ} (hr : ∀ v, r * d v ≤ b v) :
    b - r • d ∈ feasible S x := by
  refine ⟨fun v => sub_nonneg.mpr (hr v), ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hs, mul_zero, sub_zero, hb.2.1]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hp, smul_zero, sub_zero, hb.2.2]

theorem exists_sub_smul_mem_feasible (hb : b ∈ feasible S x) (hd : d ≠ 0)
    (hs : ∑ v, d v = 0) (hp : ∑ v, d v • (v : Point) = 0)
    (hsub : positiveSites d ⊆ positiveSites b) :
    ∃ r : ℝ, 0 < r ∧ b - r • d ∈ feasible S x ∧
      ∃ v ∈ positiveSites b, (b - r • d) v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  obtain ⟨u, -, hu⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero d hs
    ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨v, hv, hmin⟩ := (positiveSites d).exists_min_image (fun w => b w / d w)
    ⟨u, mem_positiveSites.mpr hu⟩
  have hdv := mem_positiveSites.mp hv
  have hr := div_pos (mem_positiveSites.mp (hsub hv)) hdv
  refine ⟨_, hr, sub_smul_mem_feasible hb hs hp ?_, v, hsub hv, ?_⟩
  · intro w
    rcases lt_or_ge 0 (d w) with hw | hw
    · exact (le_div_iff₀ hw).mp (hmin w (mem_positiveSites.mpr hw))
    · exact (mul_nonpos_of_nonneg_of_nonpos hr.le hw).trans (hb.1 w)
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hdv.ne').symm

theorem cost_nonpos_of_positiveSites_subset (hb : b ∈ minimizers S x)
    (hs : ∑ v, d v = 0) (hp : ∑ v, d v • (v : Point) = 0)
    (hsub : positiveSites d ⊆ positiveSites b) : cost d ≤ 0 := by
  by_cases hd : d = 0
  · simp [hd, cost]
  obtain ⟨r, hr, hf, -⟩ := exists_sub_smul_mem_feasible hb.1 hd hs hp hsub
  have hc : cost b ≤ cost (b - r • d) := (mem_minimizers_iff.mp hb).2 hf
  rw [cost_sub_smul] at hc
  exact nonpos_of_mul_nonpos_right ((le_sub_self_iff _).mp hc) hr

private theorem exists_signed_relation (hb : b ∈ feasible S x)
    (h : ¬ AffineIndependent ℝ (fun v : positiveSites b => (v.val : Point))) :
    ∃ d : S → ℝ, d ≠ 0 ∧ (∀ v, b v = 0 → d v = 0) ∧
      ∑ v, d v = 0 ∧ ∑ v, d v • (v : Point) = 0 ∧ 0 ≤ cost d := by
  classical
  rw [affineIndependent_iff_of_fintype] at h
  push Not at h
  obtain ⟨w, hw, hp, i, hi⟩ := h
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hp
  let d : S → ℝ := fun v => if hv : v ∈ positiveSites b then w ⟨v, hv⟩ else 0
  have hval (v : positiveSites b) : d v = w v := dite_eq_left v.property
  have hz (v : S) (hv : b v = 0) : d v = 0 := by simp [d, hv]
  have hd : d ≠ 0 := fun he => hi ((hval i).symm.trans (congrFun he i))
  have hsum : ∑ v, d v = 0 := by
    rw [← sum_positiveSites_eq_sum hb d hz, ← Finset.sum_coe_sort]
    simpa only [hval] using hw
  have hvec : ∑ v, d v • (v : Point) = 0 := by
    rw [← sum_positiveSites_eq_sum hb _ (fun v hv => by rw [hz v hv, zero_smul]),
      ← Finset.sum_coe_sort]
    simpa only [hval] using hp
  rcases le_total 0 (cost d) with hc | hc
  · exact ⟨d, hd, hz, hsum, hvec, hc⟩
  · refine ⟨-d, neg_ne_zero.mpr hd, fun v hv => by simp [hz v hv], ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hsum, neg_zero]
    · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hvec, neg_zero]
    · simpa only [cost, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_nonneg] using hc

theorem exists_feasible_ssubset_of_not_affineIndependent (hb : b ∈ feasible S x)
    (h : ¬ AffineIndependent ℝ (fun v : positiveSites b => (v.val : Point))) :
    ∃ c ∈ feasible S x, positiveSites c ⊂ positiveSites b ∧ cost c ≤ cost b := by
  obtain ⟨d, hd, hz, hs, hp, hc⟩ := exists_signed_relation hb h
  have hsub (c : S → ℝ) (hzero : ∀ v, b v = 0 → c v = 0) :
      positiveSites c ⊆ positiveSites b := by
    intro v hv
    by_contra hn
    exact (mem_positiveSites.mp hv).ne' (hzero v (eq_zero_of_notMem_positiveSites hb hn))
  obtain ⟨r, hr, hf, v, hv, he⟩ := exists_sub_smul_mem_feasible hb hd hs hp (hsub d hz)
  refine ⟨_, hf, ?_, ?_⟩
  · have hle := hsub (b - r • d) (fun u hu => by simp [hu, hz u hu])
    exact (Finset.ssubset_iff_of_subset hle).mpr ⟨v, hv, fun hpos =>
      (mem_positiveSites.mp hpos).ne' he⟩
  · rw [cost_sub_smul]
    exact sub_le_self _ (mul_nonneg hr.le hc)

theorem affineIndependent_positiveSites_weights (hx : x ∈ convexHull ℝ (S : Set Point)) :
    AffineIndependent ℝ (fun v : positiveSites (weights hx) => (v.val : Point)) := by
  by_contra h
  obtain ⟨c, hc, hsub, hle⟩ :=
    exists_feasible_ssubset_of_not_affineIndependent (weights_mem_feasible hx) h
  exact (cost_weights_lt_of_ssubset hx hc hsub).not_ge hle

theorem card_positiveSites_weights_le_three (hx : x ∈ convexHull ℝ (S : Set Point)) :
    (positiveSites (weights hx)).card ≤ 3 := by
  have h := (affineIndependent_positiveSites_weights hx).card_le_finrank_succ
  rw [Fintype.card_coe] at h
  exact h.trans (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq
    finrank_euclideanSpace_fin) 1)

end DelaunayDirect.LowerGP.LiftMinimum
