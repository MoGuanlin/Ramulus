module

public import DelaunayDirect.InitialReading.NumericCert
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

noncomputable section

namespace DelaunayDirect.InitialReading

open Set WeakPrice.IntegratedErrors
open scoped ContDiff NNReal

private theorem convex_Q : Convex ℝ Q :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

private theorem compact_Q : IsCompact Q :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private theorem lipschitzOnWith_join {a b g : Params → ℝ} {K : ℝ≥0}
    (ha : Continuous a) (hb : Continuous b)
    (hF : LipschitzOnWith K g (Q ∩ {q | a q ≤ b q}))
    (hG : LipschitzOnWith K g (Q ∩ {q | b q ≤ a q})) :
    LipschitzOnWith K g Q := by
  have cross (x y : Params) (hx : x ∈ Q) (hy : y ∈ Q) (hx' : a x ≤ b x) (hy' : b y ≤ a y) :
      dist (g x) (g y) ≤ K * dist x y := by
    obtain ⟨z, hz, he⟩ := (convex_segment x y).isPreconnected.intermediate_value₂
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) ha.continuousOn hb.continuousOn hx' hy'
    have hzQ := convex_Q.segment_subset hx hy hz
    refine (dist_triangle _ (g z) _).trans ?_
    rw [← dist_add_dist_of_mem_segment hz, mul_add]
    exact add_le_add (hF.dist_le_mul x ⟨hx, hx'⟩ z ⟨hzQ, he.le⟩)
      (hG.dist_le_mul z ⟨hzQ, he.ge⟩ y ⟨hy, hy'⟩)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total (a x) (b x) with hx' | hx' <;> rcases le_total (a y) (b y) with hy' | hy'
  · exact hF.dist_le_mul x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  · exact cross x y hx hy hx' hy'
  · rw [dist_comm, dist_comm x y]
    exact cross y x hy hx hy' hx'
  · exact hG.dist_le_mul x ⟨hx, hx'⟩ y ⟨hy, hy'⟩

namespace InitialNumericCert

variable (C : InitialNumericCert)

theorem lipschitz_upper :
    ∃ K, LipschitzOnWith K (fun q : Params => C.upper q.1 q.2.1 q.2.2) Q := by
  have hf : ContDiffOn ℝ ∞ (fun q : Params => C.f q.1 q.2.1 q.2.2) Q :=
    fun q hq => (C.smoothAt_f (R_pos hq.1 hq.2.1).ne' _).contDiffWithinAt
  have hg : ContDiffOn ℝ ∞ (fun q : Params => q.2.1 + C.f q.1 (-q.2.1) (1 - q.2.2)) Q := by
    refine contDiff_snd.fst.contDiffOn.add (hf.comp
      (f := fun q : Params => (q.1, -q.2.1, 1 - q.2.2)) (by fun_prop) ?_)
    exact fun q hq => ⟨hq.1, neg_mem hq.2.1, Icc.one_sub_mem hq.2.2⟩
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith (by simp) convex_Q compact_Q
  obtain ⟨L, hL⟩ := hg.exists_lipschitzOnWith (by simp) convex_Q compact_Q
  have hr : Continuous (fun q : Params => R q.1 q.2.1) := by unfold R bias; fun_prop
  refine ⟨max K L, lipschitzOnWith_join continuous_snd.snd hr ?_ ?_⟩
  · intro p hp q hq
    dsimp only
    rw [C.upper_of_le hp.2, C.upper_of_le hq.2]
    exact hK.weaken (le_max_left K L) hp.1 hq.1
  · intro p hp q hq
    dsimp only
    rw [C.upper_of_ge hp.1.1 hp.1.2.1 hp.2, C.upper_of_ge hq.1.1 hq.1.2.1 hq.2]
    exact hL.weaken (le_max_right K L) hp.1 hq.1

theorem lipschitz_g : ∃ K, LipschitzOnWith K C.g Q := by
  let U : Set Params := Icc (1 / 2) 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1
  have ht : ContDiffOn ℝ ∞ (fun q : Params => (tau q.1, q.2)) U := by
    refine ContDiffOn.prodMk ?_ contDiff_snd.contDiffOn
    refine (contDiff_const.sub contDiff_fst).contDiffOn.fun_div contDiff_fst.contDiffOn ?_
    exact fun q hq => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hq.1.1).ne'
  obtain ⟨L, hL⟩ := ht.exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨K, hK⟩ := C.lipschitz_upper
  have hu := hK.comp hL (fun q hq => ⟨tau_mem hq.1, hq.2⟩)
  refine ⟨K * L, lipschitzOnWith_join (a := fun _ => 1 / 2) continuous_const continuous_fst ?_ ?_⟩
  · rintro ⟨t, k, x⟩ hp ⟨u, m, y⟩ hq
    rw [C.g_upper hp.2, C.g_upper hq.2]
    exact hu (x := (t, k, x)) ⟨⟨hp.2, hp.1.1.2⟩, hp.1.2⟩
      (y := (u, m, y)) ⟨⟨hq.2, hq.1.1.2⟩, hq.1.2⟩
  · refine LipschitzOnWith.of_dist_le_mul ?_
    rintro ⟨t, k, x⟩ hp ⟨u, m, y⟩ hq
    rw [C.g_lower hp.2 hp.1.2.1, C.g_lower hq.2 hq.1.2.1, dist_neg_neg]
    simpa only [Function.comp_apply, Prod.dist_eq, dist_sub_left, dist_neg_neg] using
      hu.dist_le_mul (1 - t, -k, x) ⟨reflect_mem ⟨hp.1.1.1, hp.2⟩, neg_mem hp.1.2.1, hp.1.2.2⟩
        (1 - u, -m, y) ⟨reflect_mem ⟨hq.1.1.1, hq.2⟩, neg_mem hq.1.2.1, hq.1.2.2⟩

theorem locallyLipschitz_g : LocallyLipschitzOn angularStrip C.g := by
  obtain ⟨K, hK⟩ := C.lipschitz_g
  exact fun _ _ => ⟨K, angularStrip, self_mem_nhdsWithin,
    hK.mono fun _ hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩⟩

end InitialNumericCert

end DelaunayDirect.InitialReading
