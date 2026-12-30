import DelaunayChains.LimitFigure.ProfileContinuity
import Mathlib.Analysis.ODE.ExistUnique

namespace DelaunayChains.LimitFigure

open Set Metric
open scoped NNReal

structure IsLinearVariation (A B : ℝ → ℝ) (a b z : ℝ) (y : ℝ → ℝ) : Prop where
  initial : y a = z
  deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y (A t + y t * B t) (Icc a b) t

namespace IsLinearVariation

variable {A B y : ℝ → ℝ} {a b z x t : ℝ}

theorem continuousOn (hy : IsLinearVariation A B a b z y) : ContinuousOn y (Icc a b) :=
  fun u hu => (hy.deriv u hu).continuousWithinAt

theorem integral (hy : IsLinearVariation A B a b z y)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hx : x ∈ Icc a b) (ht : t ∈ Icc a b) (hxt : x ≤ t) :
    y t - y x = ∫ u in x..t, A u + y u * B u := by
  have hI : Icc x t ⊆ Icc a b := Icc_subset_Icc hx.1 ht.2
  have hv := hA.add (hy.continuousOn.mul hB)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxt
    (hy.continuousOn.mono hI) ?_ ((hv.mono hI).intervalIntegrable_of_Icc hxt)).symm
  intro u hu
  exact ((hy.deriv u (hI (mem_Icc_of_Ioo hu))).mono hI).hasDerivAt (Icc_mem_nhds hu.1 hu.2)

private theorem exists_short (z : ℝ) (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    {K : ℝ≥0} (hK : ∀ u ∈ Icc a b, ‖B u‖ ≤ K) (hlen : (K + 1 : ℝ) * (b - a) ≤ 1) :
    ∃ y, IsLinearVariation A B a b z y := by
  let f := fun u w => A u + w * B u
  have hc (w : ℝ) : ContinuousOn (fun u => f u w) (Icc a b) :=
    hA.add (continuousOn_const.mul hB)
  have hl (u) (hu : u ∈ Icc a b) : LipschitzWith K (f u) := by
    refine LipschitzWith.of_dist_le_mul fun w v => ?_
    dsimp only [f]
    rw [dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, mul_comm, dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)
  obtain ⟨r, hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc z)
  let R := r.toNNReal
  let a₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  have hp : IsPicardLindelof f a₀ z R 0 ((K + 1) * R) K := by
    refine ⟨fun u hu => (hl u hu).lipschitzOnWith, fun w _ => hc w, ?_, ?_⟩
    · intro u hu w hw
      refine (norm_le_norm_sub_add (f u w) (f u z)).trans ?_
      rw [← dist_eq_norm, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
      exact add_le_add ((hl u hu).dist_le_mul w z |>.trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) K.coe_nonneg))
        ((hr u hu).trans (Real.le_coe_toNNReal r))
    · change ↑((K + 1) * R) * max (b - a) (a - a) ≤ (R : ℝ) - ↑(0 : ℝ≥0)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), NNReal.coe_zero, sub_zero,
        NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, mul_right_comm]
      exact mul_le_of_le_one_left R.coe_nonneg hlen
  obtain ⟨v, hv, hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨v, hv, hd⟩

private theorem join {v : ℝ → ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hy : IsLinearVariation A B a x z y) (hv : IsLinearVariation A B x b (y x) v) :
    ∃ w, IsLinearVariation A B a b z w := by
  let w := fun u => if u ≤ x then y u else v u
  have he : EqOn w y (Icc a x) := fun _ hu => ite_eq_left hu.2
  have he' : EqOn w v (Icc x b) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | h
    · exact (ite_eq_left le_rfl).trans hv.initial.symm
    · exact ite_eq_right h.not_ge
  have hd {l r c : ℝ} {g : ℝ → ℝ} (hg : IsLinearVariation A B l r c g)
      (h : EqOn w g (Icc l r)) (u : ℝ) :
      HasDerivWithinAt w (A u + w u * B u) (Icc l r) u := by
    by_cases hu : u ∈ Icc l r
    · rw [h hu]
      exact (hg.deriv u hu).congr_of_mem (fun _ ht => h ht) hu
    · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
        (HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq]))
  refine ⟨w, (he (left_mem_Icc.mpr hax)).trans hy.initial, fun u _ => ?_⟩
  rw [← Icc_union_Icc_eq_Icc hax hxb]
  exact (hd hy he u).union (hd hv he' u)

theorem exists_solution (z : ℝ) (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b)) :
    ∃ y, IsLinearVariation A B a b z y := by
  obtain ⟨k, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let K := k.toNNReal
  obtain ⟨δ, hδ, hKδ⟩ := exists_pos_mul_lt zero_lt_one ((K : ℝ) + 1)
  have local_step {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) (hlr : l ≤ r)
      (hlen : r - l ≤ δ) (c : ℝ) : ∃ v, IsLinearVariation A B l r c v := by
    have hI := Icc_subset_Icc hl hr
    exact exists_short c hlr (hA.mono hI) (hB.mono hI) (K := K)
      (fun u hu => (hk u (hI hu)).trans (Real.le_coe_toNNReal k))
      ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans hKδ.le)
  obtain ⟨n, hn⟩ := exists_lt_nsmul hδ (b - a)
  rw [nsmul_eq_mul] at hn
  suffices ∀ m : ℕ, ∀ r ∈ Icc a b, r - a ≤ m * δ → ∃ y, IsLinearVariation A B a r z y from
    this n b (right_mem_Icc.mpr hab) hn.le
  intro m
  induction m with
  | zero =>
    intro r hr h
    rw [Nat.cast_zero, zero_mul] at h
    exact local_step le_rfl hr.2 hr.1 (h.trans hδ.le) z
  | succ m ih =>
    intro r hr h
    rw [Nat.cast_succ, add_mul, one_mul] at h
    let l := max a (r - δ)
    have hl : a ≤ l := le_max_left _ _
    have hlr : l ≤ r := max_le hr.1 (sub_le_self _ hδ.le)
    have hla : l - a ≤ m * δ := sub_le_iff_le_add.mpr
      (max_le (le_add_of_nonneg_left (by positivity)) (by linarith only [h]))
    have hrl : r - l ≤ δ := sub_le_comm.mp (show r - δ ≤ l from le_max_right _ _)
    obtain ⟨y, hy⟩ := ih l ⟨hl, hlr.trans hr.2⟩ hla
    obtain ⟨v, hv⟩ := local_step hl hr.2 hlr hrl (y l)
    exact join hl hlr hy hv

theorem stability (hy : IsLinearVariation A B a b z y)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b)) :
    ∃ L : ℝ, 0 < L ∧ ∀ {w v : ℝ → ℝ} {ε : ℝ},
      ContinuousOn w (Icc a b) → ContinuousOn v (Icc a b) →
      (∀ l ∈ Icc a b, ∀ r ∈ Icc a b, l ≤ r → w r - w l = ∫ u in l..r, v u) →
      (∀ u ∈ Icc a b, |v u - (A u + w u * B u)| ≤ ε) →
      ∀ t ∈ Icc a b, |w t - y t| ≤ L * max ε |w a - z| := by
  obtain ⟨k, hk⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let K := max k 0
  have hK : 0 ≤ K := le_max_right _ _
  obtain ⟨L, hL, h⟩ := exists_integral_error_bound a b (K + 1) (by positivity)
  refine ⟨L, hL, ?_⟩
  intro w v ε hw hv hi he t ht
  rw [← hy.initial]
  refine h (d := fun u => w u - y u) (v := fun u => v u - (A u + y u * B u))
    (hw.sub hy.continuousOn) ?_ ?_ t ht
  · intro l hl r hr hlr
    have hI : Icc l r ⊆ Icc a b := Icc_subset_Icc hl.1 hr.2
    have hc : ContinuousOn (fun u => A u + y u * B u) (Icc a b) :=
      hA.add (hy.continuousOn.mul hB)
    rw [intervalIntegral.integral_sub ((hv.mono hI).intervalIntegrable_of_Icc hlr)
      ((hc.mono hI).intervalIntegrable_of_Icc hlr), ← hi l hl r hr hlr,
      ← hy.integral hA hB hl hr hlr]
    ring
  · intro u hu
    have hb : |B u| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact (hk u hu).trans (le_max_left _ _)
    let M := max ε |w u - y u|
    have hd : |w u - y u| ≤ M := le_max_right _ _
    calc
      _ = |(v u - (A u + w u * B u)) + (w u - y u) * B u| := by congr 1; ring
      _ ≤ M + M * K := by
        refine (abs_add_le _ _).trans (add_le_add ((he u hu).trans (le_max_left _ _)) ?_)
        rw [abs_mul]
        exact mul_le_mul hd hb (abs_nonneg _) ((abs_nonneg _).trans hd)
      _ = (K + 1) * M := by ring

theorem unique_of_integral (hy : IsLinearVariation A B a b z y)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    {w : ℝ → ℝ} (h₀ : w a = z) (hw : ContinuousOn w (Icc a b))
    (hi : ∀ l ∈ Icc a b, ∀ r ∈ Icc a b, l ≤ r →
      w r - w l = ∫ u in l..r, A u + w u * B u) :
    EqOn w y (Icc a b) := by
  obtain ⟨L, _, h⟩ := hy.stability hA hB
  intro u hu
  have he := h (ε := 0) hw (hA.add (hw.mul hB)) hi (by intros; simp) u hu
  simpa [h₀, sub_eq_zero] using he

theorem unique (hy : IsLinearVariation A B a b z y)
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    {w : ℝ → ℝ} (hw : IsLinearVariation A B a b z w) : EqOn w y (Icc a b) :=
  hy.unique_of_integral hA hB hw.initial hw.continuousOn
    (fun _ hl _ hr => hw.integral hA hB hl hr)

end IsLinearVariation

end DelaunayChains.LimitFigure
