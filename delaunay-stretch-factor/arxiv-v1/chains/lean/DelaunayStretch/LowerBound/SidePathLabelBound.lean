module

public import DelaunayStretch.LowerBound.LocalExcursionLabels
public import DelaunayStretch.LowerBound.SidePathLabels
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Order.IntermediateValue

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Filter
open scoped Topology

variable {R : ODERootData} {C : LowerNumericCertificate R} {n : ℕ}

namespace SidePathLimit

variable {hn : 0 < n} (γ : SidePathLimit C hn) {s t η : ℝ}

theorem exists_radius_dist_pathLabel_le_on_visitTimes (ht : t ∈ γ.visitTimes) (hη : 0 < η) :
    ∃ δ > 0, ∀ r ∈ γ.visitTimes, dist r t < δ →
      dist (γ.pathLabel r) (γ.pathLabel t) ≤ (1 + η) * dist r t := by
  obtain ⟨δ, hδ, h⟩ := exists_radius_abs_excursionLabel_sub_le C hn (γ.curve t) hη
  refine ⟨δ, hδ, fun r hr hd => ?_⟩
  have hl := γ.lipschitzOnWith.mono (Icc_subset_Icc_right (sideLiminf_mem_Ioo C hn).2.le)
  have hrt : dist (γ.curve r) (γ.curve t) ≤ dist r t := by
    simpa only [NNReal.coe_one, one_mul] using hl.dist_le_mul r hr.1 t ht.1
  rw [γ.pathLabel_of_mem hr, γ.pathLabel_of_mem ht, Real.dist_eq]
  exact (h _ hr.2 (hrt.trans_lt hd)).trans
    (mul_le_mul_of_nonneg_left hrt (add_nonneg zero_le_one hη.le))

private theorem dist_le_mul_of_between {f : ℝ → ℝ} {r K : ℝ} (hr : r ∈ uIcc s t)
    (hsr : dist (f s) (f r) ≤ K * dist s r) (hrt : dist (f r) (f t) ≤ K * dist r t) :
    dist (f s) (f t) ≤ K * dist s t := by
  rw [← segment_eq_uIcc] at hr
  rw [← dist_add_dist_of_mem_segment hr, mul_add]
  exact (dist_triangle _ _ _).trans (add_le_add hsr hrt)

theorem eventually_dist_pathLabel_le_of_mem_visitTimes (hn₂ : 2 ≤ n)
    (ht : t ∈ γ.visitTimes) (hη : 0 < η) :
    ∀ᶠ s in 𝓝[Icc 0 (sideLiminf C n)] t,
      dist (γ.pathLabel s) (γ.pathLabel t) ≤ (1 + η) * dist s t := by
  obtain ⟨δ, hδ, h⟩ := γ.exists_radius_dist_pathLabel_le_on_visitTimes ht hη
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, ?_⟩
  rintro s ⟨hd, hs⟩
  obtain ⟨r, hr, hb, hsr⟩ := γ.exists_visit_between hn₂ ht hs
  rw [uIcc_comm] at hb
  rw [dist_comm, dist_comm r] at hsr
  exact dist_le_mul_of_between hb
    (hsr.trans (le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_right hη.le)))
    (h r hr ((Real.dist_right_le_of_mem_uIcc hb).trans_lt hd))

theorem eventually_dist_pathLabel_le (hn₂ : 2 ≤ n) (ht : t ∈ Icc 0 (sideLiminf C n))
    (hη : 0 < η) :
    ∀ᶠ s in 𝓝[Icc 0 (sideLiminf C n)] t,
      dist (γ.pathLabel s) (γ.pathLabel t) ≤ (1 + η) * dist s t := by
  by_cases he : t ∈ γ.visitTimes
  · exact γ.eventually_dist_pathLabel_le_of_mem_visitTimes hn₂ he hη
  obtain ⟨hg, hi⟩ := γ.gap_of_notMem_visitTimes ht he
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hi.1 hi.2)] with s hs
  exact (hg.dist_pathLabel_le hn₂ (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hi)).trans
    (le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_right hη.le))

theorem continuousOn_pathLabel (hn₂ : 2 ≤ n) :
    ContinuousOn γ.pathLabel (Icc 0 (sideLiminf C n)) := by
  intro t ht
  have hd : Tendsto (fun s => dist s t) (𝓝[Icc 0 (sideLiminf C n)] t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp continuousWithinAt_id.tendsto
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (γ.eventually_dist_pathLabel_le hn₂ ht zero_lt_one) ?_)
  simpa only [mul_zero] using hd.const_mul (1 + 1)

theorem dist_pathLabel_le_mul_of_le (hn₂ : 2 ≤ n) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ sideLiminf C n) (hη : 0 < η) :
    dist (γ.pathLabel t) (γ.pathLabel s) ≤ (1 + η) * dist t s := by
  let S := {u | dist (γ.pathLabel u) (γ.pathLabel s) ≤ (1 + η) * dist u s}
  have hc := (γ.continuousOn_pathLabel hn₂).mono (Icc_subset_Icc hs ht)
  have hclosed : IsClosed (S ∩ Icc s t) := by
    have hleft : ContinuousOn (fun u => dist (γ.pathLabel u) (γ.pathLabel s)) (Icc s t) :=
      continuous_dist.comp_continuousOn (hc.prodMk continuousOn_const)
    have hright : Continuous (fun u => (1 + η) * dist u s) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    rw [inter_comm]
    exact (hleft.prodMk hright.continuousOn).preimage_isClosed_of_isClosed
      isClosed_Icc OrderClosedTopology.isClosed_le'
  refine hclosed.mem_of_ge_of_forall_exists_gt (by simp [S]) hst ?_
  rintro u ⟨hu, hsu, hut⟩
  have huT : u ∈ Ico 0 (sideLiminf C n) := ⟨hs.trans hsu, hut.trans_le ht⟩
  have hstep := (γ.eventually_dist_pathLabel_le hn₂ (Ico_subset_Icc_self huT) hη).filter_mono
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem huT))
  obtain ⟨v, hv, huv, hvt⟩ := (hstep.and (Ioc_mem_nhdsGT hut)).exists
  exact ⟨v, dist_le_mul_of_between (mem_uIcc_of_ge hsu huv.le) hv hu, huv, hvt⟩

theorem dist_pathLabel_le (hn₂ : 2 ≤ n) (hs : s ∈ Icc 0 (sideLiminf C n))
    (ht : t ∈ Icc 0 (sideLiminf C n)) :
    dist (γ.pathLabel s) (γ.pathLabel t) ≤ dist s t := by
  have hlim : Tendsto (fun η : ℝ => (1 + η) * dist s t) (𝓝[>] 0) (𝓝 (dist s t)) := by
    have h := (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    simpa only [id_eq, add_zero, one_mul] using (h.const_add 1).mul_const (dist s t)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rcases le_total t s with h | h
  · exact γ.dist_pathLabel_le_mul_of_le hn₂ ht.1 h hs.2 hη
  · rw [dist_comm, dist_comm s]
    exact γ.dist_pathLabel_le_mul_of_le hn₂ hs.1 h ht.2 hη

end SidePathLimit

variable (C)

theorem P_le_sideLiminf (hn₂ : 2 ≤ n) : (twoWingChain C n).P ≤ sideLiminf C n := by
  have hn : 0 < n := by omega
  obtain ⟨γ⟩ := nonempty_sidePathLimit C hn
  have h := γ.dist_pathLabel_le hn₂ γ.arrival_mem_visitTimes.1 γ.zero_mem_visitTimes.1
  rw [γ.pathLabel_arrival, γ.pathLabel_zero, Real.dist_eq, Real.dist_eq,
    sub_zero, sub_zero, abs_of_pos (sideLiminf_mem_Ioo C hn).1] at h
  exact (le_abs_self _).trans h

theorem sideLiminf_eq_P (hn₂ : 2 ≤ n) : sideLiminf C n = (twoWingChain C n).P :=
  le_antisymm (sideLiminf_bounds C (show 0 < n by omega)).2.2.1 (P_le_sideLiminf C hn₂)

theorem tendsto_d_m (hn₂ : 2 ≤ n) :
    Tendsto (d_m C n) atTop (𝓝 (twoWingChain C n).P) := by
  have h := eventually_d_m_mem_Icc C (show 0 < n by omega)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => h.mono fun _ hm => hm.2.trans_lt hb⟩
  rw [← sideLiminf_eq_P C hn₂] at ha
  exact eventually_lt_of_lt_liminf ha (isBoundedUnder_of_eventually_ge (h.mono fun _ hm => hm.1))

end DelaunayStretch.LowerBound.TwoWingChain
