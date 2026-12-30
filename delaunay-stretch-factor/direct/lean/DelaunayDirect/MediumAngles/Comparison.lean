module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Order.Monotone.Union
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

public section

namespace DelaunayDirect.MediumAngles

open Filter Set Topology

variable {a b : ℝ} {f : ℝ → ℝ}

theorem monotoneOn_of_rightSlopes (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ico a b, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] x, -ε < slope f x y) :
    MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  have perturbed (ε : ℝ) (hε : 0 < ε) : f x + ε * x ≤ f y + ε * y := by
    have cont : ContinuousOn (fun t => f t + ε * t) (Icc x y) :=
      (hc.mono (Icc_subset_Icc hx.1 hy.2)).add (continuousOn_const.mul continuousOn_id)
    obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy) cont
    rcases hz.2.eq_or_lt with rfl | hzy
    · exact hm (left_mem_Icc.mpr hxy)
    obtain ⟨w, hw, hs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hzy)).and
      (hd z ⟨hx.1.trans hz.1, hzy.trans_le hy.2⟩ ε hε)).exists
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hw.1)] at hs
    have hmax : f w + ε * w ≤ f z + ε * z := hm ⟨hz.1.trans hw.1.le, hw.2.le⟩
    linarith
  have lim (t : ℝ) : Tendsto (fun ε => f t + ε * t) (𝓝[>] (0 : ℝ)) (𝓝 (f t)) := by
    have h : Tendsto (fun ε => f t + ε * t) (𝓝[>] (0 : ℝ)) (𝓝 (f t + 0 * t)) :=
      tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.mul tendsto_const_nhds))
    rwa [zero_mul, add_zero] at h
  exact le_of_tendsto_of_tendsto (lim x) (lim y) (eventually_mem_nhdsWithin.mono perturbed)

theorem monotoneOn_of_lowerRight (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ico a b, 0 ≤ liminf (fun y => (slope f x y : EReal)) (𝓝[>] x)) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_rightSlopes hc
  intro x hx ε hε
  have hn : ((-ε : ℝ) : EReal) < 0 := by simp [hε]
  exact (eventually_lt_of_lt_liminf (hn.trans_le (hd x hx))).mono
    fun _ hy => EReal.coe_lt_coe_iff.mp hy

theorem antitoneOn_of_upperRight (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ico a b, limsup (fun y => (slope f x y : EReal)) (𝓝[>] x) ≤ 0) :
    AntitoneOn f (Icc a b) := by
  suffices MonotoneOn (fun x => -f x) (Icc a b) by simpa using this.neg
  apply monotoneOn_of_rightSlopes hc.neg
  intro x hx ε hε
  have hp : (0 : EReal) < ε := by simp [hε]
  filter_upwards [eventually_lt_of_limsup_lt ((hd x hx).trans_lt hp)] with y hy
  rw [slope_neg_fun, Pi.neg_apply, Pi.neg_apply, neg_lt_neg_iff]
  exact EReal.coe_lt_coe_iff.mp hy

private theorem mono_closure {s : Set ℝ} (hc : ContinuousOn f (closure s))
    (hm : MonotoneOn f s) : MonotoneOn f (closure s) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨z, hxz, hzy⟩ := exists_between hlt
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have := mem_closure_iff_nhdsWithin_neBot.mp hy
  apply le_of_tendsto ((hc x hx).mono subset_closure)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxz)] with u hu huz
  apply ge_of_tendsto ((hc y hy).mono subset_closure)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hzy)] with v hv hzv
  exact hm hu hv (le_trans (le_of_lt huz) (le_of_lt hzv))

theorem monotoneOn_glue {s : Set ℝ} (hc : ContinuousOn f (Icc a b))
    (hs : MonotoneOn f (Icc a b ∩ s))
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, Disjoint (Ioo x y) s → MonotoneOn f (Ioo x y)) :
    MonotoneOn f (Icc a b) := by
  have gap (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hxy : x ≤ y) (h : Disjoint (Ioo x y) s) : f x ≤ f y := by
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hcont := hc.mono (Icc_subset_Icc hx.1 hy.2)
    rw [← closure_Ioo hlt.ne] at hcont
    have hm := mono_closure hcont (hg x hx y hy h)
    rw [closure_Ioo hlt.ne] at hm
    exact hm (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt.le
  intro x hx y hy hxy
  let E := Icc x y ∩ s
  have sub : closure E ⊆ Icc x y := closure_minimal inter_subset_left isClosed_Icc
  have sub' := Icc_subset_Icc hx.1 hy.2
  by_cases hn : E.Nonempty
  · have compact := isCompact_Icc.of_isClosed_subset isClosed_closure sub
    obtain ⟨u, hu⟩ := compact.exists_isLeast hn.closure
    obtain ⟨v, hv⟩ := compact.exists_isGreatest hn.closure
    have hm := mono_closure (hc.mono (sub.trans sub')) (hs.mono (inter_subset_inter_left _ sub'))
    have hu' := sub hu.1
    have hv' := sub hv.1
    refine (gap x u hx (sub' hu') hu'.1 ?_).trans
      ((hm hu.1 hv.1 (hu.2 hv.1)).trans (gap v y (sub' hv') hy hv'.2 ?_))
    · exact disjoint_left.mpr fun _ hz hzs => hz.2.not_ge
        (hu.2 (subset_closure ⟨⟨hz.1.le, hz.2.le.trans hu'.2⟩, hzs⟩))
    · exact disjoint_left.mpr fun _ hz hzs => hz.1.not_ge
        (hv.2 (subset_closure ⟨⟨hv'.1.trans hz.1.le, hz.2.le⟩, hzs⟩))
  exact gap x y hx hy hxy (disjoint_left.mpr fun z hz hzs => hn ⟨z, Ioo_subset_Icc_self hz, hzs⟩)

theorem antitoneOn_glue {s : Set ℝ} (hc : ContinuousOn f (Icc a b))
    (hs : AntitoneOn f (Icc a b ∩ s))
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, Disjoint (Ioo x y) s → AntitoneOn f (Ioo x y)) :
    AntitoneOn f (Icc a b) := by
  have hm := monotoneOn_glue hc.neg hs.neg fun x hx y hy h => (hg x hx y hy h).neg
  simpa using hm.neg

theorem strictMonoOn_Icc_glue {c : ℝ} (hl : a ≤ c) (hu : c ≤ b)
    (h₁ : StrictMonoOn f (Icc a c)) (h₂ : StrictMonoOn f (Icc c b)) :
    StrictMonoOn f (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc hl hu]
  exact h₁.union h₂ (isGreatest_Icc hl) (isLeast_Icc hu)

end DelaunayDirect.MediumAngles
