module

public import DelaunayStretch.Criticality.FinitePropagation
import Mathlib.Topology.Sequences

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Set
open scoped Real Topology

namespace Disk

variable (O : Disk) {s : Side}

theorem arcHalfAngle_le_pi_div_two (hc : s.height O.center ≤ 0) :
    O.arcHalfAngle s ≤ π / 2 :=
  Real.arccos_le_pi_div_two.mpr (div_nonneg (neg_nonneg.mpr hc) O.radius_pos.le)

theorem strictMonoOn_x_arcPoint (hc : s.height O.center ≤ 0) :
    StrictMonoOn (fun θ => x (O.arcPoint s θ))
      (Icc (-(O.arcHalfAngle s)) (O.arcHalfAngle s)) := by
  have ha := O.arcHalfAngle_le_pi_div_two hc
  have hsub := Icc_subset_Icc (neg_le_neg ha) ha
  intro a ha' b hb' hab
  simp only [O.x_arcPoint]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (Real.strictMonoOn_sin (hsub ha') (hsub hb') hab) O.radius_pos) _

theorem x_le_iff_arcPos_le (h : |y O.center| < O.radius) (hc : s.height O.center ≤ 0)
    {p q : Pt} (hp : p ∈ O.circle) (hsp : 0 ≤ s.height p)
    (hq : q ∈ O.circle) (hsq : 0 ≤ s.height q) :
    x p ≤ x q ↔ O.arcPos s p ≤ O.arcPos s q := by
  simpa only [O.arcPoint_arcPos s hp, O.arcPoint_arcPos s hq] using
    (O.strictMonoOn_x_arcPoint hc).le_iff_le
      ((O.arcPos_mem_iff s h hp).mpr hsp) ((O.arcPos_mem_iff s h hq).mpr hsq)

end Disk

namespace DiskChain

variable {n : ℕ} {i : Fin (n + 1)} {s : Side}

theorem entrance_x_le_exit_x (C : DiskChain n) (hc : s.height (C.disk i).center ≤ 0) :
    x (C.pos (tag i.castSucc s)) ≤ x (C.pos (tag i.succ s)) :=
  ((C.disk i).x_le_iff_arcPos_le (C.abs_y_center_lt_radius i) hc
    (C.entrance_on i s) (C.tag_height_nonneg _ s)
    (C.exit_on i s) (C.tag_height_nonneg _ s)).mpr (C.ordered i s)

theorem exists_axis_cluster_of_bounds {p : ℕ → Pt} {l u : ℕ → ℝ} {a b : ℝ}
    (hl : Tendsto l atTop (𝓝 a)) (hu : Tendsto u atTop (𝓝 b))
    (hx : ∀ᶠ k in atTop, x (p k) ∈ Icc (l k) (u k))
    (hy : Tendsto (fun k => y (p k)) atTop (𝓝 0)) :
    ∃ t ∈ Icc a b, MapClusterPt (!₂[t, 0] : Pt) atTop p := by
  have hb : ∀ᶠ k in atTop, x (p k) ∈ Icc (a - 1) (b + 1) := by
    filter_upwards [hl.eventually (le_mem_nhds (sub_lt_self a zero_lt_one)),
      hu.eventually (ge_mem_nhds (lt_add_of_pos_right b zero_lt_one)), hx] with k h₁ h₂ hk
    exact Icc_subset_Icc h₁ h₂ hk
  obtain ⟨t, _, φ, hφ, ht⟩ :=
    isCompact_Icc.tendsto_subseq' (x := fun k => x (p k)) hb.frequently
  have hs := hφ.tendsto_atTop
  have hx' := hs.eventually hx
  have hp : Tendsto (p ∘ φ) atTop (𝓝 !₂[t, 0]) := tendsto_pt_iff.mpr ⟨ht, hy.comp hs⟩
  exact ⟨t, ⟨le_of_tendsto_of_tendsto (hl.comp hs) ht (hx'.mono fun _ hk => hk.1),
    le_of_tendsto_of_tendsto ht (hu.comp hs) (hx'.mono fun _ hk => hk.2)⟩,
    MapClusterPt.of_comp hs hp.mapClusterPt⟩

namespace DivergentDiskLimit

variable {C : ℕ → DiskChain n} {A : AxialData n} {t : ℝ} (h : DivergentDiskLimit C i s)
include h

theorem eventually_entrance_x_le_exit_x :
    ∀ᶠ k in atTop, x ((C k).pos (tag i.castSucc s)) ≤ x ((C k).pos (tag i.succ s)) :=
  h.eventually_shortSide.mono fun k hk => (C k).entrance_x_le_exit_x hk.1.le

theorem short_entrance_bounds :
    (∀ᶠ k in atTop, x ((C k).pos (tag i.castSucc s)) ∈
      Icc ((C k).disk i).axialLeft ((C k).disk i).axialRight) ∧
    Tendsto (fun k => y ((C k).pos (tag i.castSucc s))) atTop (𝓝 0) :=
  h.shortSide_bounds (Eventually.of_forall fun k =>
    ⟨Metric.sphere_subset_closedBall ((C k).entrance_on i s), (C k).tag_height_nonneg _ s⟩)

theorem short_exit_bounds :
    (∀ᶠ k in atTop, x ((C k).pos (tag i.succ s)) ∈
      Icc ((C k).disk i).axialLeft ((C k).disk i).axialRight) ∧
    Tendsto (fun k => y ((C k).pos (tag i.succ s))) atTop (𝓝 0) :=
  h.shortSide_bounds (Eventually.of_forall fun k =>
    ⟨Metric.sphere_subset_closedBall ((C k).exit_on i s), (C k).tag_height_nonneg _ s⟩)

variable (hA : HasAxialLimit C A)
include hA

theorem propagate_right_short
    (hp : Tendsto (fun k => (C k).pos (tag i.castSucc s)) atTop (𝓝 !₂[t, 0])) :
    ∃ t' ∈ Icc t (A.right i),
      MapClusterPt (!₂[t', 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s)) := by
  obtain ⟨hx, hy⟩ := h.short_exit_bounds
  refine exists_axis_cluster_of_bounds (tendsto_pt_iff.mp hp).1 (hA.tendsto_right i) ?_ hy
  exact (h.eventually_entrance_x_le_exit_x.and hx).mono fun _ hk => ⟨hk.1, hk.2.2⟩

theorem propagate_left_short
    (hp : Tendsto (fun k => (C k).pos (tag i.succ s)) atTop (𝓝 !₂[t, 0])) :
    ∃ t' ∈ Icc (A.left i) t,
      MapClusterPt (!₂[t', 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s)) := by
  obtain ⟨hx, hy⟩ := h.short_entrance_bounds
  refine exists_axis_cluster_of_bounds (hA.tendsto_left i) (tendsto_pt_iff.mp hp).1 ?_ hy
  exact (hx.and h.eventually_entrance_x_le_exit_x).mono fun _ hk => ⟨hk.1.1, hk.2⟩

theorem propagate_right_short_cluster
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s)))
    (ht : A.contact i.succ < t) :
    ∃ t' ∈ Icc t (A.right i), A.contact i.succ < t' ∧
      MapClusterPt (!₂[t', 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s)) := by
  obtain ⟨φ, hφ, hp'⟩ := hp.tendsto_subseq
  obtain ⟨t', hb, hq⟩ := (h.subseq hφ).propagate_right_short (hA.subseq hφ) hp'
  exact ⟨t', hb, ht.trans_le hb.1, MapClusterPt.of_comp hφ.tendsto_atTop hq⟩

theorem propagate_left_short_cluster
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s)))
    (ht : t < A.contact i.castSucc) :
    ∃ t' ∈ Icc (A.left i) t, t' < A.contact i.castSucc ∧
      MapClusterPt (!₂[t', 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s)) := by
  obtain ⟨φ, hφ, hp'⟩ := hp.tendsto_subseq
  obtain ⟨t', hb, hq⟩ := (h.subseq hφ).propagate_left_short (hA.subseq hφ) hp'
  exact ⟨t', hb, hb.2.trans_lt ht, MapClusterPt.of_comp hφ.tendsto_atTop hq⟩

end DivergentDiskLimit
end DiskChain
end DelaunayStretch
