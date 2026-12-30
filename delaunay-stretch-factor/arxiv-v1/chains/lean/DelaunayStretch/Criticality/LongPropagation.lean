module

public import DelaunayStretch.Criticality.ShortPropagation
import Mathlib.Topology.Sequences

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Set
open scoped Real Topology

theorem Side.height_opposite (s : Side) (p : Pt) : s.opposite.height p = -s.height p := by
  cases s <;> simp [height]

theorem Side.height_eq_abs_y {s : Side} {p : Pt} (hp : 0 ≤ s.height p) :
    s.height p = |y p| := by
  cases s
  · exact (abs_of_nonneg hp).symm
  · exact (abs_of_nonpos (neg_nonneg.mp hp)).symm

namespace Disk

variable (O : Disk) {s : Side} {p q : Pt}

theorem arcPos_outer_of_height_lt (hy : s.height p < s.height O.center) :
    O.arcPos s p < -(π / 2) ∨ π / 2 < O.arcPos s p := by
  have hr : (O.radial s p).re < 0 := by
    cases s <;> simpa [radial, Side.height, sub_neg] using hy
  refine or_iff_not_imp_left.mpr fun hl => lt_of_not_ge fun hu => ?_
  exact hr.not_ge (Complex.abs_arg_le_pi_div_two_iff.mp (abs_le.mpr ⟨le_of_not_gt hl, hu⟩))

private theorem sin_cos_outer {a b : ℝ} (ha : π / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    Real.sin b ≤ Real.sin a ∧ Real.cos b ≤ Real.cos a := by
  have h := Real.pi_div_two_pos.le
  refine ⟨?_, Real.cos_le_cos_of_nonneg_of_le_pi (h.trans ha) hb hab⟩
  rw [← Real.cos_sub_pi_div_two, ← Real.cos_sub_pi_div_two a]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr ha)
    ((sub_le_self b h).trans hb) (sub_le_sub_right hab _)

theorem right_branch_order (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (ha : π / 2 ≤ O.arcPos s p) (hab : O.arcPos s p ≤ O.arcPos s q) :
    x q ≤ x p ∧ s.height q ≤ s.height p := by
  obtain ⟨hx, hy⟩ := sin_cos_outer ha hab (Complex.arg_le_pi _)
  rw [← O.arcPoint_arcPos s hp, ← O.arcPoint_arcPos s hq, x_arcPoint, x_arcPoint,
    height_arcPoint, height_arcPoint]
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hx O.radius_pos.le) _,
    add_le_add_right (mul_le_mul_of_nonneg_left hy O.radius_pos.le) _⟩

theorem left_branch_order (hp : p ∈ O.circle) (hq : q ∈ O.circle)
    (hb : O.arcPos s q ≤ -(π / 2)) (hab : O.arcPos s p ≤ O.arcPos s q) :
    x q ≤ x p ∧ s.height p ≤ s.height q := by
  obtain ⟨hx, hy⟩ := sin_cos_outer (le_neg_of_le_neg hb) (neg_le_neg hab)
    (neg_le_of_neg_le (Complex.neg_pi_lt_arg _).le)
  rw [Real.sin_neg, Real.sin_neg, neg_le_neg_iff] at hx
  rw [Real.cos_neg, Real.cos_neg] at hy
  rw [← O.arcPoint_arcPos s hp, ← O.arcPoint_arcPos s hq, x_arcPoint, x_arcPoint,
    height_arcPoint, height_arcPoint]
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hx O.radius_pos.le) _,
    add_le_add_right (mul_le_mul_of_nonneg_left hy O.radius_pos.le) _⟩

theorem axialRight_le_x_of_right_branch (h : |y O.center| < O.radius)
    (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) (ha : π / 2 ≤ O.arcPos s p) :
    O.axialRight ≤ x p := by
  have hq : (!₂[O.axialRight, 0] : Pt) ∈ O.circle :=
    (O.mem_circle_on_axis_iff h.le rfl).mpr (Or.inr rfl)
  refine (O.right_branch_order hp hq ha ?_).1
  rw [O.arcPos_right s hq rfl (O.center_mem_axialInterval h).2]
  exact ((O.arcPos_mem_iff s h hp).mpr hs).2

theorem x_le_axialLeft_of_left_branch (h : |y O.center| < O.radius)
    (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) (ha : O.arcPos s p ≤ -(π / 2)) :
    x p ≤ O.axialLeft := by
  have hq : (!₂[O.axialLeft, 0] : Pt) ∈ O.circle :=
    (O.mem_circle_on_axis_iff h.le rfl).mpr (Or.inl rfl)
  refine (O.left_branch_order hq hp ha ?_).1
  rw [O.arcPos_left s hq rfl (O.center_mem_axialInterval h).1]
  exact ((O.arcPos_mem_iff s h hp).mpr hs).1

end Disk

namespace DiskChain

variable {n : ℕ} {i : Fin (n + 1)} {s : Side}

theorem exit_bounds_of_right_branch (C : DiskChain n)
    (ha : π / 2 ≤ (C.disk i).arcPos s (C.pos (tag i.castSucc s))) :
    x (C.pos (tag i.succ s)) ∈ Icc (C.disk i).axialRight (x (C.pos (tag i.castSucc s))) ∧
      |y (C.pos (tag i.succ s))| ≤ |y (C.pos (tag i.castSucc s))| := by
  obtain ⟨hx, hy⟩ := (C.disk i).right_branch_order (C.entrance_on i s) (C.exit_on i s)
    ha (C.ordered i s)
  rw [Side.height_eq_abs_y (C.tag_height_nonneg _ s),
    Side.height_eq_abs_y (C.tag_height_nonneg _ s)] at hy
  exact ⟨⟨(C.disk i).axialRight_le_x_of_right_branch (C.abs_y_center_lt_radius i)
    (C.exit_on i s) (C.tag_height_nonneg _ s) (ha.trans (C.ordered i s)), hx⟩, hy⟩

theorem entrance_bounds_of_left_branch (C : DiskChain n)
    (hb : (C.disk i).arcPos s (C.pos (tag i.succ s)) ≤ -(π / 2)) :
    x (C.pos (tag i.castSucc s)) ∈ Icc (x (C.pos (tag i.succ s))) (C.disk i).axialLeft ∧
      |y (C.pos (tag i.castSucc s))| ≤ |y (C.pos (tag i.succ s))| := by
  obtain ⟨hx, hy⟩ := (C.disk i).left_branch_order (C.entrance_on i s) (C.exit_on i s)
    hb (C.ordered i s)
  rw [Side.height_eq_abs_y (C.tag_height_nonneg _ s),
    Side.height_eq_abs_y (C.tag_height_nonneg _ s)] at hy
  exact ⟨⟨hx, (C.disk i).x_le_axialLeft_of_left_branch (C.abs_y_center_lt_radius i)
    (C.entrance_on i s) (C.tag_height_nonneg _ s) ((C.ordered i s).trans hb)⟩, hy⟩

namespace DivergentDiskLimit

variable {C : ℕ → DiskChain n} {A : AxialData n} {t : ℝ} (h : DivergentDiskLimit C i s)
include h

theorem eventually_height_lt_center {p : ℕ → Pt} {q : Pt} (hp : Tendsto p atTop (𝓝 q)) :
    ∀ᶠ k in atTop, s.opposite.height (p k) < s.opposite.height ((C k).disk i).center := by
  filter_upwards [h.tendsto_height.eventually_lt_atBot (s.height q - 1),
    (s.tendsto_height hp).eventually (lt_mem_nhds (sub_lt_self _ zero_lt_one))] with k hc hk
  rw [Side.height_opposite, Side.height_opposite]
  exact neg_lt_neg (hc.trans hk)

variable (hA : HasAxialLimit C A)
include hA

theorem eventually_entrance_right_branch
    (hp : Tendsto (fun k => (C k).pos (tag i.castSucc s.opposite)) atTop (𝓝 !₂[t, 0]))
    (ht : A.contact i.succ < t) :
    ∀ᶠ k in atTop, π / 2 <
      ((C k).disk i).arcPos s.opposite ((C k).pos (tag i.castSucc s.opposite)) := by
  obtain ⟨hl, hc, _⟩ := hA.contact_bounds i
  have hx := (hA.tendsto_left i).eventually_lt (tendsto_pt_iff.mp hp).1
    ((hl.trans hc).trans_lt ht)
  filter_upwards [h.eventually_height_lt_center hp, hx] with k hy hk
  exact (((C k).disk i).arcPos_outer_of_height_lt hy).resolve_left fun ha =>
    hk.not_ge (((C k).disk i).x_le_axialLeft_of_left_branch ((C k).abs_y_center_lt_radius i)
      ((C k).entrance_on i s.opposite) ((C k).tag_height_nonneg _ _) ha.le)

theorem eventually_exit_left_branch
    (hp : Tendsto (fun k => (C k).pos (tag i.succ s.opposite)) atTop (𝓝 !₂[t, 0]))
    (ht : t < A.contact i.castSucc) :
    ∀ᶠ k in atTop, ((C k).disk i).arcPos s.opposite ((C k).pos (tag i.succ s.opposite)) <
      -(π / 2) := by
  obtain ⟨_, hc, hr⟩ := hA.contact_bounds i
  have hx := (tendsto_pt_iff.mp hp).1.eventually_lt (hA.tendsto_right i)
    (ht.trans_le (hc.trans hr))
  filter_upwards [h.eventually_height_lt_center hp, hx] with k hy hk
  exact (((C k).disk i).arcPos_outer_of_height_lt hy).resolve_right fun ha =>
    hk.not_ge (((C k).disk i).axialRight_le_x_of_right_branch ((C k).abs_y_center_lt_radius i)
      ((C k).exit_on i s.opposite) ((C k).tag_height_nonneg _ _) ha.le)

omit h hA in
private theorem tendsto_y_zero_of_abs_le {p q : ℕ → Pt}
    (hp : Tendsto p atTop (𝓝 !₂[t, 0])) (hle : ∀ᶠ k in atTop, |y (q k)| ≤ |y (p k)|) :
    Tendsto (fun k => y (q k)) atTop (𝓝 0) := by
  have hy : Tendsto (fun k => y (p k)) atTop (𝓝 0) := (tendsto_pt_iff.mp hp).2
  rw [tendsto_zero_iff_abs_tendsto_zero] at hy ⊢
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hle hy

theorem long_exit_bounds
    (hp : Tendsto (fun k => (C k).pos (tag i.castSucc s.opposite)) atTop (𝓝 !₂[t, 0]))
    (ht : A.contact i.succ < t) :
    (∀ᶠ k in atTop, x ((C k).pos (tag i.succ s.opposite)) ∈
      Icc ((C k).disk i).axialRight (x ((C k).pos (tag i.castSucc s.opposite)))) ∧
    Tendsto (fun k => y ((C k).pos (tag i.succ s.opposite))) atTop (𝓝 0) := by
  have hb := (h.eventually_entrance_right_branch hA hp ht).mono fun k hk =>
    (C k).exit_bounds_of_right_branch hk.le
  exact ⟨hb.mono fun _ hk => hk.1, tendsto_y_zero_of_abs_le hp (hb.mono fun _ hk => hk.2)⟩

theorem long_entrance_bounds
    (hp : Tendsto (fun k => (C k).pos (tag i.succ s.opposite)) atTop (𝓝 !₂[t, 0]))
    (ht : t < A.contact i.castSucc) :
    (∀ᶠ k in atTop, x ((C k).pos (tag i.castSucc s.opposite)) ∈
      Icc (x ((C k).pos (tag i.succ s.opposite))) ((C k).disk i).axialLeft) ∧
    Tendsto (fun k => y ((C k).pos (tag i.castSucc s.opposite))) atTop (𝓝 0) := by
  have hb := (h.eventually_exit_left_branch hA hp ht).mono fun k hk =>
    (C k).entrance_bounds_of_left_branch hk.le
  exact ⟨hb.mono fun _ hk => hk.1, tendsto_y_zero_of_abs_le hp (hb.mono fun _ hk => hk.2)⟩

theorem propagate_right_long
    (hp : Tendsto (fun k => (C k).pos (tag i.castSucc s.opposite)) atTop (𝓝 !₂[t, 0]))
    (ht : A.contact i.succ < t) :
    ∃ t' ∈ Icc (A.right i) t,
      MapClusterPt (!₂[t', 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s.opposite)) := by
  obtain ⟨hx, hy⟩ := h.long_exit_bounds hA hp ht
  exact exists_axis_cluster_of_bounds (hA.tendsto_right i) (tendsto_pt_iff.mp hp).1 hx hy

theorem propagate_left_long
    (hp : Tendsto (fun k => (C k).pos (tag i.succ s.opposite)) atTop (𝓝 !₂[t, 0]))
    (ht : t < A.contact i.castSucc) :
    ∃ t' ∈ Icc t (A.left i),
      MapClusterPt (!₂[t', 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s.opposite)) := by
  obtain ⟨hx, hy⟩ := h.long_entrance_bounds hA hp ht
  exact exists_axis_cluster_of_bounds (tendsto_pt_iff.mp hp).1 (hA.tendsto_left i) hx hy

theorem propagate_right_long_cluster
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s.opposite)))
    (ht : A.contact i.succ < t) :
    ∃ t' ∈ Icc (A.right i) t, A.contact i.succ ≤ t' ∧
      MapClusterPt (!₂[t', 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s.opposite)) := by
  obtain ⟨φ, hφ, hp'⟩ := hp.tendsto_subseq
  obtain ⟨t', hb, hq⟩ := (h.subseq hφ).propagate_right_long (hA.subseq hφ) hp' ht
  exact ⟨t', hb, (hA.contact_bounds i).2.2.trans hb.1, MapClusterPt.of_comp hφ.tendsto_atTop hq⟩

theorem propagate_left_long_cluster
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s.opposite)))
    (ht : t < A.contact i.castSucc) :
    ∃ t' ∈ Icc t (A.left i), t' ≤ A.contact i.castSucc ∧
      MapClusterPt (!₂[t', 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s.opposite)) := by
  obtain ⟨φ, hφ, hp'⟩ := hp.tendsto_subseq
  obtain ⟨t', hb, hq⟩ := (h.subseq hφ).propagate_left_long (hA.subseq hφ) hp' ht
  exact ⟨t', hb, hb.2.trans (hA.contact_bounds i).1, MapClusterPt.of_comp hφ.tendsto_atTop hq⟩

end DivergentDiskLimit
end DiskChain
end DelaunayStretch
