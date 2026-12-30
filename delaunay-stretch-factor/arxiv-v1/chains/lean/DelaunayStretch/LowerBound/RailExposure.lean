module

public import DelaunayStretch.LowerBound.GateNeighborhoods
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Set Side

variable {R : ODERootData} {n : ℕ} {p q : Pt} {s : Side}

private theorem height_eq_of_y_eq (s : Side) (hy : y p = y q) : s.height p = s.height q := by
  cases s <;> simp only [Side.height, hy]

theorem HeightDecreasesOn.injOn_y {O : Disk} {S : Set Pt}
    (h : HeightDecreasesOn O s S) (hc : S ⊆ O.circle) : InjOn y S := by
  intro p hp q hq hy
  have he := height_eq_of_y_eq s hy
  rcases lt_trichotomy (O.arcPos s p) (O.arcPos s q) with hlt | heq | hgt
  · exact (he.not_gt (h hp hq hlt)).elim
  · exact O.arcPos_injOn s (hc hp) (hc hq) heq
  · exact (he.not_lt (h hq hp hgt)).elim

theorem XIncreasesOn.injOn_x {O : Disk} {S : Set Pt}
    (h : XIncreasesOn O s S) (hc : S ⊆ O.circle) : InjOn x S := by
  intro p hp q hq hx
  rcases lt_trichotomy (O.arcPos s p) (O.arcPos s q) with hlt | heq | hgt
  · exact (hx.not_lt (h hp hq hlt)).elim
  · exact O.arcPos_injOn s (hc hp) (hc hq) heq
  · exact (hx.not_gt (h hq hp hgt)).elim

variable (C : LowerNumericCertificate R)

namespace CappedWing

variable {i j : Fin (wingCount R n)}

theorem eq_of_y_eq (hi : s = upper ∨ restartIndex R 0 ≤ i)
    (hj : s = upper ∨ restartIndex R 0 ≤ j)
    (hp : p ∈ arc C n i s) (hq : q ∈ arc C n j s) (hy : y p = y q) : p = q := by
  have he := height_eq_of_y_eq s hy
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((height_lt_or_shared C hi hij hp hq).resolve_left he.not_gt).1
  · exact (arc_heightDecreasesOn C hi).injOn_y (fun _ h => ((mem_arc_iff C).mp h).1) hp hq hy
  · exact ((height_lt_or_shared C hj hji hq hp).resolve_left he.not_lt).1.symm

theorem eq_of_x_eq_of_prefix (hi : i < restartIndex R 0)
    (hp : p ∈ arc C n i s) (hq : q ∈ arc C n j s) (hx : x p = x q) : p = q := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ((x_lt_or_shared C hi hij hp hq).resolve_left hx.not_lt).1
  · exact (prefix_xIncreasesOn C hi s).injOn_x (fun _ h => ((mem_arc_iff C).mp h).1) hp hq hx
  · exact ((x_lt_or_shared C (hji.trans hi) hji hq hp).resolve_left hx.not_gt).1.symm

end CappedWing

private theorem rootHalf_upper_eq_of_y_eq_arc {i : Fin (wingCount R n)}
    (hp : p ∈ rootHalf R upper) (hq : q ∈ CappedWing.arc C n i upper)
    (hy : y p = y q) : p = q := by
  have hl : y ((rootRightGate R).endpoint upper) ≤ y p := (rootHalf_exit_bounds hp).2
  have hu := CappedWing.height_le_entrance_of_le C (.inl rfl) (Fin.zero_le i) hq
  rw [Fin.castSucc_zero, CappedWing.pos_zero] at hu
  have he : y p = y ((rootRightGate R).endpoint upper) := (hy.le.trans hu).antisymm hl
  have inj := (rootHalf_order R upper).1.injOn_y (fun _ h => (mem_rootHalf_iff.mp h).1)
  refine (inj hp (root_endpoint_mem_rootHalf R upper) he).trans ?_
  exact CappedWing.eq_of_y_eq C (.inl rfl) (.inl rfl)
    ((CappedWing.root_endpoint_mem_arc_iff C 0 upper).mpr rfl) hq (he.symm.trans hy)

theorem injOn_y_rightRail_upper (n : ℕ) : InjOn y (rightRail C n upper) := by
  simp only [rightRail, InjOn, mem_union, mem_iUnion]
  rintro p (hp | ⟨i, hp⟩) q (hq | ⟨j, hq⟩) hy
  · exact (rootHalf_order R upper).1.injOn_y (fun _ h => (mem_rootHalf_iff.mp h).1) hp hq hy
  · exact rootHalf_upper_eq_of_y_eq_arc C hp hq hy
  · exact (rootHalf_upper_eq_of_y_eq_arc C hq hp hy.symm).symm
  · exact CappedWing.eq_of_y_eq C (.inl rfl) (.inl rfl) hp hq hy

theorem rightRail_lower_eq_iUnion (n : ℕ) :
    rightRail C n lower = ⋃ i, CappedWing.arc C n i lower := by
  rw [rightRail, rootHalf_lower, ← rootRightGate_lower, union_eq_self_of_subset_left]
  exact singleton_subset_iff.mpr (mem_iUnion.mpr
    ⟨0, (CappedWing.root_endpoint_mem_arc_iff C 0 lower).mpr rfl⟩)

theorem rightRail_lower_slice (hp : p ∈ rightRail C n lower) :
    (∀ q ∈ rightRail C n lower, y q = y p → x q ≤ x p) ∨
    (∀ q ∈ rightRail C n lower, x q = x p → q = p) := by
  simp only [rightRail_lower_eq_iUnion, mem_iUnion] at hp ⊢
  obtain ⟨i, hi⟩ := hp
  rcases lt_or_ge i (restartIndex R 0) with h | h
  · right
    rintro q ⟨j, hj⟩ hx
    exact (CappedWing.eq_of_x_eq_of_prefix C h hi hj hx.symm).symm
  · left
    rintro q ⟨j, hj⟩ hy
    rcases lt_or_ge j (restartIndex R 0) with h' | h'
    · rcases CappedWing.x_lt_or_shared C h' (h'.trans_le h) hj hi with hx | ⟨rfl, _⟩
      · exact hx.le
      · exact le_rfl
    · exact (congrArg x (CappedWing.eq_of_y_eq C (.inr h') (.inr h) hj hi hy)).le

theorem mem_rightRail_of_mem_fullRail (hp : p ∈ fullRail C n s) (hx : 0 ≤ x p) :
    p ∈ rightRail C n s := by
  rcases hp with ⟨q, hq, rfl⟩ | hp
  · have he := (rightRail_x_pos_or_start C hq).resolve_left (neg_nonneg.mp hx).not_gt
    rw [he, mirror_rootStart]
    exact rootStart_mem_rightRail C n s
  · exact hp

theorem mem_rightRail_iff (hn : 0 < n) :
    p ∈ rightRail C n s ↔ p ∈ railCurve C n ∧ 0 ≤ x p ∧ 0 ≤ s.height p := by
  constructor
  · intro hp
    refine ⟨?_, rightRail_x_nonneg C hp, rightRail_height_nonneg C hn hp⟩
    cases s
    · exact Or.inl (Or.inr hp)
    · exact Or.inr (Or.inr hp)
  rintro ⟨hp, hx, hy⟩
  rcases hp with hu | hl
  · have h := mem_rightRail_of_mem_fullRail C hu hx
    cases s with
    | upper => exact h
    | lower =>
      have he : y p = 0 := (neg_nonneg.mp hy).antisymm (rightRail_height_nonneg C hn h)
      rw [(rightRail_axis_iff C hn h).mp he]
      exact rightTerminal_mem_rightRail C n lower
  · have h := mem_rightRail_of_mem_fullRail C hl hx
    cases s with
    | lower => exact h
    | upper =>
      have he : y p = 0 := (neg_nonneg.mp (rightRail_height_nonneg C hn h)).antisymm hy
      rw [(rightRail_axis_iff C hn h).mp he]
      exact rightTerminal_mem_rightRail C n upper

theorem rightRail_exposure (hn : 0 < n) (hp : p ∈ rightRail C n s) :
    (∀ q ∈ railCurve C n, y q = y p → x q ≤ x p) ∨
    (∀ q ∈ railCurve C n, x q = x p → y p ≤ y q) := by
  have hx := rightRail_x_nonneg C hp
  have hy := rightRail_height_nonneg C hn hp
  have horiz (h : ∀ q ∈ rightRail C n s, y q = y p → x q ≤ x p) :
      ∀ q ∈ railCurve C n, y q = y p → x q ≤ x p := by
    intro q hq he
    rcases le_total (x q) 0 with hq' | hq'
    · exact hq'.trans hx
    · exact h q ((mem_rightRail_iff C hn).mpr
        ⟨hq, hq', hy.trans (height_eq_of_y_eq s he).ge⟩) he
  cases s with
  | upper =>
    exact Or.inl (horiz fun _ hq he => (congrArg x (injOn_y_rightRail_upper C n hq hp he)).le)
  | lower =>
    rcases rightRail_lower_slice C hp with h | h
    · exact Or.inl (horiz h)
    right
    intro q hq he
    rcases le_total (y p) (y q) with hle | hle
    · exact hle
    have hq' : q ∈ rightRail C n lower := (mem_rightRail_iff C hn).mpr
      ⟨hq, hx.trans he.ge, neg_nonneg.mpr (hle.trans (neg_nonneg.mp hy))⟩
    exact (congrArg y (h q hq' he)).ge

theorem railCurve_exposure (hn : 0 < n) (hp : p ∈ railCurve C n) :
    (∀ q ∈ railCurve C n, y q = y p → x q ≤ x p) ∨
    (∀ q ∈ railCurve C n, y q = y p → x p ≤ x q) ∨
    (∀ q ∈ railCurve C n, x q = x p → y p ≤ y q) := by
  obtain ⟨s, hs⟩ : ∃ s, p ∈ fullRail C n s :=
    hp.elim (fun h => ⟨upper, h⟩) (fun h => ⟨lower, h⟩)
  rcases hs with ⟨r, hr, rfl⟩ | hr
  · have hm : MapsTo mirrorPoint (railCurve C n) (railCurve C n) :=
      mapsTo_iff_image_subset.mpr (mirrorPoint_railCurve C n).le
    right
    rcases rightRail_exposure C hn hr with h | h
    · exact Or.inl fun _ hq hy => neg_le.mp (h _ (hm hq) hy)
    · right
      intro q hq hx
      exact h (mirrorPoint q) (hm hq) (by rw [x_mirrorPoint, hx, x_mirrorPoint, neg_neg])
  · exact (rightRail_exposure C hn hr).imp_right Or.inr

theorem exists_frontier_on_line {K : Set Pt} (hK : IsCompact K) {f : ℝ → Pt}
    (hf : Isometry f) {t : ℝ} (ht : f t ∈ K) :
    (∃ a ≤ t, f a ∈ frontier K) ∧ (∃ b ≥ t, f b ∈ frontier K) := by
  have hc := hf.isClosedEmbedding.isCompact_preimage hK
  obtain ⟨a, ha⟩ := hc.exists_isLeast ⟨t, ht⟩
  obtain ⟨b, hb⟩ := hc.exists_isGreatest ⟨t, ht⟩
  refine ⟨⟨a, ha.2 ht, hf.continuous.frontier_preimage_subset K ?_⟩,
    ⟨b, hb.2 ht, hf.continuous.frontier_preimage_subset K ?_⟩⟩
  · refine ⟨subset_closure ha.1, fun hi => ?_⟩
    have hs : f ⁻¹' K ⊆ Ici a := fun _ h => ha.2 h
    have h := interior_mono hs hi
    rw [interior_Ici] at h
    exact lt_irrefl a h
  · refine ⟨subset_closure hb.1, fun hi => ?_⟩
    have hs : f ⁻¹' K ⊆ Iic b := fun _ h => hb.2 h
    have h := interior_mono hs hi
    rw [interior_Iic] at h
    exact lt_irrefl b h

theorem exists_frontier_horizontal {K : Set Pt} (hK : IsCompact K) (hp : p ∈ K) :
    (∃ q ∈ frontier K, y q = y p ∧ x q ≤ x p) ∧
    (∃ q ∈ frontier K, y q = y p ∧ x p ≤ x q) := by
  let f : ℝ → Pt := fun t => !₂[t, y p]
  have hf : Isometry f := by
    refine Isometry.of_dist_eq fun a b => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    simp [dist_sq_coordinates, f, x, y, Real.dist_eq]
  have he : f (x p) = p := pt_ext rfl rfl
  obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ :=
    exists_frontier_on_line hK hf (t := x p) (by rwa [he])
  exact ⟨⟨f a, hfa, rfl, ha⟩, ⟨f b, hfb, rfl, hb⟩⟩

theorem exists_frontier_vertical {K : Set Pt} (hK : IsCompact K) (hp : p ∈ K) :
    (∃ q ∈ frontier K, x q = x p ∧ y q ≤ y p) ∧
    (∃ q ∈ frontier K, x q = x p ∧ y p ≤ y q) := by
  let f : ℝ → Pt := fun t => !₂[x p, t]
  have hf : Isometry f := by
    refine Isometry.of_dist_eq fun a b => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    simp [dist_sq_coordinates, f, x, y, Real.dist_eq]
  have he : f (y p) = p := pt_ext rfl rfl
  obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ :=
    exists_frontier_on_line hK hf (t := y p) (by rwa [he])
  exact ⟨⟨f a, hfa, rfl, ha⟩, ⟨f b, hfb, rfl, hb⟩⟩

namespace TwoWingChain

theorem railCurve_subset_frontier_diskUnion (hn : 0 < n) :
    railCurve C n ⊆ frontier (twoWingChain C n).diskUnion := by
  intro p hp
  have hc := (twoWingChain C n).isCompact_diskUnion
  have hk := railCurve_subset_diskUnion C n hp
  have hΓ := frontier_diskUnion_subset_railCurve C n
  rcases railCurve_exposure C hn hp with h | h | h
  · obtain ⟨q, hq, hy, hx⟩ := (exists_frontier_horizontal hc hk).2
    rwa [pt_ext ((h q (hΓ hq) hy).antisymm hx) hy] at hq
  · obtain ⟨q, hq, hy, hx⟩ := (exists_frontier_horizontal hc hk).1
    rwa [pt_ext (hx.antisymm (h q (hΓ hq) hy)) hy] at hq
  · obtain ⟨q, hq, hx, hy⟩ := (exists_frontier_vertical hc hk).1
    rwa [pt_ext hx (hy.antisymm (h q (hΓ hq) hx))] at hq

theorem frontier_diskUnion (hn : 0 < n) :
    frontier (twoWingChain C n).diskUnion = railCurve C n :=
  Subset.antisymm (frontier_diskUnion_subset_railCurve C n)
    (railCurve_subset_frontier_diskUnion C hn)

theorem disjoint_interior_diskUnion_railCurve (hn : 0 < n) :
    Disjoint (interior (twoWingChain C n).diskUnion) (railCurve C n) := by
  rw [← frontier_diskUnion C hn]
  exact disjoint_interior_frontier

theorem diskUnion_coordinate_bounds (hn : 0 < n) (hp : p ∈ (twoWingChain C n).diskUnion) :
    |x p| < 1.25 ∧ y p + R.y₀ ∈ Ioc (-2 : ℝ) 1 := by
  have hc := (twoWingChain C n).isCompact_diskUnion
  obtain ⟨a, ha, hx, _⟩ := (exists_frontier_vertical hc hp).1
  obtain ⟨b, hb, hy, _⟩ := (exists_frontier_horizontal hc hp).1
  rw [frontier_diskUnion C hn] at ha hb
  rw [← hx, ← hy]
  exact ⟨(railCurve_coordinate_bounds C hn ha).1, (railCurve_coordinate_bounds C hn hb).2⟩

theorem diskUnion_subset_box (hn : 0 < n) :
    (twoWingChain C n).diskUnion ⊆
      {p | x p ∈ Icc (-2 : ℝ) 2 ∧ y p + R.y₀ ∈ Icc (-2 : ℝ) 2} := by
  intro p hp
  obtain ⟨hx, hl, hu⟩ := diskUnion_coordinate_bounds C hn hp
  exact ⟨abs_le.mp (hx.le.trans (by norm_num)), hl.le, hu.trans (by norm_num)⟩

end TwoWingChain
end DelaunayStretch.LowerBound
