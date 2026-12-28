module

public import DelaunayStretch.LowerBound.HexIncidence
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Filter Metric ParabolicLift

variable {R : ODERootData} {C : LowerNumericCertificate R} {n m : ℕ}
  {A B : Set Pt} {i j : ℤ} {p a b : Pt} {r : ℝ}

def hexExterior (C : LowerNumericCertificate R) (n : ℕ) : Set Pt :=
  interior (hexBox R) \ (twoWingChain C n).diskUnion

theorem isOpen_hexExterior (C : LowerNumericCertificate R) (n : ℕ) :
    IsOpen (hexExterior C n) :=
  isOpen_interior.sdiff (twoWingChain C n).isClosed_diskUnion

theorem mem_hexExterior_of_mem_pathBox (hp : p ∈ pathBox R)
    (hK : p ∉ (twoWingChain C n).diskUnion) : p ∈ hexExterior C n :=
  ⟨pathBox_subset_interior_hexBox R hp, hK⟩

def IsIntactHexRegion (C : LowerNumericCertificate R) (n m : ℕ) (A : Set Pt) : Prop :=
  ∃ hm : 0 < m, ∀ ⦃i j : ℤ⦄, (A ∩ hexTile R m i j).Nonempty → IsIntactHexTile C n hm i j

namespace IsIntactHexRegion

theorem pos (h : IsIntactHexRegion C n m A) : 0 < m := h.choose

theorem tile (h : IsIntactHexRegion C n m A) (hp : p ∈ A) (ht : p ∈ hexTile R m i j) :
    IsIntactHexTile C n h.pos i j :=
  h.choose_spec ⟨p, hp, ht⟩

theorem mono (h : IsIntactHexRegion C n m A) (hB : B ⊆ A) : IsIntactHexRegion C n m B := by
  refine ⟨h.pos, ?_⟩
  rintro i j ⟨p, hp, ht⟩
  exact h.tile (hB hp) ht

theorem of_cthickening_subset (hm : 0 < m) (hr : 2 / (m : ℝ) ≤ r)
    (hsub : cthickening r A ⊆ hexBox R \ (twoWingChain C n).diskUnion) :
    IsIntactHexRegion C n m A := by
  refine ⟨hm, ?_⟩
  rintro i j ⟨p, hp, ht⟩
  exact .of_closedBall_subset ht ((closedBall_subset_cthickening hp _).trans
    ((cthickening_mono hr A).trans hsub))

theorem exists_mem_intactHexTile (h : IsIntactHexRegion C n m A) (hp : p ∈ A) :
    ∃ i j : ℤ, IsIntactHexTile C n h.pos i j ∧ p ∈ hexTile R m i j := by
  obtain ⟨i, j, ht⟩ := exists_mem_hexTile R h.pos p
  exact ⟨i, j, h.tile hp ht, ht⟩

variable {u v : hexSites C n m}

theorem isHexSide_of_mem_openSegment (h : IsIntactHexRegion C n m A)
    (huv : (sideGraph (hexSites C n m)).Adj u v) (hp : p ∈ A)
    (hs : p ∈ openSegment ℝ u.val v.val) : IsHexSide R m u.val v.val := by
  obtain ⟨_, _, hi, ht⟩ := h.exists_mem_intactHexTile hp
  exact hi.isHexSide_of_mem_openSegment huv hs ht

theorem isHexSide_of_mem_segment (h : IsIntactHexRegion C n m A)
    (huv : (sideGraph (hexSites C n m)).Adj u v) (hp : p ∈ interior A)
    (hs : p ∈ segment ℝ u.val v.val) : IsHexSide R m u.val v.val := by
  obtain ⟨q, hq, hseg⟩ := mem_closure_iff_nhds.mp (segment_subset_closure_openSegment hs)
    A (mem_interior_iff_mem_nhds.mp hp)
  exact h.isHexSide_of_mem_openSegment huv hq hseg

theorem exists_sideGraph_adj (h : IsIntactHexRegion C n m A) (he : IsHexSide R m a b)
    (hp : p ∈ A) (hs : p ∈ segment ℝ a b) :
    ∃ ha : a ∈ hexSites C n m, ∃ hb : b ∈ hexSites C n m,
      (sideGraph (hexSites C n m)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨i, j, hne, hexp⟩ := he
  have hi := h.tile hp (hexp.subset hs)
  have hf : (hexCircumdisk R h.pos i j).IsFaceEdge (hexSites C n m) a b :=
    ⟨hne, by rw [hi.face]; exact hexp⟩
  exact ⟨hf.left_mem.1, hf.right_mem.1, sideGraph_adj_of_faceEdge hi.mem_facetDisks hf⟩

theorem sideGraph_adj_iff (h : IsIntactHexRegion C n m A) (hp : p ∈ interior A)
    (hs : p ∈ segment ℝ u.val v.val) :
    (sideGraph (hexSites C n m)).Adj u v ↔ IsHexSide R m u.val v.val := by
  refine ⟨fun huv => h.isHexSide_of_mem_segment huv hp hs, fun he => ?_⟩
  obtain ⟨_, _, huv⟩ := h.exists_sideGraph_adj he (interior_subset hp) hs
  exact huv

end IsIntactHexRegion

variable (C)

theorem exists_cthickening_eventually_isIntactHexRegion (hA : IsCompact A)
    (hsub : A ⊆ hexExterior C n) :
    ∃ r > 0, cthickening r A ⊆ hexExterior C n ∧
      ∀ᶠ m : ℕ in atTop, IsIntactHexRegion C n m (cthickening r A) := by
  obtain ⟨δ, hδ, he⟩ := hA.exists_cthickening_subset_open (isOpen_hexExterior C n) hsub
  have hr := half_pos hδ
  refine ⟨δ / 2, hr, (cthickening_mono (half_le_self hδ.le) A).trans he, ?_⟩
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (Iic_mem_nhds hr)] with m hm hsmall
  apply IsIntactHexRegion.of_cthickening_subset hm (mem_Iic.mp hsmall)
  refine (cthickening_cthickening_subset hr.le hr.le A).trans ?_
  rw [add_halves]
  exact he.trans (sdiff_subset_sdiff_left interior_subset)

theorem exists_cthickening_eventually_sideGraph_adj_iff (hA : IsCompact A)
    (hsub : A ⊆ hexExterior C n) :
    ∃ r > 0, cthickening r A ⊆ hexExterior C n ∧
      ∀ᶠ m : ℕ in atTop, IsIntactHexRegion C n m (cthickening r A) ∧
        ∀ ⦃u v : hexSites C n m⦄,
          (cthickening r A ∩ segment ℝ u.val v.val).Nonempty →
          ((sideGraph (hexSites C n m)).Adj u v ↔ IsHexSide R m u.val v.val) := by
  obtain ⟨δ, hδ, he, hintact⟩ := exists_cthickening_eventually_isIntactHexRegion C hA hsub
  have hi := (cthickening_subset_thickening' hδ (half_lt_self hδ) A).trans
    (thickening_subset_interior_cthickening δ A)
  refine ⟨δ / 2, half_pos hδ, hi.trans (interior_subset.trans he), ?_⟩
  filter_upwards [hintact] with m hm
  refine ⟨hm.mono (hi.trans interior_subset), ?_⟩
  rintro u v ⟨p, hp, hs⟩
  exact hm.sideGraph_adj_iff (hi hp) hs

theorem eventually_isHexSide_of_tendstoUniformlyOn {α β : Type*} [TopologicalSpace β]
    {l : Filter α} {M : α → ℕ} {γ : β → Pt} {f : α → β → Pt} {s : Set β}
    (hM : Tendsto M l atTop) (hf : TendstoUniformlyOn f γ l s)
    (hs : IsCompact s) (hγ : ContinuousOn γ s) (he : MapsTo γ s (hexExterior C n)) :
    ∀ᶠ k in l, ∀ ⦃u v : hexSites C n (M k)⦄, (sideGraph (hexSites C n (M k))).Adj u v →
      ∀ ⦃t⦄, t ∈ s → f k t ∈ segment ℝ u.val v.val → IsHexSide R (M k) u.val v.val := by
  obtain ⟨r, hr, _, hadj⟩ := exists_cthickening_eventually_sideGraph_adj_iff C
    (hs.image_of_continuousOn hγ) he.image_subset
  filter_upwards [hM.eventually hadj, tendstoUniformlyOn_iff.mp hf r hr]
    with k hk hdist u v huv t ht hseg
  have hball : f k t ∈ closedBall (γ t) r := by
    rw [mem_closedBall, dist_comm]
    exact (hdist t ht).le
  exact (hk.2 ⟨_, closedBall_subset_cthickening (mem_image_of_mem γ ht) r hball, hseg⟩).mp huv

end DelaunayStretch.LowerBound.TwoWingChain
