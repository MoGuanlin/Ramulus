module

public import DelaunayStretch.LowerBound.CellSupports
public import DelaunayStretch.LowerBound.SideGraph
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.ParabolicLift
open Set

def sideGraphSet (S : Finset Pt) : Set Pt :=
  {p | ∃ a b : S, (sideGraph S).Adj a b ∧ p ∈ segment ℝ a.val b.val}

variable {S : Finset Pt} {O : Disk} {a b : S}

theorem segment_subset_sideGraphSet (hab : (sideGraph S).Adj a b) :
    segment ℝ a.val b.val ⊆ sideGraphSet S :=
  fun _ hp => ⟨a, b, hab, hp⟩

theorem sites_subset_sideGraphSet (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤) :
    (S : Set Pt) ⊆ sideGraphSet S := by
  intro p hp
  obtain ⟨O, hO, _⟩ := exists_facetDisk_of_mem_site hspan hp
  have hc : 1 < (O.boundarySites S).ncard :=
    lt_of_lt_of_le (by decide : 1 < 3) (mem_facetDisks.mp hO).2
  have hnt : (S : Set Pt).Nontrivial :=
    (one_lt_ncard_iff_nontrivial_and_finite.mp hc).1.mono inter_subset_left
  have : Nontrivial S := hnt.coe_sort
  obtain ⟨b, hb⟩ :=
    (sideGraph_connected hspan).preconnected.exists_adj_of_nontrivial ⟨p, hp⟩
  exact segment_subset_sideGraphSet hb (left_mem_segment ..)

theorem disjoint_sideGraphSet_iff {A : Set Pt} :
    Disjoint A (sideGraphSet S) ↔
      ∀ ⦃a b : S⦄, (sideGraph S).Adj a b → Disjoint A (segment ℝ a.val b.val) := by
  refine ⟨fun h _ _ hab => h.mono_right (segment_subset_sideGraphSet hab), fun h => ?_⟩
  apply disjoint_left.mpr
  rintro p hp ⟨a, b, hab, hp'⟩
  exact disjoint_left.mp (h hab) hp hp'

theorem disjoint_interior_face_sideGraphSet (hO : O ∈ facetDisks S) :
    Disjoint (interior (O.face S)) (sideGraphSet S) :=
  disjoint_sideGraphSet_iff.mpr fun _ _ => disjoint_interior_face_of_sideGraph_adj hO

end DelaunayStretch.ParabolicLift

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Filter Metric ParabolicLift
open scoped InnerProductSpace Topology

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}
  {i : Fin (wingCount R n + wingCount R n + 1)} {p : Pt} {r : ℝ}

theorem mem_of_forall_unit_inner_le {K : Set Pt} (hK : IsClosed K) (hc : Convex ℝ K)
    (h : ∀ d : Pt, ‖d‖ = 1 → ∃ q ∈ K, ⟪p, d⟫_ℝ ≤ ⟪q, d⟫_ℝ) : p ∈ K := by
  obtain ⟨d, hd⟩ := exists_norm_eq Pt zero_le_one
  obtain ⟨a, ha, _⟩ := h d hd
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨a, ha⟩ hK.isComplete hc p
  by_contra hp
  have hne : p - v ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hv hp).symm
  obtain ⟨q, hq, hle⟩ := h _ (NormedSpace.norm_normalize hne)
  rw [NormedSpace.normalize, real_inner_smul_right, real_inner_smul_right,
    mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr hne))] at hle
  have horth := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp hmin q hq
  rw [real_inner_comm, inner_sub_left] at horth
  have hpos := real_inner_self_pos.mpr hne
  rw [inner_sub_left] at hpos
  exact (sub_pos.mp hpos).not_ge (hle.trans (sub_nonpos.mp horth))

theorem closedBall_sub_subset_face_hexSites (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (hb : closedBall p r ⊆ (twoWingChain C n).powerCell i) :
    let Q := twoWingChain C n
    closedBall p (r - Q.P / m) ⊆ (Q.disk i).face (hexSites C n m) := by
  intro Q z hz
  apply mem_of_forall_unit_inner_le ((Q.disk i).isClosed_face _) ((Q.disk i).convex_face _)
  intro d hd
  have hs : p + r • d ∈ closedBall p r := by
    rw [mem_closedBall, dist_self_add_left, norm_smul_of_nonneg hr.le, hd, mul_one]
  obtain ⟨q, hq, hsup⟩ := exists_face_hexSites_inner_ge C hn hm (hb hs) hd
  refine ⟨q, hq, ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd, one_pow,
    mul_one] at hsup
  have hproj := real_inner_le_norm (z - p) d
  rw [inner_sub_left, hd, mul_one, ← dist_eq_norm] at hproj
  linarith only [hproj.trans (mem_closedBall.mp hz), hsup]

theorem ball_sub_subset_interior_face_hexSites (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (hb : closedBall p r ⊆ (twoWingChain C n).powerCell i) :
    let Q := twoWingChain C n
    ball p (r - Q.P / m) ⊆ interior ((Q.disk i).face (hexSites C n m)) :=
  ball_subset_interior_closedBall.trans
    (interior_mono (closedBall_sub_subset_face_hexSites C hn hm hr hb))

theorem closedBall_half_subset_interior_face_hexSites (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (hb : closedBall p r ⊆ (twoWingChain C n).powerCell i)
    (hloss : (twoWingChain C n).P / m < r / 2) :
    closedBall p (r / 2) ⊆ interior (((twoWingChain C n).disk i).face (hexSites C n m)) := by
  refine (closedBall_subset_ball ?_).trans (ball_sub_subset_interior_face_hexSites C hn hm hr hb)
  exact lt_sub_comm.mp (by rwa [sub_half])

theorem eventually_closedBall_half_subset_interior_face_hexSites (hn : 0 < n) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ (i : Fin (wingCount R n + wingCount R n + 1)) (p : Pt),
      closedBall p r ⊆ (twoWingChain C n).powerCell i →
      closedBall p (r / 2) ⊆ interior (((twoWingChain C n).disk i).face (hexSites C n m)) := by
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (twoWingChain C n).P
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (Iio_mem_nhds (half_pos hr))]
    with m hm hloss i p hb
  exact closedBall_half_subset_interior_face_hexSites C hn hm hr hb hloss

theorem exists_closedBall_eventually_disjoint_sideGraphSet (hn : 0 < n)
    (hp : p ∈ interior ((twoWingChain C n).powerCell i)) :
    ∃ r > 0, ∀ᶠ m : ℕ in atTop,
      Disjoint (closedBall p r) (sideGraphSet (hexSites C n m)) := by
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    eventually_closedBall_half_subset_interior_face_hexSites C hn hr] with m hm hsub
  exact (disjoint_interior_face_sideGraphSet (occurrence_mem_facetDisks C hn hm i)).mono_left
    (hsub i p hb)

variable {α : Type*} {l : Filter α} [l.NeBot] {M : α → ℕ} {f : α → Pt}

theorem notMem_interior_powerCell_of_tendsto_sideGraphSet (hn : 0 < n)
    (hm : Tendsto M l atTop) (hf : Tendsto f l (𝓝 p))
    (hg : ∀ᶠ k in l, f k ∈ sideGraphSet (hexSites C n (M k)))
    (i : Fin (wingCount R n + wingCount R n + 1)) :
    p ∉ interior ((twoWingChain C n).powerCell i) := by
  intro hp
  obtain ⟨r, hr, hd⟩ := exists_closedBall_eventually_disjoint_sideGraphSet C hn hp
  have hball : ∀ᶠ k in l, f k ∈ closedBall p r := hf (closedBall_mem_nhds p hr)
  obtain ⟨_, hdis, hmem, hside⟩ := ((hm.eventually hd).and (hball.and hg)).exists
  exact disjoint_left.mp hdis hmem hside

end DelaunayStretch.LowerBound.TwoWingChain
