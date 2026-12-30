module

public import DelaunayChains.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Join
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.Topology.Order.Monotone

@[expose] public noncomputable section

namespace DelaunayChains.IntegerCoordinates
open Finset

variable {K : Set Pt} {c p q z v : Pt}

theorem frontier_eq_of_mem_segment (hK : Convex ℝ K) (hc : c ∈ interior K)
    (hp : p ∈ frontier K) (hq : q ∈ closure K) (hz : p ∈ segment ℝ c q) : p = q := by
  by_contra hn
  have hcp : c ≠ p := fun he => hp.2 (he ▸ hc)
  exact hp.2 (hK.openSegment_interior_closure_subset_interior hc hq
    (mem_openSegment_of_ne_left_right hcp (Ne.symm hn) hz))

theorem existsUnique_frontier_ray (hK : Convex ℝ K) (hk : IsCompact K)
    (hc : c ∈ interior K) (hv : v ≠ 0) :
    ∃! p, p ∈ frontier K ∧ SameRay ℝ v (p - c) := by
  let f (t : ℝ) := c + t • v
  have hf : Continuous f := by unfold f; fun_prop
  let A := f ⁻¹' K
  have h0 : 0 ∈ A := by simpa [A, f] using interior_subset hc
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall c
  have hb : BddAbove A := by
    refine ⟨R / ‖v‖, fun t ht => (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr ?_⟩
    have h := Metric.mem_closedBall.mp (hR (show f t ∈ K from ht))
    rw [dist_eq_norm, show f t = c + t • v from rfl, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs] at h
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans h
  have hm : IsGreatest A (sSup A) := (hk.isClosed.preimage hf).isGreatest_csSup ⟨0, h0⟩ hb
  have hp : f (sSup A) ∈ frontier K := by
    refine ⟨subset_closure hm.1, fun hi => ?_⟩
    have ha : sSup A ∈ interior A := mem_interior_iff_mem_nhds.mpr
      (hf.continuousAt (mem_interior_iff_mem_nhds.mp hi))
    have hlt := interior_mono (show A ⊆ Set.Iic (sSup A) from fun _ ht => hm.2 ht) ha
    rw [interior_Iic] at hlt
    exact lt_irrefl (sSup A) hlt
  have hr : SameRay ℝ v (f (sSup A) - c) := by
    simp only [f, add_sub_cancel_left]
    exact SameRay.rfl.nonneg_smul_right (hm.2 h0)
  refine ⟨_, ⟨hp, hr⟩, ?_⟩
  rintro q ⟨hq, hqv⟩
  have hs : SameRay ℝ (q -ᵥ c) (f (sSup A) -ᵥ c) :=
    hqv.symm.trans hr fun he => (hv he).elim
  rcases wbtw_total_of_sameRay_vsub_left hs with h | h
  · exact frontier_eq_of_mem_segment hK hc hq hp.1 h.mem_segment
  exact (frontier_eq_of_mem_segment hK hc hp hq.1 h.mem_segment).symm

theorem exists_frontier_segment (hK : Convex ℝ K) (hk : IsCompact K)
    (hc : c ∈ interior K) (hz : z ∈ K) : ∃ p ∈ frontier K, z ∈ segment ℝ c p := by
  have hex : ∃ p ∈ frontier K, SameRay ℝ (z - c) (p - c) := by
    by_cases he : z = c
    · obtain ⟨v, hv⟩ := exists_ne (0 : Pt)
      obtain ⟨p, ⟨hp, _⟩, _⟩ := existsUnique_frontier_ray hK hk hc hv
      exact ⟨p, hp, by simp [he]⟩
    exact (existsUnique_frontier_ray hK hk hc (sub_ne_zero.mpr he)).exists
  obtain ⟨p, hp, hr⟩ := hex
  refine ⟨p, hp, ?_⟩
  rcases wbtw_total_of_sameRay_vsub_left (x := c) (y := z) (z := p) hr with h | h
  · exact h.mem_segment
  rw [frontier_eq_of_mem_segment hK hc hp (subset_closure hz) h.mem_segment]
  exact right_mem_segment ..

theorem convexHull_triple_eq_union (c a b : Pt) :
    convexHull ℝ {c, a, b} = ⋃ p ∈ segment ℝ a b, segment ℝ c p := by
  rw [← convexJoin_singleton_segment, convexJoin_singleton_left]

theorem exists_triangle_of_not_collinear {a b d : Pt}
    (hn : ¬Collinear ℝ ({a, b, d} : Set Pt)) :
    ∃ T : Triangle, T.vertices = {a, b, d} := by
  let A : Affine.Simplex ℝ Pt 2 := ⟨![a, b, d], affineIndependent_iff_not_collinear_set.mpr hn⟩
  refine ⟨⟨{a, b, d}, card_eq_three.mpr ⟨a, b, d, ne₁₂_of_not_collinear hn,
    ne₁₃_of_not_collinear hn, ne₂₃_of_not_collinear hn, rfl⟩,
    ⟨A.circumcenter, A.circumradius, A.circumradius_pos⟩, ?_⟩, rfl⟩
  intro p hp
  simp only [mem_coe, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact A.dist_circumcenter_eq_circumradius 0
  · exact A.dist_circumcenter_eq_circumradius 1
  · exact A.dist_circumcenter_eq_circumradius 2

end DelaunayChains.IntegerCoordinates
