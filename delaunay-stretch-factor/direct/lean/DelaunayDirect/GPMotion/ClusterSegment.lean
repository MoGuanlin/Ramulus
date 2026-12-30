module

public import DelaunayDirect.GPMotion.ClusterBalls
public import DelaunayDirect.GPMotion.GenericSegment
import Mathlib.Topology.Order.IntermediateValue

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open AffineMap Filter

variable {ι : Type*} {q : ι → Pt} {x y : Pt} {u v : ℝ} {i : ι}

structure GapWinner (q : ι → Pt) (x y : Pt) (u v : ℝ) (i : ι) : Prop where
  lt : u < v
  off : ∀ t ∈ Set.Ioo u v, OffBisectors q (lineMap x y t)
  nearest : ∀ t ∈ Set.Icc u v, lineMap x y t ∈ cell q i

theorem GapWinner.left (h : GapWinner q x y u v i) : lineMap x y u ∈ cell q i :=
  h.nearest _ (Set.left_mem_Icc.mpr h.lt.le)

theorem GapWinner.right (h : GapWinner q x y u v i) : lineMap x y v ∈ cell q i :=
  h.nearest _ (Set.right_mem_Icc.mpr h.lt.le)

theorem GapWinner.unique (h : GapWinner q x y u v i) {t : ℝ} (ht : t ∈ Set.Ioo u v)
    {j : ι} (hj : lineMap x y t ∈ cell q j) : j = i := by
  by_contra hji
  exact h.off t ht j i hji ((hj i).antisymm (h.nearest t (Set.Ioo_subset_Icc_self ht) j))

section Gaps

variable [Finite ι] [Nonempty ι]

theorem exists_gapWinner (huv : u < v)
    (hfree : ∀ t ∈ Set.Ioo u v, t ∉ bisectorTimes q x y) :
    ∃ i, GapWinner q x y u v i := by
  obtain ⟨r, hr⟩ := Set.nonempty_Ioo.mpr huv
  obtain ⟨i, hi⟩ := exists_mem_cell q (lineMap x y r)
  have hd (k : ι) : Continuous fun t : ℝ => dist (q k) (lineMap x y t) :=
    continuous_const.dist (continuous_const.lineMap continuous_const continuous_id)
  refine ⟨i, huv, fun t ht j k hjk he => hfree t ht ⟨j, k, hjk, he⟩, ?_⟩
  intro t ht j
  by_cases hij : i = j
  · exact hij ▸ le_rfl
  have hsub : Set.Ioo u v ⊆
      {s : ℝ | dist (q i) (lineMap x y s) ≤ dist (q j) (lineMap x y s)} := by
    intro s hs
    rw [Set.mem_ofPred]
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨w, hw, he⟩ := isPreconnected_Ioo.intermediate_value₂ hr hs
      (hd i).continuousOn (hd j).continuousOn (hi j) hlt.le
    exact hfree w hw ⟨i, j, hij, he⟩
  exact closure_minimal hsub (isClosed_le (hd i) (hd j)) (by rwa [closure_Ioo huv.ne])

theorem OffBisectors.exists_next_gap (hx : OffBisectors q x) (y : Pt) (hu : u < 1) :
    ∃ v ∈ insert 1 (bisectorTimes q x y), v ≤ 1 ∧ ∃ i, GapWinner q x y u v i := by
  have hf := (hx.finite_bisectorTimes y).insert 1
  obtain ⟨v, ⟨hv, huv⟩, hmin⟩ := Set.exists_min_image _ id (hf.sep (u < ·))
    ⟨1, Set.mem_insert _ _, hu⟩
  refine ⟨v, hv, hmin 1 ⟨Set.mem_insert _ _, hu⟩, exists_gapWinner huv ?_⟩
  exact fun t ht he => ht.2.not_ge (hmin t ⟨Set.mem_insert_of_mem _ he, ht.1⟩)

theorem GenericSegment.exists_cluster_change (g : GenericSegment q x y)
    {A B : Set ι} (hd : Disjoint A B) (hs : NearestIn q (segment ℝ x y) (A ∪ B))
    (hx : ∀ i, x ∈ cell q i → i ∈ A) (hy : ∀ j, y ∈ cell q j → j ∈ B) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ u t v : ℝ, 0 ≤ u ∧ v ≤ 1 ∧
      GapWinner q x y u t i ∧ GapWinner q x y t v j ∧ ExactTie q i j (lineMap x y t) := by
  let E := insert 1 (bisectorTimes q x y)
  let ends := {t ∈ E | t ≤ 1 ∧ ∃ u, 0 ≤ u ∧ ∃ i ∈ A, GapWinner q x y u t i}
  have hfin : ends.Finite := ((g.left.finite_bisectorTimes y).insert 1).sep _
  have hne : ends.Nonempty := by
    obtain ⟨v, hv, hv1, i, h⟩ := g.left.exists_next_gap y zero_lt_one
    exact ⟨v, hv, hv1, 0, le_rfl, i, hx i (by simpa using h.left), h⟩
  obtain ⟨t, ⟨_, ht1, u, hu, i, hi, hL⟩, hmax⟩ := Set.exists_max_image ends id hfin hne
  have ht : t < 1 := ht1.lt_of_ne fun he =>
    Set.disjoint_left.mp hd hi (hy i (by simpa [he] using hL.right))
  obtain ⟨v, hv, hv1, j, hR⟩ := g.left.exists_next_gap y ht
  have hz := lineMap_mem_segment ℝ x y (t := t) ⟨hu.trans hL.lt.le, ht1⟩
  have hj : j ∈ B := (hs _ hz j hR.left).resolve_left fun hjA =>
    hR.lt.not_ge (hmax v ⟨hv, hv1, t, hu.trans hL.lt.le, j, hjA, hR⟩)
  have hij : i ≠ j := fun he => Set.disjoint_left.mp hd hi (he.symm ▸ hj)
  exact ⟨i, hi, j, hj, u, t, v, hu, hv1, hL, hR, g.exactTie hz hij hL.right hR.left⟩

end Gaps

variable [Finite ι] {p : ℕ → ι → Pt} {s : ι} {a b : limitSites p}
    {B : TieBalls (Subtype.val : limitSites p → Pt) a b} {n : ℕ}

theorem ClusterWinners.exists_exactTie (h : ClusterWinners B n)
    (hn : Function.Injective (p n)) :
    ∃ i ∈ siteCluster a, ∃ j ∈ siteCluster b, ∃ z ∈ B.outer.openDisk, ExactTie (p n) i j z := by
  let _ : Nonempty ι := ⟨limitIndex a⟩
  obtain ⟨x, hx, y, hy, g⟩ := exists_genericSegment hn B.left B.right
  have hL : x ∈ B.left.closedDisk := Metric.ball_subset_closedBall hx
  have hR : y ∈ B.right.closedDisk := Metric.ball_subset_closedBall hy
  have hseg : segment ℝ x y ⊆ B.outer.openDisk :=
    (convex_ball _ _).segment_subset (B.left_side.inside hL) (B.right_side.inside hR)
  obtain ⟨i, hi, j, hj, u, t, v, hu, hv, h₁, h₂, ht⟩ := g.exists_cluster_change
    (disjoint_siteCluster B.tie.ne) (fun z hz => h.only z (Metric.ball_subset_closedBall (hseg hz)))
    (h.left x hL) (h.right y hR)
  exact ⟨i, hi, j, hj, _, hseg (lineMap_mem_segment ℝ x y
    ⟨hu.trans h₁.lt.le, h₂.lt.le.trans hv⟩), ht⟩

namespace SiteLimits

theorem eventually_cluster_edge (h : SiteLimits p s)
    (hab : (forcedGraph (Subtype.val : limitSites p → Pt)).Adj a b) :
    ∀ᶠ n in atTop, ∃ i ∈ siteCluster a, ∃ j ∈ siteCluster b, (forcedGraph (p n)).Adj i j := by
  obtain ⟨B, hB⟩ := h.exists_clusterBalls hab
  filter_upwards [hB] with n hn
  obtain ⟨i, hi, j, hj, _, _, ht⟩ := hn.exists_exactTie (h.injective n)
  exact ⟨i, hi, j, hj, ht.adj (h.injective n)⟩

theorem frequently_cluster_edge (h : SiteLimits p s)
    (hab : (forcedGraph (Subtype.val : limitSites p → Pt)).Adj a b) :
    ∃ i ∈ siteCluster a, ∃ j ∈ siteCluster b, ∃ᶠ n in atTop, (forcedGraph (p n)).Adj i j := by
  obtain ⟨i, hi, hfreq⟩ := (siteCluster a).toFinite.frequently_exists.mp
    (h.eventually_cluster_edge hab).frequently
  exact ⟨i, hi, (siteCluster b).toFinite.frequently_exists.mp hfreq⟩

theorem forcedFeasible_label (h : SiteLimits p s) : ForcedFeasible Subtype.val h.label := by
  intro a b hab
  obtain ⟨i, hi, j, hj, hfreq⟩ := h.frequently_cluster_edge hab
  exact le_of_tendsto_of_tendsto_of_frequently
    ((h.tendsto_label hi).sub (h.tendsto_label hj)).abs (Tendsto.dist hi hj)
    (hfreq.mono fun n hn => abs_forcedDist_sub_le_of_adj (h.injective n) s hn)

end SiteLimits

end DelaunayDirect.GPMotion
