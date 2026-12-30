module

public import DelaunayDirect.GPMotion.LimitConfiguration
public import DelaunayDirect.GPMotion.TieBalls

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

variable {ι : Type*}

def NearestIn (q : ι → Pt) (U : Set Pt) (I : Set ι) : Prop :=
  ∀ z ∈ U, ∀ i, z ∈ cell q i → i ∈ I

variable [Finite ι] {p : ℕ → ι → Pt} {s i : ι} {a b : limitSites p}

theorem exists_mem_cell [Nonempty ι] (q : ι → Pt) (z : Pt) : ∃ i, z ∈ cell q i := by
  obtain ⟨i, _, hi⟩ := Set.univ.exists_min_image (fun i => dist (q i) z)
    Set.finite_univ Set.univ_nonempty
  exact ⟨i, fun k => hi k (Set.mem_univ _)⟩

theorem NearestIn.exists_mem_cell [Nonempty ι] {q : ι → Pt} {U : Set Pt} {I : Set ι}
    (h : NearestIn q U I) {z : Pt} (hz : z ∈ U) : ∃ i ∈ I, z ∈ cell q i := by
  obtain ⟨i, hi⟩ := GPMotion.exists_mem_cell q z
  exact ⟨i, h z hz i hi, hi⟩

def siteCluster (a : limitSites p) : Set ι :=
  {i | Tendsto (fun n => p n i) atTop (𝓝 a.val)}

theorem limitIndex_mem_siteCluster (a : limitSites p) : limitIndex a ∈ siteCluster a :=
  tendsto_limitIndex a

theorem eq_of_mem_siteCluster (ha : i ∈ siteCluster a) (hb : i ∈ siteCluster b) : a = b :=
  Subtype.ext (tendsto_nhds_unique ha hb)

theorem disjoint_siteCluster (hab : a ≠ b) : Disjoint (siteCluster a) (siteCluster b) :=
  Set.disjoint_left.mpr fun _ ha hb => hab (eq_of_mem_siteCluster ha hb)

theorem eventually_disjoint_cell_of_escape (a : limitSites p) (D : Disk)
    (he : Tendsto (fun n => ‖p n i‖) atTop atTop) :
    ∀ᶠ n in atTop, Disjoint (cell (p n) i) D.closedDisk := by
  have hfar : Tendsto (fun n => dist (p n i) D.center) atTop atTop :=
    (Metric.tendsto_dist_right_atTop_iff D.center).mpr (tendsto_norm_atTop_iff_cobounded.mp he)
  have hnear := (tendsto_limitIndex a).dist (tendsto_const_nhds (x := D.center))
  obtain ⟨r, hr⟩ := exists_gt (dist a.val D.center)
  filter_upwards [hnear.eventually_lt_const hr, hfar.eventually_gt_atTop (r + D.radius + D.radius)]
    with n hn hi
  refine Set.disjoint_left.mpr fun z hz hzD => hi.not_ge ?_
  have hd := (D.mem_closedDisk z).mp hzD
  calc
    _ ≤ dist (p n i) z + dist z D.center := dist_triangle _ _ _
    _ ≤ dist (p n (limitIndex a)) z + D.radius := add_le_add (hz _) hd
    _ ≤ r + D.radius + D.radius :=
      add_le_add_left ((dist_triangle_right _ _ D.center).trans (add_le_add hn.le hd)) _

namespace SiteLimits

theorem eventually_nearest_limit (h : SiteLimits p s) (a : limitSites p) (D : Disk)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, ∀ z ∈ D.closedDisk, z ∈ cell (p n) i →
      ∃ k : limitSites p, i ∈ siteCluster k ∧ dist k.val z < dist a.val z + ε := by
  refine eventually_all.mpr fun i => ?_
  rcases h.tendsto_or_escape i with ⟨k, hk⟩ | he
  · have herr := (tendsto_iff_dist_tendsto_zero.mp hk).add
      (tendsto_iff_dist_tendsto_zero.mp (tendsto_limitIndex a))
    filter_upwards [herr.eventually_lt_const (by simpa using hε : 0 + 0 < ε)] with n hn z _ hz
    refine ⟨k, hk, ?_⟩
    calc
      _ ≤ dist (p n i) k.val + dist (p n i) z := dist_triangle_left _ _ _
      _ ≤ dist (p n i) k.val + (dist (p n (limitIndex a)) a.val + dist a.val z) :=
        add_le_add le_rfl ((hz (limitIndex a)).trans (dist_triangle _ _ _))
      _ < dist a.val z + ε := by
        rw [← add_assoc, add_comm _ (dist a.val z)]
        exact add_lt_add_right hn _
  · filter_upwards [eventually_disjoint_cell_of_escape a D he] with n hn z hzD hz
    exact (Set.disjoint_left.mp hn hz hzD).elim

theorem eventually_nearest_pair (h : SiteLimits p s)
    (B : TieBalls (Subtype.val : limitSites p → Pt) a b) :
    ∀ᶠ n in atTop, NearestIn (p n) B.outer.closedDisk (siteCluster a ∪ siteCluster b) := by
  filter_upwards [h.eventually_nearest_limit a B.outer B.outer.radius_pos] with n hn z hz i hi
  obtain ⟨k, hk, hd⟩ := hn i z hz hi
  by_cases hka : k = a
  · exact Or.inl (hka ▸ hk)
  by_cases hkb : k = b
  · exact Or.inr (hkb ▸ hk)
  have hg := B.gap k hka hkb z hz
  exact (hd.not_ge ((add_le_add_left (le_max_left _ _) _).trans hg.le)).elim

theorem eventually_nearest_side (h : SiteLimits p s) {D U : Disk}
    (hside : StrictSubball D U a.val b.val)
    (hpair : ∀ᶠ n in atTop, NearestIn (p n) D.closedDisk (siteCluster a ∪ siteCluster b)) :
    ∀ᶠ n in atTop, NearestIn (p n) U.closedDisk (siteCluster a) := by
  filter_upwards [hpair, h.eventually_nearest_limit a U U.radius_pos] with n hp hn z hz i hi
  have hzD : z ∈ D.closedDisk := Metric.ball_subset_closedBall (hside.inside hz)
  refine (hp z hzD i hi).resolve_right fun hb => ?_
  obtain ⟨k, hk, hd⟩ := hn i z hz hi
  obtain rfl := eq_of_mem_siteCluster hk hb
  exact hd.not_ge (hside.gap z hz).le

end SiteLimits

structure ClusterWinners (B : TieBalls (Subtype.val : limitSites p → Pt) a b) (n : ℕ) : Prop where
  only : NearestIn (p n) B.outer.closedDisk (siteCluster a ∪ siteCluster b)
  left : NearestIn (p n) B.left.closedDisk (siteCluster a)
  right : NearestIn (p n) B.right.closedDisk (siteCluster b)

theorem SiteLimits.eventually_clusterWinners (h : SiteLimits p s)
    (B : TieBalls (Subtype.val : limitSites p → Pt) a b) :
    ∀ᶠ n in atTop, ClusterWinners B n := by
  have hp := h.eventually_nearest_pair B
  have hl := h.eventually_nearest_side B.left_side hp
  have hr := h.eventually_nearest_side B.right_side (by rwa [Set.union_comm])
  filter_upwards [hp, hl, hr] with n hn hL hR
  exact ⟨hn, hL, hR⟩

theorem SiteLimits.exists_clusterBalls (h : SiteLimits p s)
    (hab : (forcedGraph (Subtype.val : limitSites p → Pt)).Adj a b) :
    ∃ B : TieBalls (Subtype.val : limitSites p → Pt) a b,
      ∀ᶠ n in atTop, ClusterWinners B n := by
  obtain ⟨_, ht⟩ := exactTie_of_adj Subtype.val_injective hab
  obtain ⟨B, _⟩ := ht.exists_tieBalls Subtype.val_injective
  exact ⟨B, h.eventually_clusterWinners B⟩

end DelaunayDirect.GPMotion
