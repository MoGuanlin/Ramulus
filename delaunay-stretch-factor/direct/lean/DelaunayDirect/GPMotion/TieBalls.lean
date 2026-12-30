module

public import DelaunayDirect.GPMotion.ForcedGraph

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

variable {a b : Pt} {D U : Disk}

private theorem eventually_radius_gap {u v : ℝ} (h : u < v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), u + r + r + r < v := by
  have hr : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact (((hr.const_add u).add hr).add hr).eventually_lt_const (by simpa using h)

private theorem gap_on_closedDisk {z : Pt} (hz : z ∈ D.closedDisk)
    (hg : dist a D.center + D.radius + D.radius + D.radius < dist b D.center) :
    dist a z + D.radius < dist b z := by
  have h := (D.mem_closedDisk z).mp hz
  have ha := (dist_triangle_right a z D.center).trans (add_le_add le_rfl h)
  have hb := (dist_triangle b z D.center).trans (add_le_add le_rfl h)
  exact lt_of_add_lt_add_right ((add_le_add_left (add_le_add_left ha _) _).trans_lt
    (hg.trans_le hb))

structure StrictSubball (D U : Disk) (a b : Pt) : Prop where
  inside : U.closedDisk ⊆ D.openDisk
  gap : ∀ z ∈ U.closedDisk, dist a z + U.radius < dist b z

theorem StrictSubball.closure_subset (h : StrictSubball D U a b) :
    closure U.openDisk ⊆ D.openDisk ∩ {z | dist a z < dist b z} := by
  intro z hz
  have hu : z ∈ U.closedDisk := Metric.closure_ball_subset_closedBall hz
  exact ⟨h.inside hu, (lt_add_of_pos_right _ U.radius_pos).trans (h.gap z hu)⟩

theorem exists_strictSubball (hab : a ≠ b) (he : dist a D.center = dist b D.center) :
    ∃ U, StrictSubball D U a b := by
  let x := fun t : ℝ => D.center + t • (a - b)
  have hx : Tendsto x (𝓝[>] 0) (𝓝 D.center) := by
    have hc : Continuous x := continuous_const.add (continuous_id.smul continuous_const)
    simpa [x] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ht, htD⟩ := (eventually_mem_nhdsWithin.and
    (hx.eventually (Metric.ball_mem_nhds _ D.radius_pos))).exists
  have hlt : dist a (x t) < dist b (x t) := by
    dsimp only [x]
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, ← sub_neg, dist_sq_diff_shift, he,
      sub_self, real_inner_self_eq_norm_sq, sub_neg]
    exact mul_pos ht (mul_pos zero_lt_two (sq_pos_of_pos (norm_sub_pos_iff.mpr hab)))
  have hi : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < D.radius - dist (x t) D.center :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr (Metric.mem_ball.mp htD)))
  obtain ⟨r, hr, hi', hg⟩ := (eventually_mem_nhdsWithin.and
    (hi.and (eventually_radius_gap hlt))).exists
  refine ⟨⟨x t, r, hr⟩, Metric.closedBall_subset_ball' (lt_sub_iff_add_lt.mp hi'), ?_⟩
  exact fun _ hz => gap_on_closedDisk hz hg

structure TieBalls {ι : Type*} (q : ι → Pt) (i j : ι) where
  outer : Disk
  left : Disk
  right : Disk
  tie : ExactTie q i j outer.center
  gap : ∀ k, k ≠ i → k ≠ j → ∀ z ∈ outer.closedDisk,
    max (dist (q i) z) (dist (q j) z) + outer.radius < dist (q k) z
  left_side : StrictSubball outer left (q i) (q j)
  right_side : StrictSubball outer right (q j) (q i)

variable {ι : Type*} [Finite ι] {q : ι → Pt} {i j : ι} {c : Pt}

theorem ExactTie.exists_tieBalls (h : ExactTie q i j c) (hp : Function.Injective q) :
    ∃ B : TieBalls q i j, B.outer.center = c := by
  have hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, k ≠ i → k ≠ j →
      dist (q i) c + r + r + r < dist (q k) c := by
    exact eventually_all.mpr fun k => eventually_all.mpr fun hki =>
      eventually_all.mpr fun hkj => eventually_radius_gap (h.gap k hki hkj)
  obtain ⟨r, hr, hgap⟩ := (eventually_mem_nhdsWithin.and hg).exists
  let D : Disk := ⟨c, r, hr⟩
  obtain ⟨L, hL⟩ := exists_strictSubball (D := D) (hp.ne h.ne) h.eq
  obtain ⟨R, hR⟩ := exists_strictSubball (D := D) (hp.ne h.ne.symm) h.eq.symm
  refine ⟨⟨D, L, R, h, ?_, hL, hR⟩, rfl⟩
  intro k hki hkj z hz
  have hi := hgap k hki hkj
  rw [← max_add_add_right, max_lt_iff]
  exact ⟨gap_on_closedDisk hz hi, gap_on_closedDisk hz (h.eq ▸ hi)⟩

end DelaunayDirect.GPMotion
