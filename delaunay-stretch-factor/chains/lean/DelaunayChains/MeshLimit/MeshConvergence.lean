module

public import DelaunayChains.MeshLimit.FiniteMesh
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace DelaunayChains.MeshLimit.FiniteMesh

open Set Filter Metric
open scoped Topology

variable {D : MeshData} (M : FiniteMesh D) {p : Pt}

theorem infDist_boundary (n : ℕ) (hp : p ∈ D.sigma ∪ frame ∪ axialRays) :
    infDist p (M.sites n : Set Pt) < meshStep n := by
  have near {A : Set Pt} (N : MeshNet A n) (hs : N.points ⊆ M.netSites n) (ha : p ∈ A) :
      infDist p (M.sites n : Set Pt) < meshStep n := by
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (N.cover ha)
    have hmem : q ∈ M.sites n := M.boundary_mem n (.inl (.inr (hs hq)))
    exact (infDist_le_dist_of_mem hmem).trans_lt (mem_ball.mp hpq)
  rcases hp with (hp | hp) | hp
  · exact near (M.figureNet n) (subset_union_left.trans subset_union_left) hp
  · exact near (M.frameNet n) (subset_union_right.trans subset_union_left) hp
  · exact near (M.axisNet n) subset_union_right hp

theorem tendsto_patch {i : ℕ} (hp : p ∈ D.patch i) :
    Tendsto (fun n => infDist p (M.sites n : Set Pt)) atTop (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (D.open_patch i) p hp
  have hs : Tendsto (fun n => 2 * meshStep n) atTop (𝓝 0) := by
    simpa using tendsto_meshStep.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => infDist_nonneg) ?_
  filter_upwards [eventually_ge_atTop i, hs.eventually_lt_const hr] with n hi hn
  obtain ⟨z, hz⟩ := (D.square i).exists_latticePoint_near p (meshStep_pos n)
  have hq := hball (mem_ball'.mpr (hz.trans hn))
  exact (infDist_le_dist_of_mem ((M.mem_sites_in_patch hq).mpr ⟨hi, z, rfl⟩)).trans hz.le

theorem tendsto_infDist (hp : p ∈ D.K) :
    Tendsto (fun n => infDist p (M.sites n : Set Pt)) atTop (𝓝 0) := by
  by_cases hb : p ∈ D.sigma ∪ frame ∪ axialRays
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_meshStep
      (fun _ => infDist_nonneg) (fun n => (M.infDist_boundary n hb).le)
  obtain ⟨i, hi, _⟩ := D.priority_cover ⟨hp, hb⟩
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le infDist_nonneg,
    fun ε hε => ?_⟩
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hi _ (half_pos hε)
  filter_upwards [(M.tendsto_patch hq).eventually_lt_const (half_pos hε)] with n hn
  exact infDist_le_infDist_add_dist.trans_lt ((add_lt_add hn hpq).trans_eq (add_halves ε))

theorem eventually_infDist_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ D.K, infDist p (M.sites n : Set Pt) < ε := by
  obtain ⟨E, hE, hfin, hnet⟩ := finite_approx_of_totallyBounded D.compact.totallyBounded _
    (half_pos hε)
  have small : ∀ᶠ n in atTop, ∀ q ∈ E, infDist q (M.sites n : Set Pt) < ε / 2 :=
    hfin.eventually_all.mpr fun _ hq => (M.tendsto_infDist (hE hq)).eventually_lt_const (half_pos hε)
  filter_upwards [small] with n hn p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hnet hp)
  exact infDist_le_infDist_add_dist.trans_lt
    ((add_lt_add (hn q hq) (mem_ball.mp hpq)).trans_eq (add_halves ε))

theorem uniform_infDist :
    TendstoUniformlyOn (fun n p => infDist p (M.sites n : Set Pt)) (fun _ => 0) atTop D.K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [M.eventually_infDist_lt hε] with n hn p hp
  rw [dist_zero_left, Real.norm_of_nonneg infDist_nonneg]
  exact hn p hp

theorem tendsto_hausdorffDist :
    Tendsto (fun n => hausdorffDist (M.sites n : Set Pt) D.K) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le hausdorffDist_nonneg,
    fun ε hε => ?_⟩
  filter_upwards [M.eventually_infDist_lt (half_pos hε)] with n hn
  refine (hausdorffDist_le_of_infDist (half_pos hε).le ?_ (fun p hp => (hn p hp).le)).trans_lt
    (half_lt_self hε)
  exact fun _ hp => (infDist_zero_of_mem (M.subset_K n hp)).trans_le (half_pos hε).le

theorem exists_approximants (hp : p ∈ D.K) :
    ∃ v : ℕ → Pt, (∀ n, v n ∈ M.sites n) ∧ Tendsto v atTop (𝓝 p) := by
  choose v hv he using fun n => (M.sites n).finite_toSet.isCompact.exists_infDist_eq_dist
    ⟨D.leftTip, (M.tips_mem n).1⟩ p
  exact ⟨v, hv, tendsto_iff_dist_tendsto_zero.mpr ((M.tendsto_infDist hp).congr'
    (Eventually.of_forall fun n => (he n).trans (dist_comm _ _)))⟩

end DelaunayChains.MeshLimit.FiniteMesh
