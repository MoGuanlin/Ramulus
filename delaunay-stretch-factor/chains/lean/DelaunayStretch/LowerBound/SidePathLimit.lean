module

public import DelaunayStretch.LowerBound.ShortestSidePaths
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Filter
open scoped Topology

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ}

def sideLiminf (n : ℕ) : ℝ := liminf (d_m C n) atTop

theorem eventually_d_m_mem_Icc (hn : 0 < n) :
    ∀ᶠ m in atTop, d_m C n m ∈ Icc (twoWingChain C n).L (twoWingChain C n).P := by
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨hl, hu, -⟩ := d_m_bounds C hn hm
  exact ⟨hl, hu⟩

theorem exists_mesh_tendsto_sideLiminf (hn : 0 < n) :
    ∃ M : ℕ → ℕ, StrictMono M ∧ (∀ i, 2 ≤ M i) ∧
      Tendsto (fun i => d_m C n (M i)) atTop (𝓝 (sideLiminf C n)) := by
  have h := eventually_d_m_mem_Icc C hn
  have hc : MapClusterPt (sideLiminf C n) atTop (d_m C n) :=
    MapClusterPt.liminf (isCoboundedUnder_ge_of_eventually_le _ (h.mono fun _ hm => hm.2))
      (isBoundedUnder_of_eventually_ge (h.mono fun _ hm => hm.1))
  obtain ⟨φ, hφ, hd⟩ := hc.tendsto_subseq
  exact ⟨fun i => φ (i + 2), hφ.comp (strictMono_id.add_const 2),
    fun i => (Nat.le_add_left 2 i).trans (hφ.id_le (i + 2)), hd.comp (tendsto_add_atTop_nat 2)⟩

theorem sideLiminf_bounds (hn : 0 < n) :
    0 < (twoWingChain C n).L ∧ (twoWingChain C n).L ≤ sideLiminf C n ∧
      sideLiminf C n ≤ (twoWingChain C n).P ∧ (twoWingChain C n).P < 6 := by
  obtain ⟨M, hM, -, hd⟩ := exists_mesh_tendsto_sideLiminf C hn
  have h := isClosed_Icc.mem_of_tendsto hd
    (hM.tendsto_atTop.eventually (eventually_d_m_mem_Icc C hn))
  obtain ⟨hp, h6⟩ := twoWingChain_P_bounds C n
  exact ⟨(twoWingChain C n).L_pos, h.1, h.2, hp.trans_lt h6⟩

theorem sideLiminf_mem_Ioo (hn : 0 < n) : sideLiminf C n ∈ Ioo (0 : ℝ) 6 := by
  obtain ⟨hl, hlt, htp, hp⟩ := sideLiminf_bounds C hn
  exact ⟨hl.trans_le hlt, htp.trans_lt hp⟩

open scoped BoundedContinuousFunction in
theorem exists_subseq_tendstoUniformlyOn_shortestSideCurve (hn : 0 < n)
    {M : ℕ → ℕ} (hm : ∀ i, 2 ≤ M i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : ℝ → Pt,
      TendstoUniformlyOn (fun i => shortestSideCurve C hn (hm (φ i))) γ atTop (Icc 0 6) := by
  let I := Icc (0 : ℝ) 6
  let f : ℕ → I →ᵇ Pt := fun i => BoundedContinuousFunction.mkOfCompact
    ⟨I.domRestrict (shortestSideCurve C hn (hm i)),
      ((lipschitzWith_shortestSideCurve C hn (hm i)).restrict I).continuous⟩
  have hcompact : IsCompact (closure (range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli _ (isCompact_pathBox R) _ ?_ ?_
    · rintro _ t ⟨i, rfl⟩
      exact shortestSideCurve_mem_pathBox C hn (hm i) t
    · refine (LipschitzWith.uniformEquicontinuous _ 1 ?_).equicontinuous
      rintro ⟨_, i, rfl⟩
      exact (lipschitzWith_shortestSideCurve C hn (hm i)).restrict I
  obtain ⟨g, -, φ, hφ, hg⟩ := hcompact.tendsto_subseq (x := f)
    (fun i => subset_closure (mem_range_self i))
  have h06 : (0 : ℝ) ≤ 6 := by norm_num
  refine ⟨φ, hφ, IccExtend h06 g, ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe,
    show IccExtend h06 g ∘ Subtype.val = ⇑g from funext (IccExtend_val h06 g)]
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg

structure SidePathLimit (hn : 0 < n) where
  mesh : ℕ → ℕ
  strictMono : StrictMono mesh
  mesh_ge : ∀ i, 2 ≤ mesh i
  tendsto_d_m : Tendsto (fun i => d_m C n (mesh i)) atTop (𝓝 (sideLiminf C n))
  curve : ℝ → Pt
  uniform : TendstoUniformlyOn (fun i => shortestSideCurve C hn (mesh_ge i)) curve atTop (Icc 0 6)

theorem nonempty_sidePathLimit (hn : 0 < n) : Nonempty (SidePathLimit C hn) := by
  obtain ⟨M, hM, hm, hd⟩ := exists_mesh_tendsto_sideLiminf C hn
  obtain ⟨φ, hφ, γ, hγ⟩ := exists_subseq_tendstoUniformlyOn_shortestSideCurve C hn hm
  exact ⟨⟨M ∘ φ, hM.comp hφ, fun i => hm (φ i), hd.comp hφ.tendsto_atTop, γ, hγ⟩⟩

namespace SidePathLimit

variable {C} {hn : 0 < n} (γ : SidePathLimit C hn) {s t : ℝ}

theorem tendsto_mesh : Tendsto γ.mesh atTop atTop := γ.strictMono.tendsto_atTop

theorem tendsto_at (ht : t ∈ Icc (0 : ℝ) 6) :
    Tendsto (fun i => shortestSideCurve C hn (γ.mesh_ge i) t) atTop (𝓝 (γ.curve t)) :=
  γ.uniform.tendsto_at ht

theorem tendsto_dist (hs : s ∈ Icc (0 : ℝ) 6) (ht : t ∈ Icc (0 : ℝ) 6) :
    Tendsto (fun i => dist (shortestSideCurve C hn (γ.mesh_ge i) s)
      (shortestSideCurve C hn (γ.mesh_ge i) t)) atTop (𝓝 (dist (γ.curve s) (γ.curve t))) :=
  (γ.tendsto_at hs).dist (γ.tendsto_at ht)

theorem lipschitzOnWith : LipschitzOnWith 1 γ.curve (Icc 0 6) := by
  refine .mk_one fun s hs t ht => le_of_tendsto' (γ.tendsto_dist hs ht) fun i => ?_
  simpa only [NNReal.coe_one, one_mul] using
    (lipschitzWith_shortestSideCurve C hn (γ.mesh_ge i)).dist_le_mul s t

theorem mapsTo_pathBox : MapsTo γ.curve (Icc 0 6) (pathBox R) :=
  fun t ht => (isClosed_pathBox R).mem_of_tendsto (γ.tendsto_at ht)
    (Eventually.of_forall fun i => shortestSideCurve_mem_pathBox C hn (γ.mesh_ge i) t)

@[simp] theorem curve_zero : γ.curve 0 = leftTerminal R n := by
  have h := γ.tendsto_at (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 6))
  simp only [shortestSideCurve_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem dist_rightTerminal_le (ht : t ∈ Icc (0 : ℝ) 6) :
    dist (γ.curve t) (rightTerminal R n) ≤ max (sideLiminf C n - t) 0 := by
  refine le_of_tendsto_of_tendsto' ((γ.tendsto_at ht).dist tendsto_const_nhds)
    ((γ.tendsto_d_m.sub tendsto_const_nhds).max tendsto_const_nhds) fun i => ?_
  rcases le_total (d_m C n (γ.mesh i)) t with h | h
  · rw [(shortestSideCurve_eq_rightTerminal_iff C hn (γ.mesh_ge i)).mpr h, dist_self]
    exact le_max_right _ _
  · have hd := dist_shortestSideCurve_rightTerminal_le C hn (γ.mesh_ge i) t
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hd
    exact hd.trans (le_max_left _ _)

theorem curve_eq_rightTerminal (ht : t ∈ Icc (sideLiminf C n) 6) :
    γ.curve t = rightTerminal R n := by
  have ht0 := (sideLiminf_mem_Ioo C hn).1.le.trans ht.1
  exact dist_le_zero.mp ((γ.dist_rightTerminal_le ⟨ht0, ht.2⟩).trans
    (max_le (sub_nonpos.mpr ht.1) le_rfl))

@[simp] theorem curve_arrival : γ.curve (sideLiminf C n) = rightTerminal R n :=
  γ.curve_eq_rightTerminal (left_mem_Icc.mpr (sideLiminf_mem_Ioo C hn).2.le)

end SidePathLimit

end DelaunayStretch.LowerBound.TwoWingChain
