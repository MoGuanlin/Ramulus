module

public import DelaunayChains.MeshLimit.MeshConvergence
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set Filter Metric
open scoped InnerProductSpace Topology

def relativePower (o X V : Pt) : ℝ :=
  ‖V‖ ^ 2 - ‖X‖ ^ 2 - 2 * ⟪o, V - X⟫_ℝ

theorem relativePower_eq_dist_sq_sub (o X V : Pt) :
    relativePower o X V = dist V o ^ 2 - dist X o ^ 2 := by
  simp only [relativePower, dist_eq_norm, norm_sub_sq_real, inner_sub_right,
    real_inner_comm o V, real_inner_comm o X]
  ring

theorem relativePower_eq_power {O : Disk} {X : Pt} (hX : X ∈ O.circle) (V : Pt) :
    relativePower O.center X V = O.power V := by
  rw [relativePower_eq_dist_sq_sub, (O.mem_circle X).mp hX, Disk.power]

theorem adj_relativePower {S : Finset Pt} (A : DelaunayTriangulation S) {u v : S}
    (he : A.graph.Adj u v) :
    ∃ o : Pt, (∀ V ∈ S, 0 ≤ relativePower o u.val V) ∧ relativePower o u.val v.val = 0 := by
  obtain ⟨_, T, hT, hu, hv⟩ := he
  refine ⟨T.circumdisk.center, ?_, ?_⟩
  · intro V hV
    rw [relativePower_eq_power (T.on_circle hu)]
    exact A.power_nonneg hT hV
  · rw [relativePower_eq_power (T.on_circle hu), Disk.power_eq_zero_iff]
    exact T.on_circle hv

theorem exists_center_subseq (o : ℕ → Pt) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ((∃ c, Tendsto (o ∘ k) atTop (𝓝 c)) ∨
        ∃ d : Pt, ‖d‖ = 1 ∧ Tendsto (fun n => ‖o (k n)‖) atTop atTop ∧
          Tendsto (NormedSpace.normalize ∘ o ∘ k) atTop (𝓝 d)) := by
  by_cases hb : ∃ R : ℝ, ∀ᶠ n in atTop, ‖o n‖ ≤ R
  · obtain ⟨R, hR⟩ := hb
    obtain ⟨c, _, k, hk, hc⟩ := (isCompact_closedBall (0 : Pt) R).tendsto_subseq'
      (x := o) (hR.frequently.mono fun _ hn => mem_closedBall_zero_iff.mpr hn)
    exact ⟨k, hk, .inl ⟨c, hc⟩⟩
  have large (n : ℕ) : ∃ᶠ j in atTop, (n : ℝ) < ‖o j‖ :=
    (not_eventually.mp (fun h => hb ⟨n, h⟩)).mono fun _ hj => lt_of_not_ge hj
  obtain ⟨j, hj, hlarge⟩ := extraction_forall_of_frequently large
  have hnorm : Tendsto (fun n => ‖o (j n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hlarge n).le) tendsto_natCast_atTop_atTop
  have unit (n) : NormedSpace.normalize (o (j n)) ∈ sphere (0 : Pt) 1 :=
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize
      (norm_pos_iff.mp ((Nat.cast_nonneg n).trans_lt (hlarge n))))
  obtain ⟨d, hd, k, hk, hdir⟩ := (isCompact_sphere (0 : Pt) 1).tendsto_subseq unit
  exact ⟨j ∘ k, hj.comp hk, .inr ⟨d, mem_sphere_zero_iff_norm.mp hd,
    hnorm.comp hk.tendsto_atTop, hdir⟩⟩

section Limits

variable {o x v : ℕ → Pt} {c d X V : Pt}

theorem tendsto_relativePower (ho : Tendsto o atTop (𝓝 c))
    (hx : Tendsto x atTop (𝓝 X)) (hv : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n => relativePower (o n) (x n) (v n)) atTop (𝓝 (relativePower c X V)) :=
  ((hv.norm.pow 2).sub (hx.norm.pow 2)).sub ((ho.inner (𝕜 := ℝ) (hv.sub hx)).const_mul 2)

theorem relativePower_div_two_norm (o X V : Pt) :
    relativePower o X V / (2 * ‖o‖) =
      (‖V‖ ^ 2 - ‖X‖ ^ 2) / (2 * ‖o‖) - ⟪NormedSpace.normalize o, V - X⟫_ℝ := by
  rw [relativePower, sub_div, mul_div_mul_left _ _ two_ne_zero, div_eq_inv_mul ⟪o, V - X⟫_ℝ,
    NormedSpace.normalize, real_inner_smul_left]

theorem tendsto_relativePower_div_two_norm (hn : Tendsto (fun n => ‖o n‖) atTop atTop)
    (hd : Tendsto (NormedSpace.normalize ∘ o) atTop (𝓝 d))
    (hx : Tendsto x atTop (𝓝 X)) (hv : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n => relativePower (o n) (x n) (v n) / (2 * ‖o n‖)) atTop
      (𝓝 (-⟪d, V - X⟫_ℝ)) := by
  simp_rw [relativePower_div_two_norm]
  rw [← zero_sub]
  exact (((hv.norm.pow 2).sub (hx.norm.pow 2)).div_atTop (hn.const_mul_atTop two_pos)).sub
    (hd.inner (hv.sub hx))

end Limits

variable {X Y : Pt}

theorem exists_disk_of_relativePower {K : Set Pt} {c : Pt} (hne : X ≠ Y)
    (hK : ∀ V ∈ K, 0 ≤ relativePower c X V) (hY : relativePower c X Y = 0) :
    ∃ O : Disk, O.center = c ∧ X ∈ O.circle ∧ Y ∈ O.circle ∧ Disjoint K O.openDisk := by
  have heq : dist Y c = dist X c := by
    rwa [relativePower_eq_dist_sq_sub, sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg] at hY
  have hpos : 0 < dist X c := by
    refine dist_pos.mpr fun h => hne (h.trans ?_)
    exact (dist_eq_zero.mp (heq.trans (dist_eq_zero.mpr h))).symm
  let O : Disk := ⟨c, dist X c, hpos⟩
  have hX : X ∈ O.circle := (O.mem_circle X).mpr rfl
  refine ⟨O, rfl, hX, (O.mem_circle Y).mpr heq, Set.disjoint_left.mpr ?_⟩
  intro V hV hi
  have hneg := (O.power_neg_iff V).mpr hi
  rw [← relativePower_eq_power hX] at hneg
  exact (hK V hV).not_gt hneg

theorem MeshData.openSegment_subset_of_empty_disk (D : MeshData) {O : Disk}
    (hX : X ∈ D.K) (hY : Y ∈ D.K) (hne : X ≠ Y)
    (hx : X ∈ O.circle) (hy : Y ∈ O.circle) (he : Disjoint D.K O.openDisk) :
    openSegment ℝ X Y ⊆ frameBox \ D.K := by
  have hi : openSegment ℝ X Y ⊆ O.openDisk :=
    openSegment_subset_ball_of_ne (sphere_subset_closedBall hx) (sphere_subset_closedBall hy) hne
  exact fun _ hp => ⟨convex_frameBox.openSegment_subset (D.in_box hX) (D.in_box hY) hp,
    fun hk => Set.disjoint_left.mp he hk (hi hp)⟩

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) {m : ℕ → ℕ}

theorem mem_K_of_tendsto {u : ∀ n, M.sites (m n)}
    (hu : Tendsto (fun n => (u n).val) atTop (𝓝 X)) : X ∈ D.K :=
  D.compact.isClosed.mem_of_tendsto hu
    (Eventually.of_forall fun n => M.subset_K _ (u n).property)

theorem limit_contact (hm : Tendsto m atTop atTop) {y : ℕ → Pt}
    (hy : Tendsto y atTop (𝓝 Y)) {f : ℕ → Pt → ℝ} {g : Pt → ℝ}
    (hf : ∀ n, (∀ V ∈ M.sites (m n), 0 ≤ f n V) ∧ f n (y n) = 0)
    (hlim : ∀ {v : ℕ → Pt} {V : Pt}, Tendsto v atTop (𝓝 V) →
      Tendsto (fun n => f n (v n)) atTop (𝓝 (g V))) :
    (∀ V ∈ D.K, 0 ≤ g V) ∧ g Y = 0 := by
  constructor
  · intro V hV
    obtain ⟨v, hv, ht⟩ := M.exists_approximants hV
    exact ge_of_tendsto' (hlim (ht.comp hm)) fun n => (hf n).1 _ (hv (m n))
  · exact tendsto_nhds_unique_of_forall (hlim hy) tendsto_const_nhds fun n => (hf n).2

theorem edge_limit (A : ∀ i, DelaunayTriangulation (M.sites i)) (hm : Tendsto m atTop atTop)
    {u v : ∀ n, M.sites (m n)} (he : ∀ n, (A (m n)).graph.Adj (u n) (v n))
    (hu : Tendsto (fun n => (u n).val) atTop (𝓝 X))
    (hv : Tendsto (fun n => (v n).val) atTop (𝓝 Y)) (hne : X ≠ Y) :
    X ∈ D.K ∧ Y ∈ D.K ∧
      ((∃ O : Disk, X ∈ O.circle ∧ Y ∈ O.circle ∧ Disjoint D.K O.openDisk) ∨
        ∃ d : Pt, ‖d‖ = 1 ∧ ⟪d, Y⟫_ℝ = ⟪d, X⟫_ℝ ∧ ∀ V ∈ D.K, ⟪d, V⟫_ℝ ≤ ⟪d, X⟫_ℝ) := by
  refine ⟨M.mem_K_of_tendsto hu, M.mem_K_of_tendsto hv, ?_⟩
  choose o ho using fun n => adj_relativePower (A (m n)) (he n)
  obtain ⟨k, hk, hcenter⟩ := exists_center_subseq o
  have hm' := hm.comp hk.tendsto_atTop
  have hx := hu.comp hk.tendsto_atTop
  have hy := hv.comp hk.tendsto_atTop
  rcases hcenter with ⟨c, hc⟩ | ⟨d, hd, hn, hdir⟩
  · obtain ⟨hK, hY⟩ := M.limit_contact hm' hy
      (f := fun n => relativePower (o (k n)) (u (k n)).val) (g := relativePower c X)
      (fun n => ho (k n)) (fun ht => tendsto_relativePower hc hx ht)
    obtain ⟨O, _, hO⟩ := exists_disk_of_relativePower hne hK hY
    exact .inl ⟨O, hO⟩
  · let f (n : ℕ) (V : Pt) := relativePower (o (k n)) (u (k n)).val V / (2 * ‖o (k n)‖)
    have hf (n) : (∀ V ∈ M.sites (m (k n)), 0 ≤ f n V) ∧ f n (v (k n)).val = 0 := by
      refine ⟨fun V hV => div_nonneg ((ho (k n)).1 V hV) (mul_nonneg zero_le_two (norm_nonneg _)),
        ?_⟩
      simp only [f, (ho (k n)).2, zero_div]
    obtain ⟨hK, hY⟩ := M.limit_contact hm' hy (f := f) (g := fun V => -⟪d, V - X⟫_ℝ) hf
      (fun ht => tendsto_relativePower_div_two_norm hn hdir hx ht)
    simp only [inner_sub_right, neg_nonneg, neg_eq_zero, sub_nonpos, sub_eq_zero] at hK hY
    exact .inr ⟨d, hd, hY, hK⟩

end FiniteMesh

end DelaunayChains.MeshLimit
