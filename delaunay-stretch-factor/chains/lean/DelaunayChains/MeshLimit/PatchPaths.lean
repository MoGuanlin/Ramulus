module

public import DelaunayChains.MeshLimit.GridAgreement
public import DelaunayChains.MeshLimit.PathLimit
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set Filter AffineMap
open scoped Topology

variable {Fe : Pt → ℝ} {r s : ℝ}

namespace OrientedSquare

structure DirectionalBounds (B : OrientedSquare) (Fe : Pt → ℝ) : Prop where
  differentiable : ∀ z ∈ closure B.region, DifferentiableAt ℝ Fe z
  bound : ∀ z ∈ closure B.region, ∀ w ∈ B.gridDirections,
    ‖fderiv ℝ Fe z (NormedSpace.normalize w)‖ < 1

namespace DirectionalBounds

variable {B : OrientedSquare} (H : B.DirectionalBounds Fe)

include H

theorem norm_fderiv_smul_le {z w : Pt} (hz : z ∈ closure B.region)
    (hw : w ∈ B.gridDirections) (c : ℝ) :
    ‖fderiv ℝ Fe z (c • w)‖ ≤ ‖c • w‖ := by
  rw [map_smul, norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    ‖fderiv ℝ Fe z w‖ = ‖fderiv ℝ Fe z (‖w‖ • NormedSpace.normalize w)‖ := by
      rw [NormedSpace.norm_smul_normalize]
    _ ≤ ‖w‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg w)]
      exact mul_le_of_le_one_right (norm_nonneg _) (H.bound z hz w hw).le

theorem lipschitzOn_segment {a b w : Pt} {c : ℝ}
    (hs : segment ℝ a b ⊆ closure B.region) (hw : w ∈ B.gridDirections)
    (hd : b - a = c • w) : LipschitzOnWith 1 Fe (segment ℝ a b) := by
  let g := (lineMap a b : ℝ →ᵃ[ℝ] Pt)
  have hg : MapsTo g (Icc 0 1) (closure B.region) :=
    fun _ ht => hs (lineMap_mem_segment ℝ a b ht)
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (Fe ∘ g) (fderiv ℝ Fe (g t) (b - a)) (Icc 0 1) t :=
    (H.differentiable _ (hg ht)).hasFDerivAt.comp_hasDerivWithinAt t hasDerivWithinAt_lineMap
  have hle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ Fe (g t) (b - a)‖ ≤ ‖b - a‖ := by
    rw [hd]
    exact H.norm_fderiv_smul_le (hg ht) hw c
  rw [segment_eq_image_lineMap]
  refine LipschitzOnWith.mk_one ?_
  rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
  rw [dist_eq_norm, dist_lineMap_lineMap, dist_eq_norm, dist_comm a b, dist_eq_norm, mul_comm]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hle hu ht

end DirectionalBounds

end OrientedSquare

variable {D : MeshData} {M : FiniteMesh D} {C : ChordDisks D} {i n : ℕ} {U : Set Pt}

theorem FiniteMesh.GridAgreement.lipschitzOn_edge (A : M.GridAgreement C i n U)
    (H : (D.square i).DirectionalBounds Fe) {u v : M.sites n}
    (he : (M.triangulation C n).graph.Adj u v)
    (hmeet : (U ∩ segment ℝ u.val v.val).Nonempty) :
    LipschitzOnWith 1 Fe (segment ℝ u.val v.val) := by
  obtain ⟨hs, w, hw, hor⟩ := A.edges he hmeet
  have hc : segment ℝ u.val v.val ⊆ closure (D.square i).region :=
    fun _ hx => subset_closure (hs hx).1
  rcases hor with h | h
  · exact H.lipschitzOn_segment hc hw h
  · apply H.lipschitzOn_segment (c := -meshStep n) hc hw
    rw [neg_smul, ← h, neg_sub]

section Walk

variable {S : Finset Pt} {G : SimpleGraph S} {u v : S}
  (hedge : ∀ ⦃a b : S⦄, G.Adj a b → (U ∩ segment ℝ a.val b.val).Nonempty →
    LipschitzOnWith 1 Fe (segment ℝ a.val b.val))

include hedge

theorem walkPoint_label_dist_le (p : G.Walk u v) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hU : MapsTo (walkPoint p) (Icc r s) U) :
    dist (Fe (walkPoint p r)) (Fe (walkPoint p s)) ≤ s - r := by
  induction p generalizing r s with
  | nil =>
    rw [walkPoint, walkPoint, dist_self]
    exact sub_nonneg.mpr hrs
  | @cons a b c e q ih =>
    have first (t : ℝ) (hrt : r ≤ t) (ht : t ≤ dist a b) :
        dist (Fe (walkPoint (.cons e q) r)) (Fe (walkPoint (.cons e q) t)) ≤ t - r := by
      have mem (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ dist a b) :
          walkPoint (.cons e q) x ∈ segment ℝ a.val b.val := by
        rw [walkPoint_first e q hx']
        exact lineMap_mem_segment ℝ _ _ ⟨div_nonneg hx dist_nonneg,
          (div_le_one (dist_pos.mpr e.ne)).mpr hx'⟩
      have h₁ := mem r hr (hrt.trans ht)
      have h₂ := mem t (hr.trans hrt) ht
      have L := hedge e ⟨_, hU (left_mem_Icc.mpr hrs), h₁⟩
      have hlabel := L.dist_le_mul _ h₁ _ h₂
      have hspeed := (walkPoint_speed (.cons e q)).dist_le_mul r t
      simp only [NNReal.coe_one, one_mul] at hlabel hspeed
      exact (hlabel.trans hspeed).trans_eq (by
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrt)])
    have rest (t : ℝ) (hrt : r ≤ t) (ht : dist a b ≤ t) (hts : t ≤ s) :
        dist (Fe (walkPoint (.cons e q) t)) (Fe (walkPoint (.cons e q) s)) ≤ s - t := by
      have hq : MapsTo (walkPoint q) (Icc (t - dist a b) (s - dist a b)) U := by
        intro x hx
        have htx := sub_le_iff_le_add.mp hx.1
        have hx' := hU (show x + dist a b ∈ Icc r s from
          ⟨hrt.trans htx, le_sub_iff_add_le.mp hx.2⟩)
        rwa [walkPoint_rest e q (ht.trans htx), add_sub_cancel_right] at hx'
      rw [walkPoint_rest e q ht, walkPoint_rest e q (ht.trans hts)]
      simpa only [sub_sub_sub_cancel_right] using
        ih (sub_nonneg.mpr ht) (sub_le_sub hts le_rfl) hq
    rcases le_total s (dist a b) with hs | hs
    · exact first s hrs hs
    rcases le_total (dist a b) r with hr' | hr'
    · exact rest r le_rfl hr' hrs
    refine (dist_triangle _ (Fe (walkPoint (.cons e q) (dist a b))) _).trans ?_
    exact (add_le_add (first _ hr' le_rfl) (rest _ hr' le_rfl hs)).trans_eq
      ((add_comm _ _).trans (sub_add_sub_cancel _ _ _))

theorem walkPoint_label_lipschitzOn (p : G.Walk u v) (htime : Icc r s ⊆ Ici 0)
    (hU : MapsTo (walkPoint p) (Icc r s) U) :
    LipschitzOnWith 1 (Fe ∘ walkPoint p) (Icc r s) := by
  have ordered (t) (ht : t ∈ Icc r s) (w) (hw : w ∈ Icc r s) (htw : t ≤ w) :
      dist (Fe (walkPoint p t)) (Fe (walkPoint p w)) ≤ dist t w := by
    rw [dist_comm t, Real.dist_eq w t, abs_of_nonneg (sub_nonneg.mpr htw)]
    exact walkPoint_label_dist_le hedge p (htime ht) htw
      (hU.mono_left (Icc_subset_Icc ht.1 hw.2))
  refine LipschitzOnWith.mk_one fun t ht w hw => ?_
  rcases le_total t w with h | h
  · exact ordered t ht w hw h
  · rw [dist_comm, dist_comm t]
    exact ordered w hw t ht h

end Walk

theorem MeshData.patch_subset_K (D : MeshData) (i : ℕ) : D.patch i ⊆ D.K :=
  fun _ hp => (D.inside i hp.1).1

namespace FiniteMesh

variable (M : FiniteMesh D) (C : ChordDisks D)
  {Q : Set Pt} {x y : Pt} {T : ℝ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
  {u v : ∀ n, M.sites (m n)}
  (p : ∀ n, (M.triangulation C (m n)).graph.Walk (u n) (v n))
  (P : PathLimit Q x y T (fun n => walkCost dist (p n)) (fun n => walkPoint (p n)))
  (H : (D.square i).DirectionalBounds Fe)

include hm H

theorem eventually_walk_in_patch (htime : Icc r s ⊆ Icc 0 P.a)
    (hpatch : MapsTo P.γ (Icc r s) (D.patch i)) :
    ∀ᶠ n in atTop, MapsTo (walkPoint (p (P.index n))) (Icc r s) (D.patch i) ∧
      LipschitzOnWith 1 (Fe ∘ walkPoint (p (P.index n))) (Icc r s) := by
  have ht := htime.trans (Icc_subset_Icc le_rfl P.time_mem.2)
  have hc := isCompact_Icc.image_of_continuousOn (P.speed.continuousOn.mono ht)
  obtain ⟨ε, hε, hsub, hgrid⟩ := M.eventually_gridAgreement C hc hpatch.image_subset
  filter_upwards [(hm.comp P.strictMono.tendsto_atTop).eventually hgrid,
    Metric.tendstoUniformlyOn_iff.mp P.uniform ε hε] with n hn hnear
  have hU : MapsTo (walkPoint (p (P.index n))) (Icc r s)
      (Metric.thickening ε (P.γ '' Icc r s)) := by
    intro t h
    exact Metric.mem_thickening_iff.mpr ⟨P.γ t, mem_image_of_mem _ h,
      (dist_comm _ _).trans_lt (hnear t (ht h))⟩
  exact ⟨hU.mono_right hsub, walkPoint_label_lipschitzOn
    (fun _ _ => hn.lipschitzOn_edge H) _ (fun _ h => (ht h).1) hU⟩

theorem lipschitzOn_patch (hFe : ContinuousOn Fe D.K) (htime : Icc r s ⊆ Icc 0 P.a)
    (hpatch : MapsTo P.γ (Icc r s) (D.patch i)) :
    LipschitzOnWith 1 (Fe ∘ P.γ) (Icc r s) := by
  have hev := M.eventually_walk_in_patch C hm p P H htime hpatch
  have lim (t : ℝ) (ht : t ∈ Icc r s) :
      Tendsto (fun n => Fe (walkPoint (p (P.index n)) t)) atTop (𝓝 (Fe (P.γ t))) := by
    have ht' : t ∈ Icc 0 T := Icc_subset_Icc le_rfl P.time_mem.2 (htime ht)
    apply (hFe _ (D.patch_subset_K i (hpatch ht))).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨P.uniform.tendsto_at ht',
      hev.mono fun _ hn => D.patch_subset_K i (hn.1 ht)⟩
  exact LipschitzOnWith.of_dist_le_mul fun a ha b hb =>
    le_of_tendsto ((lim a ha).dist (lim b hb)) (hev.mono fun _ hn => hn.2.dist_le_mul a ha b hb)

end FiniteMesh

end DelaunayChains.MeshLimit
