module

public import DelaunayChains.MeshLimit.EdgeLabels
public import DelaunayChains.MeshLimit.PathLimit
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set Filter Metric AffineMap
open scoped Topology

variable {γ : ℝ → Pt} {r s t : ℝ}

structure EdgeTraversal (γ : ℝ → Pt) (r s : ℝ) : Prop where
  lt : r < s
  length_eq : dist (γ r) (γ s) = s - r
  straight : ∀ u ∈ Icc r s, γ u = lineMap (γ r) (γ s) ((u - r) / (s - r))

namespace EdgeTraversal

theorem ne (h : EdgeTraversal γ r s) : γ r ≠ γ s :=
  dist_pos.mp (h.length_eq.symm ▸ sub_pos.mpr h.lt)

theorem dist_eq (h : EdgeTraversal γ r s) {u v : ℝ} (hu : u ∈ Icc r s) (hv : v ∈ Icc r s) :
    dist (γ u) (γ v) = dist u v := by
  have hp := sub_pos.mpr h.lt
  rw [h.straight u hu, h.straight v hv, dist_lineMap_lineMap, h.length_eq,
    Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp,
    div_mul_cancel₀ _ hp.ne', Real.dist_eq]

theorem mem_openSegment (h : EdgeTraversal γ r s) (ht : t ∈ Ioo r s) :
    γ t ∈ openSegment ℝ (γ r) (γ s) := by
  rw [h.straight t (Ioo_subset_Icc_self ht)]
  have hp := sub_pos.mpr h.lt
  exact lineMap_mem_openSegment ℝ _ _ ⟨div_pos (sub_pos.mpr ht.1) hp,
    (div_lt_one hp).mpr (sub_lt_sub_right ht.2 r)⟩

theorem of_tendsto {f : ℕ → ℝ → Pt} {R S : ℕ → ℝ}
    (h : ∀ n, EdgeTraversal (f n) (R n) (S n)) (hrs : r < s)
    (hr : Tendsto R atTop (𝓝 r)) (hs : Tendsto S atTop (𝓝 s))
    (hX : Tendsto (fun n => f n (R n)) atTop (𝓝 (γ r)))
    (hY : Tendsto (fun n => f n (S n)) atTop (𝓝 (γ s)))
    (hf : ∀ u ∈ Ioo r s, Tendsto (fun n => f n u) atTop (𝓝 (γ u))) :
    EdgeTraversal γ r s := by
  refine ⟨hrs, tendsto_nhds_unique_of_forall (hX.dist hY) (hs.sub hr)
    (fun n => (h n).length_eq), ?_⟩
  intro u hu
  have hp := (sub_pos.mpr hrs).ne'
  rcases hu.1.eq_or_lt with hru | hru
  · rw [← hru, sub_self, zero_div, lineMap_apply_zero]
  rcases hu.2.eq_or_lt with hus | hus
  · rw [hus, div_self hp, lineMap_apply_one]
  have hc := ((tendsto_const_nhds (x := u)).sub hr).div (hs.sub hr) hp
  refine tendsto_nhds_unique_of_eventuallyEq (hf u ⟨hru, hus⟩) (hX.lineMap hY hc) ?_
  filter_upwards [hr.eventually_le_const hru, hs.eventually_const_le hus] with n hn hn'
  exact (h n).straight u ⟨hn, hn'⟩

end EdgeTraversal

theorem walkPoint_edge_of_clearance {A : Finset Pt} {G : SimpleGraph A} {u v : A}
    (p : G.Walk u v) {K : Set Pt} (hA : (A : Set Pt) ⊆ K)
    (ht : 0 ≤ t) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ infDist (walkPoint p t) K) :
    ∃ r s : ℝ, 0 ≤ r ∧ r ≤ t - δ ∧ t + δ ≤ s ∧ s ≤ walkCost dist p ∧
      EdgeTraversal (walkPoint p) r s ∧
      ∃ a b : A, G.Adj a b ∧ walkPoint p r = a.val ∧ walkPoint p s = b.val := by
  have hbefore : t < walkCost dist p := by
    by_contra! h
    rw [walkPoint_stop p h, infDist_zero_of_mem (hA v.property)] at hd
    exact hδ.not_ge hd
  obtain ⟨a, b, he, r, hr, htr, hend, hline⟩ := walkPoint_edge p ⟨ht, hbefore⟩
  let s := r + dist a b
  have hlen : s - r = dist a b := add_sub_cancel_left _ _
  have hp := dist_pos.mpr he.ne
  have hrs : r < s := lt_add_of_pos_right _ hp
  have ha : walkPoint p r = a.val := by
    rw [hline r (left_mem_Icc.mpr hrs.le), sub_self, zero_div, lineMap_apply_zero]
  have hb : walkPoint p s = b.val := by
    rw [hline s (right_mem_Icc.mpr hrs.le), hlen, div_self hp.ne', lineMap_apply_one]
  have H : EdgeTraversal (walkPoint p) r s := by
    refine ⟨hrs, by rw [ha, hb, hlen]; rfl, fun z hz => ?_⟩
    rw [ha, hb, hlen]
    exact hline z hz
  have ht' : t ∈ Icc r s := ⟨htr.1, htr.2.le⟩
  have away (z : ℝ) (hz : z ∈ Icc r s) (hk : walkPoint p z ∈ K) : δ ≤ dist t z :=
    (hd.trans (infDist_le_dist_of_mem hk)).trans_eq (H.dist_eq ht' hz)
  refine ⟨r, s, hr, ?_, ?_, hend, H, a, b, he, ha, hb⟩
  · have h := away r (left_mem_Icc.mpr hrs.le) (ha.symm ▸ hA a.property)
    rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1), le_sub_comm] at h
  · have h := away s (right_mem_Icc.mpr hrs.le) (hb.symm ▸ hA b.property)
    rwa [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.2), le_sub_iff_add_le'] at h

variable {Q K : Set Pt} {x y : Pt} {T : ℝ}

namespace PathLimit

variable {ℓ : ℕ → ℝ} {f : ℕ → ℝ → Pt}

def visitTimes (P : PathLimit Q x y T ℓ f) (K : Set Pt) : Set ℝ :=
  Icc 0 P.a ∩ P.γ ⁻¹' K

theorem isClosed_visitTimes (P : PathLimit Q x y T ℓ f) (hK : IsClosed K) :
    IsClosed (P.visitTimes K) :=
  (P.speed.continuousOn.mono (Icc_subset_Icc le_rfl P.time_mem.2)).preimage_isClosed_of_isClosed
    isClosed_Icc hK

theorem exists_edge_limit {A : ℕ → Finset Pt} {G : ∀ n, SimpleGraph (A n)}
    {u v : ∀ n, A n} (p : ∀ n, (G n).Walk (u n) (v n))
    (P : PathLimit Q x y T (fun n => walkCost dist (p n)) (fun n => walkPoint (p n)))
    (hK : IsClosed K) (hA : ∀ n, (A n : Set Pt) ⊆ K)
    (hbound : ∀ᶠ n in atTop, walkCost dist (p (P.index n)) ≤ T)
    (ht : t ∈ Icc 0 P.a) (hout : P.γ t ∉ K) :
    ∃ r s : ℝ, 0 ≤ r ∧ t ∈ Ioo r s ∧ s ≤ P.a ∧ EdgeTraversal P.γ r s ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ a b : ∀ n, A (k n),
        (∀ n, (G (k n)).Adj (a n) (b n)) ∧
        Tendsto (fun n => (a n).val) atTop (𝓝 (P.γ r)) ∧
        Tendsto (fun n => (b n).val) atTop (𝓝 (P.γ s)) := by
  have hpos := (hK.notMem_iff_infDist_pos ⟨_, hA 0 (u 0).property⟩).mp hout
  let δ := infDist (P.γ t) K / 2
  have hδ : 0 < δ := half_pos hpos
  have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans P.time_mem.2⟩
  have hdist := ((continuous_infDist_pt K).tendsto _).comp (P.uniform.tendsto_at ht')
  obtain ⟨j, hj, hgood⟩ := extraction_of_frequently_atTop
    ((hdist.eventually_const_le (half_lt_self hpos)).and hbound).frequently
  let i := P.index ∘ j
  choose R S hR0 hRδ hSδ hSℓ hedge a b hadj ha hb using fun n =>
    walkPoint_edge_of_clearance (p (i n)) (hA (i n)) ht.1 hδ (hgood n).1
  have htimes (n) : (R n, S n) ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T := by
    have hST := (hSℓ n).trans (hgood n).2
    exact ⟨⟨hR0 n, (hedge n).lt.le.trans hST⟩, (hR0 n).trans (hedge n).lt.le, hST⟩
  obtain ⟨⟨r, s⟩, ⟨hr, hs⟩, k, hk, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun n => (R n, S n)) htimes
  have hR : Tendsto (R ∘ k) atTop (𝓝 r) := hlim.fst_nhds
  have hS : Tendsto (S ∘ k) atTop (𝓝 s) := hlim.snd_nhds
  have hrt := (le_of_tendsto' hR fun n => hRδ (k n)).trans_lt (sub_lt_self t hδ)
  have hts := (lt_add_of_pos_right t hδ).trans_le (ge_of_tendsto' hS fun n => hSδ (k n))
  have hjk := (hj.comp hk).tendsto_atTop
  have hsa := le_of_tendsto_of_tendsto' hS (P.lengths.comp hjk) fun n => hSℓ (k n)
  have hunif := P.uniform.seq_tendstoUniformlyOn (j ∘ k) hjk
  have hX := hunif.tendsto_comp (P.speed.continuousOn r hr)
    (tendsto_nhdsWithin_iff.mpr ⟨hR, Eventually.of_forall fun n => (htimes (k n)).1⟩)
  have hY := hunif.tendsto_comp (P.speed.continuousOn s hs)
    (tendsto_nhdsWithin_iff.mpr ⟨hS, Eventually.of_forall fun n => (htimes (k n)).2⟩)
  refine ⟨r, s, hr.1, ⟨hrt, hts⟩, hsa, ?_, i ∘ k, P.strictMono.comp (hj.comp hk),
    fun n => a (k n), fun n => b (k n), fun n => hadj (k n),
    hX.congr' (Eventually.of_forall fun n => ha (k n)),
    hY.congr' (Eventually.of_forall fun n => hb (k n))⟩
  exact EdgeTraversal.of_tendsto (f := fun n => walkPoint (p (i (k n))))
    (fun n => hedge (k n)) (hrt.trans hts) hR hS hX hY fun _ hz =>
      hunif.tendsto_at ⟨hr.1.trans hz.1.le, hz.2.le.trans hs.2⟩

end PathLimit

structure TimeGap (E : Set ℝ) (r s : ℝ) : Prop where
  lt : r < s
  left_mem : r ∈ E
  right_mem : s ∈ E
  outside : ∀ ⦃u⦄, u ∈ Ioo r s → u ∉ E

namespace TimeGap

variable {E : Set ℝ}

theorem isGreatest_left (h : TimeGap E r s) (ht : t ∈ Ioo r s) :
    IsGreatest (E ∩ Iic t) r := by
  refine ⟨⟨h.left_mem, ht.1.le⟩, ?_⟩
  rintro u ⟨hu, hut⟩
  exact le_of_not_gt fun hru => h.outside ⟨hru, lt_of_le_of_lt hut ht.2⟩ hu

theorem isLeast_right (h : TimeGap E r s) (ht : t ∈ Ioo r s) :
    IsLeast (E ∩ Ici t) s := by
  refine ⟨⟨h.right_mem, ht.2.le⟩, ?_⟩
  rintro u ⟨hu, htu⟩
  exact le_of_not_gt fun hus => h.outside ⟨lt_of_lt_of_le ht.1 htu, hus⟩ hu

theorem unique {r' s' : ℝ} (h : TimeGap E r s) (h' : TimeGap E r' s')
    (ht : t ∈ Ioo r s) (ht' : t ∈ Ioo r' s') : r = r' ∧ s = s' :=
  ⟨(h.isGreatest_left ht).unique (h'.isGreatest_left ht'),
    (h.isLeast_right ht).unique (h'.isLeast_right ht')⟩

theorem avoids {ℓ : ℕ → ℝ} {f : ℕ → ℝ → Pt} {P : PathLimit Q x y T ℓ f}
    (h : TimeGap (P.visitTimes K) r s) (ht : t ∈ Ioo r s) : P.γ t ∉ K :=
  fun hk => h.outside ht ⟨⟨h.left_mem.1.1.trans ht.1.le, ht.2.le.trans h.right_mem.1.2⟩, hk⟩

end TimeGap

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D)
  {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {u v : ∀ n, M.sites (m n)}
  (p : ∀ n, (M.triangulation C (m n)).graph.Walk (u n) (v n))
  (P : PathLimit Q x y T (fun n => walkCost dist (p n)) (fun n => walkPoint (p n)))
  (hbound : ∀ᶠ n in atTop, walkCost dist (p (P.index n)) ≤ T)
  {G : ChordSweep D} {F Fe : Pt → ℝ} (L : EdgeLabels G F Fe)

include hm hbound L

theorem exists_pathGap (ht : t ∈ Icc 0 P.a) (hout : P.γ t ∉ D.K) :
    ∃ r s : ℝ, t ∈ Ioo r s ∧ TimeGap (P.visitTimes D.K) r s ∧ EdgeTraversal P.γ r s ∧
      |Fe (P.γ r) - Fe (P.γ s)| ≤ s - r := by
  obtain ⟨r, s, h0, hts, hsa, H, k, hk, a, b, he, hX, hY⟩ :=
    P.exists_edge_limit p D.compact.isClosed (fun n => M.subset_K (m n)) hbound ht hout
  have hmk := hm.comp hk.tendsto_atTop
  have hseg := M.edge_limit_openSegment C hmk he hX hY H.ne (H.mem_openSegment hts) hout
  have hle := M.edge_limit_label_le C hmk he hX hY L H.ne
  refine ⟨r, s, hts, ⟨H.lt, ⟨⟨h0, H.lt.le.trans hsa⟩, M.mem_K_of_tendsto hX⟩,
    ⟨⟨h0.trans H.lt.le, hsa⟩, M.mem_K_of_tendsto hY⟩, ?_⟩, H, hle.trans_eq H.length_eq⟩
  exact fun _ hz hv => (hseg (H.mem_openSegment hz)).2 hv.2

theorem pathGap_traversal (h : TimeGap (P.visitTimes D.K) r s) :
    EdgeTraversal P.γ r s ∧ |Fe (P.γ r) - Fe (P.γ s)| ≤ s - r := by
  obtain ⟨z, hrz, hzs⟩ := exists_between h.lt
  have hz : z ∈ Icc 0 P.a := ⟨h.left_mem.1.1.trans hrz.le, hzs.le.trans h.right_mem.1.2⟩
  obtain ⟨r', s', hz', h', H⟩ := M.exists_pathGap C hm p P hbound L hz (h.avoids ⟨hrz, hzs⟩)
  obtain ⟨rfl, rfl⟩ := h.unique h' ⟨hrz, hzs⟩ hz'
  exact H

end FiniteMesh

end DelaunayChains.MeshLimit
