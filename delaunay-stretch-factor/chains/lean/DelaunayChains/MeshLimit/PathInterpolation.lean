module

public import DelaunayChains.MeshLimit.CountableCover
public import DelaunayChains.MeshLimit.PathEdges
import Mathlib.Topology.MetricSpace.Pseudo.Real

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set Filter AffineMap
open scoped NNReal

variable {r s t u : ℝ}

namespace TimeGap

variable {E : Set ℝ}

theorem countable_pairs (E : Set ℝ) : {p : ℝ × ℝ | TimeGap E p.1 p.2}.Countable := by
  let A := {p : ℝ × ℝ | TimeGap E p.1 p.2}
  have inside (p : A) : ∃ q : ℚ, (q : ℝ) ∈ Ioo p.val.1 p.val.2 :=
    exists_rat_btwn (TimeGap.lt p.property)
  choose q hq using inside
  have inj : Function.Injective q := by
    intro p p' he
    have hp := hq p
    rw [he] at hp
    obtain ⟨hr, hs⟩ := TimeGap.unique p.property p'.property hp (hq p')
    exact Subtype.ext (Prod.ext hr hs)
  exact inj.countable

theorem intervening_endpoint (h : TimeGap E r s) (hu : u ∈ Ioo r s) (ht : t ∈ E) :
    ∃ w ∈ E, w ∈ Icc r s ∧ w ∈ uIcc u t := by
  rcases le_total t u with htu | hut
  · exact ⟨r, h.left_mem, left_mem_Icc.mpr h.lt.le,
      mem_uIcc_of_ge ((h.isGreatest_left hu).2 ⟨ht, htu⟩) hu.1.le⟩
  · exact ⟨s, h.right_mem, right_mem_Icc.mpr h.lt.le,
      mem_uIcc_of_le hu.2.le ((h.isLeast_right hu).2 ⟨ht, hut⟩)⟩

theorem continuousOn_of_gaps {I : Set ℝ} {φ : ℝ → ℝ} (hc : ContinuousOn φ E)
    (hcover : ∀ ⦃t⦄, t ∈ I → t ∉ E → ∃ r s, TimeGap E r s ∧ t ∈ Ioo r s)
    (hlip : ∀ ⦃r s⦄, TimeGap E r s → LipschitzOnWith 1 φ (Icc r s)) :
    ContinuousOn φ I := by
  intro t ht
  by_cases hte : t ∈ E
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp (hc t hte) _ (half_pos hε)
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun u hu hdist => ?_⟩
    obtain ⟨hd, hd'⟩ := lt_min_iff.mp hdist
    by_cases hue : u ∈ E
    · exact (hnear hue hd).trans (half_lt_self hε)
    obtain ⟨r, s, h, hi⟩ := hcover hu hue
    obtain ⟨w, hw, hwI, hbetween⟩ := h.intervening_endpoint hi hte
    have h₁ : dist (φ u) (φ w) ≤ dist u w := by
      simpa only [NNReal.coe_one, one_mul] using
        (hlip h).dist_le_mul u (Ioo_subset_Icc_self hi) w hwI
    have h₂ := hnear hw ((Real.dist_right_le_of_mem_uIcc hbetween).trans_lt hd)
    calc
      dist (φ u) (φ t) ≤ dist (φ u) (φ w) + dist (φ w) (φ t) := dist_triangle ..
      _ < ε / 2 + ε / 2 :=
        add_lt_add ((h₁.trans (Real.dist_left_le_of_mem_uIcc hbetween)).trans_lt hd') h₂
      _ = ε := add_halves ε
  · obtain ⟨r, s, h, hi⟩ := hcover ht hte
    exact ((hlip h).continuousOn.continuousAt (Icc_mem_nhds hi.1 hi.2)).continuousWithinAt

end TimeGap

variable {Q K : Set Pt} {x y : Pt} {T : ℝ}

namespace PathLimit

variable {ℓ : ℕ → ℝ} {f : ℕ → ℝ → Pt} (P : PathLimit Q x y T ℓ f)

def label (K : Set Pt) (Fe : Pt → ℝ) (t : ℝ) : ℝ :=
  open Classical in
  if h : ∃ p : ℝ × ℝ, TimeGap (P.visitTimes K) p.1 p.2 ∧ t ∈ Ioo p.1 p.2 then
    let p := h.choose
    lineMap (Fe (P.γ p.1)) (Fe (P.γ p.2)) ((t - p.1) / (p.2 - p.1))
  else Fe (P.γ t)

variable (Fe : Pt → ℝ)

theorem label_eq (ht : t ∈ P.visitTimes K) : P.label K Fe t = Fe (P.γ t) := by
  rw [label, dite_eq_right]
  rintro ⟨p, h, hi⟩
  exact h.outside hi ht

theorem label_start (hx : x ∈ K) : P.label K Fe 0 = Fe x := by
  have ht : 0 ∈ P.visitTimes K :=
    ⟨left_mem_Icc.mpr P.time_mem.1, by rwa [mem_preimage, P.start]⟩
  rw [P.label_eq Fe ht, P.start]

theorem label_finish (hy : y ∈ K) : P.label K Fe P.a = Fe y := by
  have ht : P.a ∈ P.visitTimes K :=
    ⟨right_mem_Icc.mpr P.time_mem.1, by rwa [mem_preimage, P.finish]⟩
  rw [P.label_eq Fe ht, P.finish]

theorem label_eq_lineMap (h : TimeGap (P.visitTimes K) r s) (ht : t ∈ Icc r s) :
    P.label K Fe t = lineMap (Fe (P.γ r)) (Fe (P.γ s)) ((t - r) / (s - r)) := by
  rcases ht.1.eq_or_lt with he | hr
  · rw [← he, P.label_eq Fe h.left_mem, sub_self, zero_div, lineMap_apply_zero]
  rcases ht.2.eq_or_lt with he | hs
  · rw [he, P.label_eq Fe h.right_mem, div_self (sub_pos.mpr h.lt).ne', lineMap_apply_one]
  have hex : ∃ p : ℝ × ℝ, TimeGap (P.visitTimes K) p.1 p.2 ∧ t ∈ Ioo p.1 p.2 :=
    ⟨(r, s), h, hr, hs⟩
  obtain ⟨h₁, h₂⟩ := hex.choose_spec.1.unique h hex.choose_spec.2 ⟨hr, hs⟩
  rw [label, dite_eq_left hex]
  dsimp only
  rw [h₁, h₂]

theorem continuousOn_label_visitTimes (hFe : ContinuousOn Fe K) :
    ContinuousOn (P.label K Fe) (P.visitTimes K) := by
  have hc : ContinuousOn P.γ (P.visitTimes K) :=
    P.speed.continuousOn.mono (inter_subset_left.trans (Icc_subset_Icc le_rfl P.time_mem.2))
  exact (hFe.comp hc (fun _ ht => ht.2)).congr fun _ ht => P.label_eq Fe ht

end PathLimit

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D)
  {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {u v : ∀ n, M.sites (m n)}
  (p : ∀ n, (M.triangulation C (m n)).graph.Walk (u n) (v n))
  (P : PathLimit Q x y T (fun n => walkCost dist (p n)) (fun n => walkPoint (p n)))
  (hbound : ∀ᶠ n in atTop, walkCost dist (p (P.index n)) ≤ T)
  {G : ChordSweep D} {F Fe : Pt → ℝ} (L : EdgeLabels G F Fe)

include hm hbound L

theorem label_lipschitzOn_gap (h : TimeGap (P.visitTimes D.K) r s) :
    LipschitzOnWith 1 (P.label D.K Fe) (Icc r s) := by
  have hd : dist (Fe (P.γ r)) (Fe (P.γ s)) ≤ s - r :=
    (M.pathGap_traversal C hm p P hbound L h).2
  refine LipschitzOnWith.mk_one fun a ha b hb => ?_
  rw [P.label_eq_lineMap Fe h ha, P.label_eq_lineMap Fe h hb, dist_lineMap_lineMap]
  refine (mul_le_mul_of_nonneg_left hd dist_nonneg).trans ?_
  have hp := sub_pos.mpr h.lt
  rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hp,
    div_mul_cancel₀ _ hp.ne', Real.dist_eq]

private theorem gap_of_notMem_visitTimes (ht : t ∈ Icc 0 P.a) (hout : t ∉ P.visitTimes D.K) :
    ∃ r s, TimeGap (P.visitTimes D.K) r s ∧ t ∈ Ioo r s := by
  obtain ⟨r, s, hi, h, _⟩ := M.exists_pathGap C hm p P hbound L ht (fun hk => hout ⟨ht, hk⟩)
  exact ⟨r, s, h, hi⟩

theorem continuousOn_label (hFe : ContinuousOn Fe D.K) :
    ContinuousOn (P.label D.K Fe) (Icc 0 P.a) :=
  TimeGap.continuousOn_of_gaps (P.continuousOn_label_visitTimes Fe hFe)
    (fun _ => M.gap_of_notMem_visitTimes C hm p P hbound L)
    (fun _ _ => M.label_lipschitzOn_gap C hm p P hbound L)

theorem gap_cover :
    ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ Icc 0 P.a \ P.visitTimes D.K = ⋃₀ 𝒰 ∧
      ∀ I ∈ 𝒰, LipschitzOnWith 1 (P.label D.K Fe) I := by
  refine ⟨_, (TimeGap.countable_pairs (P.visitTimes D.K)).image
    (fun z => Ioo z.1 z.2), ?_, ?_⟩
  · apply Subset.antisymm
    · rintro t ⟨ht, hout⟩
      obtain ⟨r, s, h, hi⟩ := M.gap_of_notMem_visitTimes C hm p P hbound L ht hout
      exact mem_sUnion.mpr ⟨_, ⟨(r, s), h, rfl⟩, hi⟩
    · intro t ht
      obtain ⟨_, ⟨⟨r, s⟩, h, rfl⟩, hi⟩ := mem_sUnion.mp ht
      change TimeGap (P.visitTimes D.K) r s at h
      exact ⟨⟨h.left_mem.1.1.trans hi.1.le, hi.2.le.trans h.right_mem.1.2⟩, h.outside hi⟩
  · rintro _ ⟨⟨r, s⟩, h, rfl⟩
    exact (M.label_lipschitzOn_gap C hm p P hbound L h).mono Ioo_subset_Icc_self

theorem hasLipschitzCovers_of_visitTimes
    (hK : ∀ ξ : ℝ≥0, 0 < ξ → ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧
      P.visitTimes D.K ⊆ ⋃₀ 𝒰 ∧ ∀ I ∈ 𝒰, LipschitzOnWith (1 + ξ) (Fe ∘ P.γ) I) :
    HasLipschitzCovers (P.label D.K Fe) P.a := by
  intro ξ hξ
  obtain ⟨𝒰, hc, hcov, hlip⟩ := hK ξ hξ
  obtain ⟨𝒱, hc', hcov', hlip'⟩ := M.gap_cover C hm p P hbound L
  refine ⟨_, hc'.union (hc.image (fun I => I ∩ P.visitTimes D.K)), ?_, ?_⟩
  · rw [sUnion_union, ← hcov']
    intro t ht
    by_cases hv : t ∈ P.visitTimes D.K
    · obtain ⟨I, hI, hi⟩ := mem_sUnion.mp (hcov hv)
      exact .inr (mem_sUnion.mpr ⟨_, mem_image_of_mem _ hI, hi, hv⟩)
    · exact .inl ⟨ht, hv⟩
  · rintro I (hI | ⟨J, hJ, rfl⟩)
    · exact (hlip' I hI).weaken (le_add_of_nonneg_right hξ.le)
    · intro a ha b hb
      rw [P.label_eq Fe ha.2, P.label_eq Fe hb.2]
      exact hlip J hJ ha.1 hb.1

end FiniteMesh

end DelaunayChains.MeshLimit
