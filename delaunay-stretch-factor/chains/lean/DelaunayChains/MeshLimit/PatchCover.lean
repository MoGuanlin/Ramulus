module

public import DelaunayChains.MeshLimit.PatchPaths
public import DelaunayChains.MeshLimit.PathInterpolation

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Set Filter
open scoped NNReal

variable {Fe : Pt → ℝ}

namespace OrientedSquare

variable (B : OrientedSquare)

def side (j : Fin 2 × Bool) : Set Pt :=
  {p ∈ closure B.region | B.placement.symm p j.1 = if j.2 then B.halfWidth else -B.halfWidth}

private theorem continuous_coord (k : Fin 2) : Continuous (fun p => B.placement.symm p k) :=
  (PiLp.continuous_apply 2 _ k).comp B.placement.symm.continuous

theorem isClosed_side (j : Fin 2 × Bool) : IsClosed (B.side j) :=
  isClosed_closure.inter (isClosed_eq (B.continuous_coord j.1) continuous_const)

theorem convex_region : Convex ℝ B.region := by
  have h (k : Fin 2) : Convex ℝ {p : Pt | |B.placement.symm p k| < B.halfWidth} := by
    simp only [abs_lt]
    exact ((convex_Ioo (-B.halfWidth) B.halfWidth).linear_preimage
      (EuclideanSpace.projₗ (𝕜 := ℝ) k)).affine_preimage B.placement.symm.toAffineEquiv.toAffineMap
  exact (h 0).inter (h 1)

private theorem coord_lt {p : Pt} (hp : p ∈ B.region) (k : Fin 2) :
    |B.placement.symm p k| < B.halfWidth := by
  fin_cases k
  · exact hp.1
  · exact hp.2

theorem mem_frontier_iff {p : Pt} : p ∈ frontier B.region ↔ ∃ j, p ∈ B.side j := by
  rw [B.isOpen_region.frontier_eq]
  constructor
  · rintro ⟨hp, hout⟩
    have hle (k : Fin 2) : |B.placement.symm p k| ≤ B.halfWidth :=
      closure_minimal (fun _ hz => (B.coord_lt hz k).le)
        (isClosed_le (B.continuous_coord k).abs continuous_const) hp
    have hex : ∃ k : Fin 2, |B.placement.symm p k| = B.halfWidth := by
      by_contra! h
      exact hout ⟨lt_of_le_of_ne (hle 0) (h 0), lt_of_le_of_ne (hle 1) (h 1)⟩
    obtain ⟨k, hk⟩ := hex
    rcases eq_or_eq_neg_of_abs_eq hk with he | he
    · exact ⟨(k, true), hp, he⟩
    · exact ⟨(k, false), hp, he⟩
  · rintro ⟨⟨k, b⟩, hp, he⟩
    refine ⟨hp, fun hin => ?_⟩
    have h := B.coord_lt hin k
    cases b <;> simp [show B.placement.symm p k = _ from he, abs_of_pos B.positive] at h

theorem side_direction {j : Fin 2 × Bool} {p q : Pt} (hp : p ∈ B.side j) (hq : q ∈ B.side j) :
    ∃ w ∈ B.gridDirections, ∃ c : ℝ, q - p = c • w := by
  have he := hq.2.trans hp.2.symm
  have hd : q - p = B.placement.linearIsometryEquiv
      (B.placement.symm q - B.placement.symm p) := by
    rw [← vsub_eq_sub, ← vsub_eq_sub, B.placement.map_vsub,
      B.placement.apply_symm_apply, B.placement.apply_symm_apply]
  rw [hd]
  generalize j.1 = k at he
  fin_cases k
  · refine ⟨B.placement.linearIsometryEquiv !₂[0, 1], by simp [gridDirections],
      B.placement.symm q 1 - B.placement.symm p 1, ?_⟩
    rw [← LinearIsometryEquiv.map_smul]
    congr 1
    ext i
    fin_cases i <;> simp
    exact sub_eq_zero.mpr he
  · refine ⟨B.placement.linearIsometryEquiv !₂[1, 0], by simp [gridDirections],
      B.placement.symm q 0 - B.placement.symm p 0, ?_⟩
    rw [← LinearIsometryEquiv.map_smul]
    congr 1
    ext i
    fin_cases i <;> simp
    exact sub_eq_zero.mpr he

theorem DirectionalBounds.lipschitzOn_side {B : OrientedSquare} (H : B.DirectionalBounds Fe)
    (j : Fin 2 × Bool) : LipschitzOnWith 1 Fe (B.side j) := by
  intro p hp q hq
  obtain ⟨w, hw, c, hd⟩ := B.side_direction hp hq
  have hs := B.convex_region.closure.segment_subset hp.1 hq.1
  exact H.lipschitzOn_segment hs hw hd (left_mem_segment ..) (right_mem_segment ..)

end OrientedSquare

variable {Q U : Set Pt} {x y : Pt} {T : ℝ}

namespace PathLimit

variable {ℓ : ℕ → ℝ} {f : ℕ → ℝ → Pt} (P : PathLimit Q x y T ℓ f)

theorem interval_cover (hU : IsOpen U) :
    ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ P.visitTimes U = ⋃₀ 𝒰 ∧
      ∀ I ∈ 𝒰, (∃ r s, I = Icc r s) ∧ I ⊆ P.visitTimes U := by
  let J (q : ℚ × ℚ) := Icc (q.1 : ℝ) (q.2 : ℝ) ∩ Icc 0 P.a
  let good := {q | J q ⊆ P.visitTimes U}
  refine ⟨_, (to_countable good).image J, ?_, ?_⟩
  · apply Subset.antisymm
    · intro t ht
      have hc := P.speed.continuousOn.mono (Icc_subset_Icc le_rfl P.time_mem.2)
      obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        ((hc t ht.1).preimage_mem_nhdsWithin (hU.mem_nhds ht.2))
      obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
      obtain ⟨r, har, hrt⟩ := exists_rat_btwn ha
      obtain ⟨s, hts, hsb⟩ := exists_rat_btwn hb
      have hg : (r, s) ∈ good := fun _ hu =>
        ⟨hu.2, hsub ⟨hab (Icc_subset_Ioo har hsb hu.1), hu.2⟩⟩
      exact mem_sUnion.mpr ⟨_, mem_image_of_mem J hg, ⟨hrt.le, hts.le⟩, ht.1⟩
    · apply sUnion_subset
      rintro _ ⟨q, hq, rfl⟩
      exact hq
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨_, _, Icc_inter_Icc⟩, hq⟩

theorem lipschitzOn_visitTimes {c : ℝ≥0} (h : LipschitzOnWith c Fe U) :
    LipschitzOnWith c (Fe ∘ P.γ) (P.visitTimes U) := by
  have hs : LipschitzOnWith 1 P.γ (P.visitTimes U) :=
    P.speed.mono (inter_subset_left.trans (Icc_subset_Icc le_rfl P.time_mem.2))
  simpa only [mul_one] using h.comp hs (fun _ ht => ht.2)

theorem frontier_cover {B : OrientedSquare} (H : B.DirectionalBounds Fe) :
    ∃ 𝒰 : Set (Set ℝ), 𝒰.Finite ∧ P.visitTimes (frontier B.region) = ⋃₀ 𝒰 ∧
      ∀ I ∈ 𝒰, LipschitzOnWith 1 (Fe ∘ P.γ) I := by
  refine ⟨_, finite_range (fun j => P.visitTimes (B.side j)), ?_, ?_⟩
  · rw [sUnion_range]
    ext t
    simp only [visitTimes, mem_inter_iff, mem_preimage, B.mem_frontier_iff, mem_iUnion,
      exists_and_left]
  · rintro _ ⟨j, rfl⟩
    exact P.lipschitzOn_visitTimes (H.lipschitzOn_side j)

theorem lipschitzOn_axis_frame (haxis : ∀ z ∈ axialRays, Fe z = 0)
    (hframe : ∀ z ∈ frame, Fe z = 0) :
    LipschitzOnWith 0 (Fe ∘ P.γ) (P.visitTimes (axialRays ∪ frame)) := by
  have hz : ∀ z ∈ axialRays ∪ frame, Fe z = 0 :=
    fun z h => h.elim (haxis z) (hframe z)
  exact P.lipschitzOn_visitTimes ((LipschitzOnWith.zero_iff Fe).mpr
    fun z h w h' => (hz z h).trans (hz w h').symm)

end PathLimit

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D)
  {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {u v : ∀ n, M.sites (m n)}
  (p : ∀ n, (M.triangulation C (m n)).graph.Walk (u n) (v n))
  (P : PathLimit Q x y T (fun n => walkCost dist (p n)) (fun n => walkPoint (p n)))

include hm

theorem patch_cover {i : ℕ} (H : (D.square i).DirectionalBounds Fe)
    (hFe : ContinuousOn Fe D.K) :
    ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ P.visitTimes (D.patch i) = ⋃₀ 𝒰 ∧
      ∀ I ∈ 𝒰, LipschitzOnWith 1 (Fe ∘ P.γ) I := by
  obtain ⟨𝒰, hc, hcov, hI⟩ := P.interval_cover (D.open_patch i)
  refine ⟨𝒰, hc, hcov, fun I hi => ?_⟩
  obtain ⟨⟨r, s, rfl⟩, hsub⟩ := hI I hi
  exact M.lipschitzOn_patch C hm p P H hFe (fun _ ht => (hsub ht).1)
    (fun _ ht => (hsub ht).2)

theorem off_sigma_cover (H : ∀ i, (D.square i).DirectionalBounds Fe)
    (hFe : ContinuousOn Fe D.K) (haxis : ∀ z ∈ axialRays, Fe z = 0)
    (hframe : ∀ z ∈ frame, Fe z = 0) :
    ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ P.visitTimes (D.K \ D.sigma) ⊆ ⋃₀ 𝒰 ∧
      ∀ I ∈ 𝒰, LipschitzOnWith 1 (Fe ∘ P.γ) I := by
  choose 𝒰 hc hcov hlip using fun i => M.patch_cover C hm p P (H i) hFe
  choose 𝒱 hf hside htang using fun i => P.frontier_cover (H i)
  have hcount := (countable_iUnion hc).union (countable_iUnion fun i => (hf i).countable)
  refine ⟨_, hcount.insert (P.visitTimes (axialRays ∪ frame)), ?_, ?_⟩
  · simp only [sUnion_insert, sUnion_union, sUnion_iUnion, ← hcov, ← hside]
    rintro t ⟨ht, hk, hs⟩
    by_cases h : P.γ t ∈ axialRays ∪ frame
    · exact .inl ⟨ht, h⟩
    have hout : P.γ t ∉ D.sigma ∪ frame ∪ axialRays := by
      rintro ((hσ | hb) | ha)
      · exact hs hσ
      · exact h (.inr hb)
      · exact h (.inl ha)
    obtain ⟨i, _, hp | hb⟩ := D.priority_cover ⟨hk, hout⟩
    · exact .inr (.inl (mem_iUnion.mpr ⟨i, ht, hp⟩))
    · exact .inr (.inr (mem_iUnion.mpr ⟨i, ht, hb⟩))
  · rintro I (rfl | hI | hI)
    · exact (P.lipschitzOn_axis_frame haxis hframe).weaken zero_le_one
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hI
      exact hlip i I hi
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hI
      exact htang i I hi

end FiniteMesh

end DelaunayChains.MeshLimit
