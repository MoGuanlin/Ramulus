module

public import DelaunayChains.MeshLimit.PatchCover
public import DelaunayChains.MeshLimit.RegularArcs

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set Filter
open scoped NNReal

variable {S Q : Set Pt} {F Fe : Pt → ℝ} {ξ : ℝ≥0}

structure SigmaPieces (S : Set Pt) (F : Pt → ℝ) where
  arcs : Set RegularArc
  exceptional : Set Pt
  countable_arcs : arcs.Countable
  countable_exceptional : exceptional.Countable
  eq_union : S = (⋃ A ∈ arcs, A.points) ∪ exceptional
  bound : ∀ A ∈ arcs, A.LabelBound F

namespace SigmaPieces

def ofRunsAndFans {ι κ : Type*} [Countable ι] [Countable κ]
    (A Y : ι → RegularArc) (Z : κ → RegularArc) (apex : κ → Pt) (left right : Pt)
    (hS : S = (⋃ i, (A i).points ∪ (Y i).points) ∪
      (⋃ j, (Z j).points ∪ {apex j}) ∪ {left, right})
    (hA : ∀ i, (A i).LabelBound F) (hY : ∀ i, (Y i).LabelBound F)
    (hZ : ∀ j, (Z j).LabelBound F) : SigmaPieces S F where
  arcs := range A ∪ range Y ∪ range Z
  exceptional := range apex ∪ {left, right}
  countable_arcs := ((countable_range A).union (countable_range Y)).union (countable_range Z)
  countable_exceptional := (countable_range apex).union ((countable_singleton right).insert left)
  eq_union := by
    rw [hS, biUnion_union, biUnion_union, biUnion_range, biUnion_range, biUnion_range,
      iUnion_union_distrib, iUnion_union_distrib, iUnion_singleton_eq_range]
    simp only [union_assoc]
  bound := by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact hA i
    · exact hY i
    · exact hZ j

variable (B : SigmaPieces S F) {A : RegularArc}

theorem points_subset (ha : A ∈ B.arcs) : A.points ⊆ S := by
  rw [B.eq_union]
  exact fun _ hp => .inl (mem_iUnion₂.mpr ⟨A, ha, hp⟩)

theorem extended_bound (he : EqOn Fe F S) (ha : A ∈ B.arcs) : A.LabelBound Fe :=
  (B.bound A ha).congr (he.mono (B.points_subset ha))

end SigmaPieces

variable {x y : Pt} {T : ℝ}

namespace PathLimit

variable {ℓ : ℕ → ℝ} {f : ℕ → ℝ → Pt} (P : PathLimit Q x y T ℓ f)

theorem finite_arc_cover {A : RegularArc} (hA : A.LabelBound Fe) (hξ : 0 < ξ) :
    ∃ 𝒰 : Set (Set ℝ), 𝒰.Finite ∧ P.visitTimes A.points = ⋃₀ 𝒰 ∧
      ∀ I ∈ 𝒰, LipschitzOnWith (1 + ξ) (Fe ∘ P.γ) I := by
  obtain ⟨𝒱, hf, hcov, hlip⟩ := A.finite_subarc_cover hA hξ
  refine ⟨_, hf.image P.visitTimes, ?_, ?_⟩
  · simp only [hcov, sUnion_image, visitTimes, preimage_sUnion, inter_iUnion₂]
  · rintro _ ⟨V, hv, rfl⟩
    exact P.lipschitzOn_visitTimes (hlip V hv).2

theorem exceptional_cover (Fe : Pt → ℝ) {E : Set Pt} (hc : E.Countable) :
    ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ P.visitTimes E = ⋃₀ 𝒰 ∧
      ∀ I ∈ 𝒰, LipschitzOnWith 0 (Fe ∘ P.γ) I := by
  refine ⟨_, hc.image (fun z => P.visitTimes {z}), ?_, ?_⟩
  · simp only [sUnion_image, visitTimes, ← inter_iUnion₂, biUnion_preimage_singleton]
  · rintro _ ⟨z, _, rfl⟩
    exact P.lipschitzOn_visitTimes ((LipschitzOnWith.zero_iff Fe).mpr
      fun _ hp _ hq => congrArg Fe (subsingleton_singleton hp hq))

theorem sigma_cover (B : SigmaPieces S F) (he : EqOn Fe F S) (hξ : 0 < ξ) :
    ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ P.visitTimes S = ⋃₀ 𝒰 ∧
      ∀ I ∈ 𝒰, LipschitzOnWith (1 + ξ) (Fe ∘ P.γ) I := by
  have := B.countable_arcs.to_subtype
  choose 𝒰 hf hcov hlip using fun A : B.arcs =>
    P.finite_arc_cover (B.extended_bound he A.property) hξ
  obtain ⟨𝒱, hc, hexc, hconst⟩ := P.exceptional_cover Fe B.countable_exceptional
  refine ⟨_, (countable_iUnion fun A => (hf A).countable).union hc, ?_, ?_⟩
  · rw [congrArg P.visitTimes B.eq_union, biUnion_eq_iUnion, sUnion_union, sUnion_iUnion, ← hexc]
    simp only [← hcov, visitTimes, preimage_union, inter_union_distrib_left,
      preimage_iUnion, inter_iUnion]
  · rintro I (hi | hi)
    · obtain ⟨A, hA⟩ := mem_iUnion.mp hi
      exact hlip A I hA
    · exact (hconst I hi).weaken zero_le

end PathLimit

variable {D : MeshData}

structure MeshLabels (G : ChordSweep D) (F Fe : Pt → ℝ) extends EdgeLabels G F Fe where
  pieces : SigmaPieces D.sigma F
  continuous : ContinuousOn Fe D.K
  axis_zero : ∀ z ∈ axialRays, Fe z = 0
  directions : ∀ i, (D.square i).DirectionalBounds Fe

namespace FiniteMesh

variable (M : FiniteMesh D) (C : ChordDisks D)
  {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {u v : ∀ n, M.sites (m n)}
  (p : ∀ n, (M.triangulation C (m n)).graph.Walk (u n) (v n))
  {G : ChordSweep D} (L : MeshLabels G F Fe)

include hm L

section

variable (P : PathLimit Q x y T (fun n => walkCost dist (p n)) (fun n => walkPoint (p n)))

theorem visitTimes_cover (hξ : 0 < ξ) :
    ∃ 𝒰 : Set (Set ℝ), 𝒰.Countable ∧ P.visitTimes D.K ⊆ ⋃₀ 𝒰 ∧
      ∀ I ∈ 𝒰, LipschitzOnWith (1 + ξ) (Fe ∘ P.γ) I := by
  obtain ⟨𝒰, hc, hcov, hlip⟩ := P.sigma_cover L.pieces L.agrees hξ
  obtain ⟨𝒱, hc', hcov', hlip'⟩ :=
    M.off_sigma_cover C hm p P L.directions L.continuous L.axis_zero L.frame_zero
  refine ⟨_, hc.union hc', ?_, ?_⟩
  · rw [sUnion_union, ← hcov]
    rintro t ⟨ht, hk⟩
    by_cases hs : P.γ t ∈ D.sigma
    · exact .inl ⟨ht, hs⟩
    · exact .inr (hcov' ⟨ht, hk, hs⟩)
  · rintro I (hi | hi)
    · exact hlip I hi
    · exact (hlip' I hi).weaken (le_add_of_nonneg_right hξ.le)

variable (hbound : ∀ᶠ n in atTop, walkCost dist (p (P.index n)) ≤ T)
include hbound

theorem hasLipschitzCovers_label : HasLipschitzCovers (P.label D.K Fe) P.a :=
  M.hasLipschitzCovers_of_visitTimes C hm p P hbound L.toEdgeLabels
    (fun _ => M.visitTimes_cover C hm p L P)

theorem endpoint_label_le (hx : x ∈ D.K) (hy : y ∈ D.K) : |Fe y - Fe x| ≤ P.a := by
  have hc := M.continuousOn_label C hm p P hbound L.toEdgeLabels L.continuous
  have h := (M.hasLipschitzCovers_label C hm p L P hbound).endpoint_le hc P.time_mem.1
  rwa [P.label_finish Fe hy, P.label_start Fe hx] at h

end

theorem tip_label_le_time
    (P : PathLimit Q D.leftTip D.rightTip T (fun n => walkCost dist (p n))
      (fun n => walkPoint (p n)))
    (hbound : ∀ᶠ n in atTop, walkCost dist (p (P.index n)) ≤ T)
    {l : ℝ} (htips : F D.rightTip - F D.leftTip = 2 * l) : 2 * l ≤ P.a := by
  have h := M.endpoint_label_le C hm p L P hbound
    (D.boundary (.inl (.inl D.tips.1))) (D.boundary (.inl (.inl D.tips.2)))
  rw [L.agrees D.tips.2, L.agrees D.tips.1, htips] at h
  exact (le_abs_self _).trans h

end FiniteMesh

end DelaunayChains.MeshLimit
