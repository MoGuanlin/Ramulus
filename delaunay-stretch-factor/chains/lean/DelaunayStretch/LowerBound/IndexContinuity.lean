module

public import DelaunayStretch.LowerBound.PathArgument
public import DelaunayStretch.LowerBound.PortionLoops
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public noncomputable section

namespace DelaunayStretch
open Set Filter
open scoped Topology

namespace PathArgument
open unitInterval

variable {a b p q : Pt} {s : Set Pt}

theorem exists_continuous_relative_lift (γ : Path a b) :
    ∃ θ : C(I × ↥((range γ)ᶜ), ℝ), (∀ p, θ (0, p) = 0) ∧
      ∀ t p, Circle.exp (θ (t, p)) = direction p (γ t) / direction p a := by
  have hc : Continuous (fun z : I × ↥((range γ)ᶜ) => (z.2 : Pt)) :=
    continuous_subtypeVal.comp continuous_snd
  let H : C(I × ↥((range γ)ᶜ), Circle) :=
    ⟨fun z => direction z.2 (γ z.1) / direction z.2 a,
      (continuous_direction hc (γ.continuous.comp continuous_fst)
        (fun z => ne_of_mem_of_not_mem (mem_range_self z.1) z.2.property)).div'
        (continuous_direction hc continuous_const
          (fun z => ne_of_mem_of_not_mem γ.source_mem_range z.2.property))⟩
  have h₀ : ∀ p, H (0, p) = Circle.exp ((0 : C(↥((range γ)ᶜ), ℝ)) p) := by
    intro p
    change direction p (γ 0) / direction p a = Circle.exp 0
    rw [γ.source, div_self', Circle.exp_zero]
  exact ⟨Circle.isCoveringMap_exp.liftHomotopy H 0 h₀,
    Circle.isCoveringMap_exp.liftHomotopy_zero H 0 h₀,
    fun t p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 h₀) (t, p)⟩

theorem continuousOn_change (γ : Path a b) : ContinuousOn (change γ) (range γ)ᶜ := by
  obtain ⟨θ, h₀, he⟩ := exists_continuous_relative_lift γ
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (θ.continuous.comp (Continuous.prodMk_right (1 : I))).congr fun p => ?_
  exact (change_eq_of_relative_lift γ p.property (θ := fun t => θ (t, p))
    (θ.continuous.comp (Continuous.prodMk_left p)) (h₀ p) (fun t => he t p)).symm

theorem continuousOn_index (γ : Path a a) : ContinuousOn (index γ) (range γ)ᶜ := by
  apply Real.isClosedEmbedding_intCast.toIsEmbedding.continuousOn_iff.mpr
  exact ((continuousOn_change γ).div_const (2 * Real.pi)).congr fun p _ => coe_index γ p

theorem continuousAt_index (γ : Path a a) (hp : p ∉ range γ) :
    ContinuousAt (index γ) p :=
  (continuousOn_index γ).continuousAt
    ((isCompact_range γ.continuous).isClosed.isOpen_compl.mem_nhds hp)

theorem eventually_index_eq (γ : Path a a) (hp : p ∉ range γ) :
    ∀ᶠ q in 𝓝 p, index γ q = index γ p :=
  (continuousAt_index γ hp).eventually_mem
    ((isOpen_discrete {index γ p}).mem_nhds (mem_singleton _))

theorem index_eq_of_isPreconnected (γ : Path a a) (hs : IsPreconnected s)
    (hd : Disjoint (range γ) s) (hp : p ∈ s) (hq : q ∈ s) :
    index γ p = index γ q :=
  hs.constant ((continuousOn_index γ).mono fun _ h => hd.notMem_of_mem_right h) hp hq

theorem index_eq_of_mem_closure (γ : Path a a) (hs : IsPreconnected s)
    (hd : Disjoint (range γ) s) (hp : p ∈ closure s) (hp' : p ∉ range γ) (hq : q ∈ s) :
    index γ p = index γ q := by
  obtain ⟨r, hr, he⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
    (eventually_index_eq γ hp')).exists
  exact he.symm.trans (index_eq_of_isPreconnected γ hs hd hr hq)

end PathArgument

namespace LowerBound.TwoWingChain
open PathArgument

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) (hn : 0 < n)
  {p q : Pt} {s : Set Pt}

def relativeIndex (p : Pt) (i : Fin 5) : ℤ :=
  index (portionLoop C hn i) p - index (portionLoop C hn i) (rootDisk R).center

theorem relativeIndex_apply_eq_zero_of_mem_diskUnion (i : Fin 5)
    (hp : p ∈ (twoWingChain C n).diskUnion) (hi : p ∉ railPortion C hn i) :
    relativeIndex C hn p i = 0 := by
  let Q := twoWingChain C n
  have hd : Q.diskUnion ⊆ closure (interior Q.diskUnion) :=
    Q.closure_iUnion_interior_powerCell.symm.subset.trans
      (closure_mono (iUnion_subset fun j => interior_mono (Q.powerCell_subset_diskUnion j)))
  exact sub_eq_zero.mpr (index_eq_of_mem_closure _
    (isPathConnected_interior_diskUnion C n).isConnected.isPreconnected
    (range_portionLoop_disjoint_interior_diskUnion C hn i) (hd hp)
    (fun h => hi ((range_portionLoop_inter_diskUnion C hn i).subset ⟨h, hp⟩))
    (rootCenter_mem_interior_diskUnion C n))

theorem relativeIndex_apply_eq_zero_of_mem_excursionSet (i : Fin 5)
    (hp : p ∈ excursionSet C hn) (hb : p ∈ Metric.ball (rootDisk R).center 20)
    (hi : p ∉ excursionPortion C hn i) : relativeIndex C hn p i = 0 := by
  rcases (mem_excursionSet_iff C hn).mp hp with hg | ⟨j, hj⟩
  · apply relativeIndex_apply_eq_zero_of_mem_diskUnion C hn i
      (railsAndGates_subset_diskUnion C n hg)
    rw [excursionPortion_eq] at hi
    exact fun h => hi (Or.inl (Or.inl h))
  have hji := mt (mem_excursionPortion_iff_of_mem_truncatedRay C hn hj i).mpr hi
  let T := truncatedRay C hn j ∩ Metric.ball (rootDisk R).center 20
  have hc : Convex ℝ (truncatedRay C hn j) := by
    rw [truncatedRay_eq_segment]
    exact convex_segment _ _
  have hd : Disjoint (range (portionLoop C hn i)) T := by
    rw [range_portionLoop, disjoint_union_left]
    exact ⟨disjoint_left.mpr fun q hq ht =>
      hji ((mem_excursionPortion_iff_of_mem_truncatedRay C hn ht.1 i).mp hq),
      Metric.sphere_disjoint_ball.mono (range_outerArcPath_subset_outerSphere C hn i)
        inter_subset_right⟩
  have hk := supportPoint_mem_diskUnion C hn j
  have he := index_eq_of_isPreconnected _ (hc.inter (convex_ball _ _)).isPreconnected hd
    (show p ∈ T from ⟨hj, hb⟩)
    ⟨supportPoint_mem_truncatedRay C hn j, diskUnion_subset_outerBall C hn hk⟩
  rw [relativeIndex, he]
  exact relativeIndex_apply_eq_zero_of_mem_diskUnion C hn i hk
    (mt (supportPoint_mem_railPortion_iff C hn j i).mp hji)

theorem eventually_relativeIndex_apply_eq_zero (hp : p ∈ excursionSet C hn) (hb : p ∈ pathBox R) :
    ∀ᶠ q in 𝓝 p, ∀ i, p ∉ excursionPortion C hn i → relativeIndex C hn q i = 0 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun hi => ?_
  have hmiss := mt (mem_range_portionLoop_iff_of_mem_pathBox C hn i hb).mp hi
  filter_upwards [eventually_index_eq _ hmiss] with q hq
  rw [relativeIndex, hq]
  exact relativeIndex_apply_eq_zero_of_mem_excursionSet C hn i hp (pathBox_subset_outerBall R hb) hi

theorem continuousAt_relativeIndex (hp : ∀ i, p ∉ range (portionLoop C hn i)) :
    ContinuousAt (relativeIndex C hn) p :=
  continuousAt_pi.mpr fun i => (continuousAt_index _ (hp i)).sub continuousAt_const

theorem continuousOn_relativeIndex :
    ContinuousOn (relativeIndex C hn) (pathBox R \ excursionSet C hn) :=
  fun _ hp => (continuousAt_relativeIndex C hn
    (notMem_range_portionLoop_of_notMem_excursionSet C hn hp.1 hp.2)).continuousWithinAt

theorem relativeIndex_eq_of_isPreconnected (hs : IsPreconnected s)
    (hsub : s ⊆ pathBox R \ excursionSet C hn) (hp : p ∈ s) (hq : q ∈ s) :
    relativeIndex C hn p = relativeIndex C hn q :=
  hs.constant ((continuousOn_relativeIndex C hn).mono hsub) hp hq

end LowerBound.TwoWingChain
end DelaunayStretch
