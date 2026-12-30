import DelaunayChains.IntegerCoordinates.AngleSums
import DelaunayChains.IntegerCoordinates.QuadraticLifting

namespace DelaunayChains.IntegerCoordinates
open Real MeasureTheory Filter Topology

variable {p : Pt} {u : Direction} {K L : Set Pt}

private theorem tendsto_ray (p : Pt) (u : Direction) :
    Tendsto (fun t : ℝ => p + t • ray u) (𝓝[>] 0) (𝓝 p) := by
  have hc : Continuous (fun t : ℝ => p + t • ray u) := by fun_prop
  simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem directions_of_interior (hp : p ∈ interior K) : directions p K = Set.univ := by
  refine Set.eq_univ_of_forall fun u => ?_
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • ray u ∈ K :=
    tendsto_ray p u (mem_interior_iff_mem_nhds.mp hp)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (ht.and h).exists

private theorem shorter_step (hc : Convex ℝ K) (hp : p ∈ K) {r t : ℝ}
    (hr : 0 < r) (hz : p + r • ray u ∈ K) (ht : 0 < t) (hle : t ≤ r) :
    p + t • ray u ∈ K := by
  have h := hc.lineMap_mem hp hz (show t / r ∈ Set.Icc (0 : ℝ) 1 from
    ⟨(div_pos ht hr).le, (div_le_one hr).mpr hle⟩)
  rwa [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul,
    div_mul_cancel₀ _ hr.ne', add_comm] at h

theorem exists_incident_of_direction {ι : Type*} {s : Finset ι} {F : ι → Set Pt}
    (hc : Convex ℝ K) (hp : p ∈ K) (hF : ∀ i ∈ s, IsClosed (F i))
    (cover : ∀ z ∈ K, ∃ i ∈ s, z ∈ F i) (hu : u ∈ directions p K) :
    ∃ i ∈ s, p ∈ F i ∧ u ∈ directions p (F i) := by
  obtain ⟨r, hr, hz⟩ := hu
  let A := ⋃ i ∈ s, ⋃ (_ : u ∈ directions p (F i)), F i
  have hA : IsClosed A := isClosed_biUnion_finset fun i hi =>
    isClosed_iUnion_of_finite fun _ => hF i hi
  have h : p ∈ A := by
    apply hA.mem_of_tendsto (tendsto_ray p u)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht htr
    obtain ⟨i, hi, hm⟩ := cover _ (shorter_step hc hp hr hz ht htr.le)
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion.mpr ⟨⟨t, ht, hm⟩, hm⟩⟩
  obtain ⟨i, hi, hm⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨hu, hp'⟩ := Set.mem_iUnion.mp hm
  exact ⟨i, hi, hp', hu⟩

theorem directions_aeDisjoint {q : Pt} (hk : Convex ℝ K) (hl : Convex ℝ L)
    (hp : p ∈ K) (hp' : p ∈ L) (hs : K ∩ L ⊆ segment ℝ p q) :
    AEDisjoint volume (directions p K) (directions p L) := by
  refine measure_mono_null ?_ (measure_singleton (direction (q - p)))
  rintro u ⟨⟨r, hr, hz⟩, ⟨s, hs', hw⟩⟩
  have ht := lt_min hr hs'
  have hm := hs ⟨shorter_step hk hp hr hz ht (min_le_left ..),
    shorter_step hl hp' hs' hw ht (min_le_right ..)⟩
  rw [segment_eq_image'] at hm
  obtain ⟨t, hmem, he⟩ := hm
  have he' := add_left_cancel he
  have hpos := hmem.1.lt_of_ne fun heq => (smul_ne_zero ht.ne' (ray_ne u))
    (by rw [← he', ← heq, zero_smul])
  have heq := congrArg direction he'
  rw [direction_smul hpos, direction_smul ht, direction_ray] at heq
  exact heq.symm

variable {S : Finset Pt} (D : DelaunayTriangulation S) {T U : Triangle}

theorem directions_eq_incident (hp : p ∈ S) :
    directions p (convexHull ℝ (S : Set Pt)) =
      ⋃ T ∈ incidentFaces D p, directions p T.region := by
  ext u
  rw [Set.mem_iUnion₂]
  constructor
  · intro hu
    obtain ⟨T, ht, hz, hu'⟩ := exists_incident_of_direction (F := Triangle.region)
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp) (fun T _ => T.isClosed_region) D.cover hu
    have he : EmptyTriple S T := ⟨D.vertices_subset T ht, D.empty_disk T ht⟩
    exact ⟨T, (mem_incidentFaces D).mpr ⟨ht, he.vertex_of_mem hp hz⟩, hu'⟩
  · rintro ⟨T, ht, r, hr, hz⟩
    have hs := D.vertices_subset T ((mem_incidentFaces D).mp ht).1
    exact ⟨r, hr, convexHull_mono (Finset.coe_subset.mpr hs) hz⟩

theorem incident_aeDisjoint (ht : T ∈ incidentFaces D p) (hu : U ∈ incidentFaces D p)
    (hne : T ≠ U) : AEDisjoint volume (directions p T.region) (directions p U.region) := by
  obtain ⟨ht, hpt⟩ := (mem_incidentFaces D).mp ht
  obtain ⟨hu, hpu⟩ := (mem_incidentFaces D).mp hu
  obtain ⟨a, b, he⟩ := other_vertices hpt
  have hn : ¬(a ∈ U.vertices ∧ b ∈ U.vertices) := by
    intro h
    apply hne
    apply vertices_injective
    refine Finset.eq_of_subset_of_card_le (Finset.coe_subset.mp ?_)
      (by rw [T.card_vertices, U.card_vertices])
    rw [he]
    exact Set.insert_subset_iff.mpr ⟨hpu, Set.pair_subset h.1 h.2⟩
  have hs : ∃ q, (T.vertices : Set Pt) ∩ U.vertices ⊆ {p, q} := by
    refine ⟨if a ∈ U.vertices then a else b, ?_⟩
    simp only [he, Set.subset_def, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_coe]
    grind
  obtain ⟨q, hq⟩ := hs
  apply directions_aeDisjoint (q := q) (convex_convexHull ℝ _) (convex_convexHull ℝ _)
    (T.vertex_mem_region hpt) (U.vertex_mem_region hpu)
  change T.region ∩ U.region ⊆ segment ℝ p q
  rw [D.common_face T ht U hu, ← convexHull_pair]
  exact convexHull_mono hq

theorem angleSum_eq_measure (hp : p ∈ S) :
    angleSum D p = volume.real (directions p (convexHull ℝ (S : Set Pt))) := by
  rw [directions_eq_incident D hp]
  symm
  refine measureReal_biUnion_finset₀ (fun _ ht _ hu hne => incident_aeDisjoint D ht hu hne) ?_
  intro T ht
  exact (measurableSet_directions_region ((mem_incidentFaces D).mp ht).2).nullMeasurableSet

theorem angleSum_of_interior (hp : p ∈ S) (hi : p ∈ interior (convexHull ℝ (S : Set Pt))) :
    angleSum D p = 2 * π := by
  rw [angleSum_eq_measure D hp, directions_of_interior hi, Measure.real,
    AddCircle.measure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]

noncomputable def hullSites (S : Finset Pt) : Finset Pt := by
  classical
  exact S.filter (· ∈ frontier (convexHull ℝ (S : Set Pt)))

@[simp] theorem mem_hullSites :
    p ∈ hullSites S ↔ p ∈ S ∧ p ∈ frontier (convexHull ℝ (S : Set Pt)) := by
  classical
  exact Finset.mem_filter

theorem angle_count :
    π * D.triangles.card = 2 * π * (S.card - (hullSites S).card : ℝ) +
      ∑ p ∈ hullSites S, angleSum D p := by
  classical
  have hs : hullSites S ⊆ S := fun _ hp => (mem_hullSites.mp hp).1
  have hi (p) (hp : p ∈ S \ hullSites S) : angleSum D p = 2 * π := by
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hp
    apply angleSum_of_interior D hp
    exact (mem_interior_iff_notMem_frontier (subset_convexHull ℝ _ hp)).mpr
      fun hf => hn (mem_hullSites.mpr ⟨hp, hf⟩)
  rw [← sum_angleSum D, ← Finset.sum_sdiff hs, Finset.sum_congr rfl hi, Finset.sum_const,
    nsmul_eq_mul, Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs), mul_comm]

end DelaunayChains.IntegerCoordinates
