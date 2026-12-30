import DelaunayChains.IntegerCoordinates.ScaledInterpolants

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter
open scoped InnerProductSpace

variable {S : Finset Pt} (D : DelaunayTriangulation S) (α : ℝ) {T : Triangle}

theorem eventually_power_pos_off_circle (ht : T ∈ D.triangles) (l : copyLabels D)
    (hoff : l.val.1 ∉ T.circumdisk.circle) :
    ∀ᶠ k in atTop, 0 < (perturbedFace D α k ht).circumdisk.power (roundedCopy D α k l) := by
  have hle := D.power_nonneg ht ((mem_copyLabels D).mp l.property).1
  apply (tendsto_perturbedFace_power D α ht l).eventually_const_lt
  exact lt_of_le_of_ne hle fun he => hoff ((T.circumdisk.power_eq_zero_iff _).mp he.symm)

theorem circle_power_gap_eq {q : Pt} (hq : q ∈ T.circumdisk.circle) :
    1 - ⟪circleDir q T.circumdisk, copyVelocity D α q (.inl T.circumdisk)⟫_ℝ -
      α * facePlane D T q = α * (faceHeight D T.circumdisk q - facePlane D T q) := by
  rw [sub_eq_add_neg (1 : ℝ), neg_inner_circle_velocity D α hq]
  ring

def StrictFaces (k : ℕ) : Prop :=
  ∀ ⦃T : Triangle⦄ (ht : T ∈ D.triangles), ∀ z ∈ roundedSites D α k,
    z ∉ (perturbedFace D α k ht).vertices → 0 < (perturbedFace D α k ht).circumdisk.power z

variable {D α}

theorem VelocityConditions.perturbedFace_gap_pos (h : VelocityConditions D α)
    (ht : T ∈ D.triangles) (l : copyLabels D) (hon : l.val.1 ∈ T.circumdisk.circle)
    (hn : ¬ (l.val.1 ∈ T.vertices ∧ l.val.2 = .inl T.circumdisk)) :
    0 < 1 - ⟪circleDir l.val.1 T.circumdisk, copyVelocity D α l.val.1 l.val.2⟫_ℝ -
      α * facePlane D T l.val.1 := by
  by_cases he : l.val.2 = .inl T.circumdisk
  · rw [he, circle_power_gap_eq D α hon]
    have hv : l.val.1 ∉ T.vertices := fun hv => hn ⟨hv, he⟩
    exact mul_pos h.pos (sub_pos.mpr (faceHeight_gap D ht hon hv))
  obtain ⟨hq, hj⟩ := (mem_copyLabels D).mp l.property
  exact h.circle_gap T ht _ hq hon _ hj he

theorem VelocityConditions.eventually_perturbedFace_power_pos (h : VelocityConditions D α)
    (ht : T ∈ D.triangles) (l : copyLabels D)
    (hn : ¬ (l.val.1 ∈ T.vertices ∧ l.val.2 = .inl T.circumdisk)) :
    ∀ᶠ k in atTop, 0 < (perturbedFace D α k ht).circumdisk.power (roundedCopy D α k l) := by
  by_cases hon : l.val.1 ∈ T.circumdisk.circle
  · have hlim := tendsto_scaled_perturbedFace_power D α ht l hon
    filter_upwards [hlim.eventually_const_lt (h.perturbedFace_gap_pos ht l hon hn)] with k hk
    exact (div_pos_iff_of_pos_right (powerScale_pos T.circumdisk k)).mp hk
  exact eventually_power_pos_off_circle D α ht l hon

theorem eventually_strictFaces (h : VelocityConditions D α) :
    ∀ᶠ k in atTop, StrictFaces D α k := by
  have hall : ∀ᶠ k in atTop, ∀ t : D.triangles, ∀ l : copyLabels D,
      roundedCopy D α k l ∉ (perturbedFace D α k t.property).vertices →
        0 < (perturbedFace D α k t.property).circumdisk.power (roundedCopy D α k l) := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun l => ?_
    simp only [roundedCopy_mem_perturbedFace_iff, eventually_imp_distrib_left]
    exact h.eventually_perturbedFace_power_pos t.property l
  filter_upwards [hall] with k hk
  intro T ht z hz
  obtain ⟨l, rfl⟩ := (mem_roundedSites D α k).mp hz
  exact hk ⟨T, ht⟩ l

variable {k : ℕ}

theorem StrictFaces.mem_closedDisk_iff (h : StrictFaces D α k) (ht : T ∈ D.triangles)
    {z : Pt} (hz : z ∈ roundedSites D α k) :
    z ∈ (perturbedFace D α k ht).circumdisk.closedDisk ↔
      z ∈ (perturbedFace D α k ht).vertices := by
  refine ⟨fun hd => ?_, fun hv => Metric.sphere_subset_closedBall
    ((perturbedFace D α k ht).on_circle hv)⟩
  by_contra hn
  exact (h ht z hz hn).not_ge ((Disk.power_nonpos_iff _ z).mpr hd)

theorem StrictFaces.emptyTriple (h : StrictFaces D α k) (ht : T ∈ D.triangles) :
    EmptyTriple (roundedSites D α k) (perturbedFace D α k ht) := by
  refine ⟨perturbedFace_vertices_subset D α k ht, ?_⟩
  intro z hz hin
  have hv := (h.mem_closedDisk_iff ht hz).mp (Metric.ball_subset_closedBall hin)
  exact ((Disk.power_neg_iff _ z).mpr hin).ne
    ((Disk.power_eq_zero_iff _ z).mpr ((perturbedFace D α k ht).on_circle hv))

theorem StrictFaces.perturbedFace_mem (h : StrictFaces D α k) (ht : T ∈ D.triangles) :
    perturbedFace D α k ht ∈ (roundedDelaunay D α k).triangles :=
  (mem_triangles_iff (generalPosition_roundedSites D α k) _).mpr (h.emptyTriple ht)

variable (D α k) {u v : S}

def faceCopy (ht : T ∈ D.triangles) (hu : u.val ∈ T.vertices) : roundedSites D α k :=
  roundedEquiv D α k ⟨_, face_copyLabel D ht hu⟩

@[simp] theorem copyProjection_faceCopy (ht : T ∈ D.triangles) (hu : u.val ∈ T.vertices) :
    copyProjection D α k (faceCopy D α k ht hu) = u := by
  rw [faceCopy, copyProjection_roundedEquiv]
  rfl

theorem faceCopy_mem_perturbedFace (ht : T ∈ D.triangles) (hu : u.val ∈ T.vertices) :
    (faceCopy D α k ht hu).val ∈ (perturbedFace D α k ht).vertices := by
  rw [faceCopy, roundedEquiv_val, roundedCopy_mem_perturbedFace_iff]
  exact ⟨hu, rfl⟩

theorem faceCopy_eq_iff {U : Triangle} (ht : T ∈ D.triangles) (hu : U ∈ D.triangles)
    (h₁ : u.val ∈ T.vertices) (h₂ : u.val ∈ U.vertices) :
    faceCopy D α k ht h₁ = faceCopy D α k hu h₂ ↔ T.circumdisk = U.circumdisk := by
  simp [faceCopy]

variable {D α k}

theorem StrictFaces.adj_faceCopy (h : StrictFaces D α k) (ht : T ∈ D.triangles)
    (hu : u.val ∈ T.vertices) (hv : v.val ∈ T.vertices) (hne : u ≠ v) :
    (roundedDelaunay D α k).graph.Adj (faceCopy D α k ht hu) (faceCopy D α k ht hv) := by
  refine ⟨?_, _, h.perturbedFace_mem ht, faceCopy_mem_perturbedFace D α k ht hu,
    faceCopy_mem_perturbedFace D α k ht hv⟩
  intro he
  apply hne
  simpa only [copyProjection_faceCopy] using congrArg (copyProjection D α k) he

theorem StrictFaces.representative_edge (h : StrictFaces D α k) (hadj : D.graph.Adj u v) :
    ∃ x y : roundedSites D α k, copyProjection D α k x = u ∧ copyProjection D α k y = v ∧
      (roundedDelaunay D α k).graph.Adj x y := by
  obtain ⟨hne, T, ht, hu, hv⟩ := hadj
  exact ⟨_, _, copyProjection_faceCopy D α k ht hu, copyProjection_faceCopy D α k ht hv,
    h.adj_faceCopy ht hu hv hne⟩

theorem eventually_representative_edges (h : VelocityConditions D α) :
    ∀ᶠ k in atTop, ∀ ⦃u v : S⦄, D.graph.Adj u v →
      ∃ x y : roundedSites D α k, copyProjection D α k x = u ∧ copyProjection D α k y = v ∧
        (roundedDelaunay D α k).graph.Adj x y := by
  filter_upwards [eventually_strictFaces h] with k hk
  exact fun _ _ hadj => hk.representative_edge hadj

end DelaunayChains.IntegerCoordinates
