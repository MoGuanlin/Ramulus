import DelaunayChains.IntegerCoordinates.RoundedGeneralPosition

noncomputable section
namespace DelaunayChains.IntegerCoordinates

variable {S : Finset Pt} {T : Triangle}

def faceVertex (T : Triangle) : Fin 3 ≃ T.vertices :=
  (Finset.equivFinOfCardEq T.card_vertices).symm

def facePoint (T : Triangle) (i : Fin 3) : Pt := (faceVertex T i).val

theorem facePoint_mem (T : Triangle) (i : Fin 3) : facePoint T i ∈ T.vertices :=
  (faceVertex T i).property

theorem facePoint_injective (T : Triangle) : Function.Injective (facePoint T) :=
  Subtype.val_injective.comp (faceVertex T).injective

theorem range_facePoint (T : Triangle) : Set.range (facePoint T) = T.vertices := by
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact facePoint_mem T i
  intro hp
  obtain ⟨i, hi⟩ := (faceVertex T).surjective ⟨p, hp⟩
  exact ⟨i, congrArg Subtype.val hi⟩

variable (D : DelaunayTriangulation S)

def selectedLabel (ht : T ∈ D.triangles) (i : Fin 3) : copyLabels D :=
  ⟨_, face_copyLabel D ht (facePoint_mem T i)⟩

theorem selectedLabel_injective (ht : T ∈ D.triangles) :
    Function.Injective (selectedLabel D ht) :=
  fun _ _ h => facePoint_injective T (congrArg (fun l => l.val.1) h)

variable (α : ℝ) (k : ℕ)

def faceSample (ht : T ∈ D.triangles) (i : Fin 3) : Pt :=
  roundedCopy D α k (selectedLabel D ht i)

theorem faceSample_injective (ht : T ∈ D.triangles) :
    Function.Injective (faceSample D α k ht) :=
  (roundedCopy_injective D α k).comp (selectedLabel_injective D ht)

theorem faceSample_mem (ht : T ∈ D.triangles) (i : Fin 3) :
    faceSample D α k ht i ∈ roundedSites D α k :=
  (mem_roundedSites D α k).mpr ⟨selectedLabel D ht i, rfl⟩

theorem exists_perturbedFace (ht : T ∈ D.triangles) :
    ∃ U : Triangle, (U.vertices : Set Pt) = Set.range (faceSample D α k ht) := by
  have hm := faceSample_mem D α k ht
  have hi := faceSample_injective D α k ht
  obtain ⟨U, hu⟩ := exists_triangle_of_not_collinear
    ((generalPosition_roundedSites D α k).1 _ (hm 0) _ (hm 1) _ (hm 2)
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)))
  refine ⟨U, ?_⟩
  rw [hu]
  ext p
  simp [Fin.exists_fin_succ, eq_comm]

def perturbedFace (ht : T ∈ D.triangles) : Triangle :=
  (exists_perturbedFace D α k ht).choose

theorem perturbedFace_vertices (ht : T ∈ D.triangles) :
    ((perturbedFace D α k ht).vertices : Set Pt) = Set.range (faceSample D α k ht) :=
  (exists_perturbedFace D α k ht).choose_spec

theorem faceSample_mem_perturbedFace (ht : T ∈ D.triangles) (i : Fin 3) :
    faceSample D α k ht i ∈ (perturbedFace D α k ht).vertices := by
  rw [← Finset.mem_coe, perturbedFace_vertices]
  exact Set.mem_range_self i

theorem perturbedFace_vertices_subset (ht : T ∈ D.triangles) :
    (perturbedFace D α k ht).vertices ⊆ roundedSites D α k := by
  intro z hz
  rw [← Finset.mem_coe, perturbedFace_vertices] at hz
  obtain ⟨i, rfl⟩ := hz
  exact faceSample_mem D α k ht i

theorem roundedCopy_mem_perturbedFace_iff (ht : T ∈ D.triangles) (l : copyLabels D) :
    roundedCopy D α k l ∈ (perturbedFace D α k ht).vertices ↔
      l.val.1 ∈ T.vertices ∧ l.val.2 = .inl T.circumdisk := by
  rw [← Finset.mem_coe, perturbedFace_vertices]
  constructor
  · rintro ⟨i, hi⟩
    have he : selectedLabel D ht i = l := roundedCopy_injective D α k hi
    subst l
    exact ⟨facePoint_mem T i, rfl⟩
  rintro ⟨hp, hj⟩
  rw [← Finset.mem_coe, ← range_facePoint] at hp
  obtain ⟨i, hi⟩ := hp
  have he : selectedLabel D ht i = l := Subtype.ext (Prod.ext hi hj.symm)
  exact ⟨i, congrArg (roundedCopy D α k) he⟩

def powerInterpolant (ht : T ∈ D.triangles) : Pt →ᵃ[ℝ] ℝ :=
  interpolate (perturbedFace D α k ht) T.circumdisk.power

theorem powerInterpolant_eq (ht : T ∈ D.triangles) :
    powerInterpolant D α k ht =
      T.circumdisk.powerDiff (perturbedFace D α k ht).circumdisk := by
  apply interpolate_eq
  intro z hz
  have h := (perturbedFace D α k ht).on_circle hz
  rw [Disk.powerDiff_apply, (Disk.power_eq_zero_iff _ z).mpr h, sub_zero]

theorem perturbedFace_power (ht : T ∈ D.triangles) (z : Pt) :
    (perturbedFace D α k ht).circumdisk.power z =
      T.circumdisk.power z - powerInterpolant D α k ht z := by
  rw [powerInterpolant_eq, Disk.powerDiff_apply, sub_sub_cancel]

end DelaunayChains.IntegerCoordinates
