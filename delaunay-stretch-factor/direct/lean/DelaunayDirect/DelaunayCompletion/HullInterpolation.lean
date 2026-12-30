module

public import DelaunayDirect.DelaunayCompletion.DiskEmbedding

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Set

def orientAffine (A B : Pt) : Pt →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Pt (edgeFunctional A B A) - (edgeFunctional A B).toLinearMap.toAffineMap

theorem orientAffine_apply (A B p : Pt) : orientAffine A B p = orient A B p :=
  (orient_eq_edgeFunctional A B p).symm

def sqNormPlane (A B C : Pt) : Pt →ᵃ[ℝ] ℝ :=
  (orient A B C)⁻¹ • (‖A‖ ^ 2 • orientAffine B C + ‖B‖ ^ 2 • orientAffine C A +
    ‖C‖ ^ 2 • orientAffine A B)

theorem sqNormPlane_apply (A B C p : Pt) :
    sqNormPlane A B C p = (‖A‖ ^ 2 * orient B C p + ‖B‖ ^ 2 * orient C A p +
      ‖C‖ ^ 2 * orient A B p) / orient A B C := by
  rw [div_eq_inv_mul, ← orientAffine_apply B C p, ← orientAffine_apply C A p,
    ← orientAffine_apply A B p]
  rfl

theorem sqNormPlane_cyclic (A B C : Pt) : sqNormPlane A B C = sqNormPlane B C A := by
  rw [sqNormPlane, sqNormPlane, orient_cyclic A B C, add_assoc, add_comm _ (_ + _)]

variable {A B C : Pt}

private theorem sqNormPlane_first (ne : orient A B C ≠ 0) :
    sqNormPlane A B C A = ‖A‖ ^ 2 := by
  rw [sqNormPlane_apply, orient_eq_zero_of_mem_segment (right_mem_segment ℝ C A),
    orient_eq_zero_of_mem_segment (left_mem_segment ℝ A B), ← orient_cyclic A B C,
    mul_zero, mul_zero, add_zero, add_zero, mul_div_cancel_right₀ _ ne]

theorem sqNormPlane_interpolates (ne : orient A B C ≠ 0) :
    InterpolatesSqNorm (sqNormPlane A B C) A B C := by
  refine ⟨sqNormPlane_first ne, ?_, ?_⟩
  · rw [sqNormPlane_cyclic]
    exact sqNormPlane_first ((orient_cyclic A B C).symm.trans_ne ne)
  · rw [← sqNormPlane_cyclic]
    exact sqNormPlane_first ((orient_cyclic C A B).trans_ne ne)

theorem InterpolatesSqNorm.existsUnique (ne : orient A B C ≠ 0) :
    ∃! L : Pt →ᵃ[ℝ] ℝ, InterpolatesSqNorm L A B C :=
  ⟨_, sqNormPlane_interpolates ne, fun _ hL => hL.unique (sqNormPlane_interpolates ne) ne⟩

namespace IndexedFaces

variable {ι : Type*} {F : Finset (ι × ι × ι)} {P : ι → Pt} {f g : ι × ι × ι}
  {L : Pt →ᵃ[ℝ] ℝ} {w : ι → ℝ} {u : Finset ι} {i : ι}

def facePlane (P : ι → Pt) (f : ι × ι × ι) : Pt →ᵃ[ℝ] ℝ :=
  sqNormPlane (P f.1) (P f.2.1) (P f.2.2)

theorem FaceSigns.facePlane_interpolates (signs : FaceSigns F P) (hf : f ∈ F) :
    InterpolatesSqNorm (facePlane P f) (P f.1) (P f.2.1) (P f.2.2) :=
  sqNormPlane_interpolates (signs.positive f hf).ne'

variable [DecidableEq ι]

def heightMap (F : Finset (ι × ι × ι)) (P : ι → Pt) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ vertices F, (ContinuousLinearMap.proj (φ := fun _ : ι => ℝ) i).smulRight (‖P i‖ ^ 2)

theorem heightMap_apply (F : Finset (ι × ι × ι)) (P : ι → Pt) (w : ι → ℝ) :
    heightMap F P w = ∑ i ∈ vertices F, w i * ‖P i‖ ^ 2 := by
  simp [heightMap, ContinuousLinearMap.smulRight_apply]

theorem heightMap_basisVertex (P : ι → Pt) (hi : i ∈ vertices F) :
    heightMap F P (basisVertex i) = ‖P i‖ ^ 2 := by
  rw [heightMap_apply, Finset.sum_eq_single_of_mem i hi]
  · simp [basisVertex]
  · intro j _ hj
    simp [basisVertex, hj]

theorem heightMap_eq_affine (hu : u ⊆ vertices F) (hw : w ∈ simplex u)
    (plane : ∀ i ∈ u, L (P i) = ‖P i‖ ^ 2) :
    heightMap F P w = L (positionMap F P w) := by
  rw [heightMap_apply, positionMap_apply_simplex P hu hw,
    ← u.affineCombination_eq_linear_combination P w hw.2.2, u.map_affineCombination P w hw.2.2,
    u.affineCombination_eq_linear_combination _ w hw.2.2]
  calc
    _ = ∑ i ∈ u, w i * ‖P i‖ ^ 2 :=
      (Finset.sum_subset hu fun i _ hi => by rw [hw.2.1 i hi, zero_mul]).symm
    _ = _ := Finset.sum_congr rfl fun i hi => by
      rw [Function.comp_apply, plane i hi, smul_eq_mul]

theorem heightMap_on_face (hf : f ∈ F) (hw : w ∈ simplex (corners f))
    (plane : InterpolatesSqNorm L (P f.1) (P f.2.1) (P f.2.2)) :
    heightMap F P w = L (positionMap F P w) := by
  apply heightMap_eq_affine (corners_subset_vertices hf) hw
  intro j hj
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  exacts [plane.first, plane.second, plane.third]

namespace SortedDisk

variable {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {s : ExchangeState ι} {rs : List ℤ} {ws : List ι}
  (disk : SortedDisk F P b M h β s rs ws)
include disk

local notation "K" => ExchangeState.faces (ExchangeState.run s M rs ws)
local notation "Q" => ExchangeState.P (ExchangeState.run s M rs ws)
local notation "H" => convexHull ℝ (range (Q ∘ ExchangeState.V (ExchangeState.run s M rs ws)))

def hullHeight (p : H) : ℝ := heightMap K Q (disk.diskHomeomorph.symm p).val

theorem continuous_hullHeight : Continuous disk.hullHeight :=
  (heightMap K Q).continuous.comp (continuous_subtypeVal.comp disk.diskHomeomorph.symm.continuous)

theorem diskHomeomorph_symm_site (hi : i ∈ vertices K) :
    (disk.diskHomeomorph.symm ⟨Q i, disk.site_mem_hull hi⟩).val = basisVertex i := by
  apply disk.positionMap_injOn (Subtype.property _) (basisVertex_mem_realization.mpr hi)
  rw [disk.positionMap_diskHomeomorph_symm, positionMap_basisVertex Q hi]

theorem hullHeight_site (hi : i ∈ vertices K) :
    disk.hullHeight ⟨Q i, disk.site_mem_hull hi⟩ = ‖Q i‖ ^ 2 := by
  rw [hullHeight, disk.diskHomeomorph_symm_site hi, heightMap_basisVertex Q hi]

theorem hullHeight_eq_plane {p : H} (hf : f ∈ K) (hp : p.val ∈ faceRegion Q f)
    (plane : InterpolatesSqNorm L (Q f.1) (Q f.2.1) (Q f.2.2)) :
    disk.hullHeight p = L p.val := by
  have hw := (disk.diskHomeomorph_symm_mem_face_iff p hf).mpr hp
  rw [hullHeight, heightMap_on_face hf hw plane, disk.positionMap_diskHomeomorph_symm]

theorem hullHeight_face {p : H} (hf : f ∈ K) (hp : p.val ∈ faceRegion Q f) :
    disk.hullHeight p = facePlane Q f p.val :=
  disk.hullHeight_eq_plane hf hp (disk.signs.facePlane_interpolates hf)

theorem facePlane_eqOn_inter (hf : f ∈ K) (hg : g ∈ K) :
    EqOn (facePlane Q f) (facePlane Q g) (faceRegion Q f ∩ faceRegion Q g) := by
  rintro q ⟨qf, qg⟩
  let p : H := ⟨q, disk.faceRegion_subset_hull hf qf⟩
  exact (disk.hullHeight_face (p := p) hf qf).symm.trans (disk.hullHeight_face hg qg)

theorem hullHeight_unique (G : H → ℝ)
    (sites : ∀ i, ∀ hi : i ∈ vertices K, G ⟨Q i, disk.site_mem_hull hi⟩ = ‖Q i‖ ^ 2)
    (pieces : ∀ f ∈ K, ∃ L : Pt →ᵃ[ℝ] ℝ, ∀ q : H, q.val ∈ faceRegion Q f → G q = L q.val) :
    G = disk.hullHeight := by
  funext p
  have cover : p.val ∈ ⋃ f ∈ K, faceRegion Q f := by
    rw [disk.iUnion_faceRegion_eq_hull]
    exact p.property
  obtain ⟨f, hf, hp⟩ := mem_iUnion₂.mp cover
  obtain ⟨L, eq⟩ := pieces f hf
  have at_corner (j : ι) (hj : j ∈ corners f) : L (Q j) = ‖Q j‖ ^ 2 := by
    have hv := corners_subset_vertices hf hj
    exact (eq ⟨Q j, disk.site_mem_hull hv⟩ ((disk.site_mem_face_iff hv hf).mpr hj)).symm.trans
      (sites j hv)
  refine (eq p hp).trans (disk.hullHeight_eq_plane hf hp ?_).symm
  constructor <;> exact at_corner _ (by simp [corners])

variable {x y z r : ι}

theorem hullHeight_incident {p : H} (inc : Incident K x y z)
    (hp : p.val ∈ convexHull ℝ ({Q x, Q y, Q z} : Set Pt)) :
    disk.hullHeight p = sqNormPlane (Q x) (Q y) (Q z) p.val := by
  rcases inc with hf | hf | hf <;>
    have eq := disk.hullHeight_face (p := p) hf <;>
    simp only [faceRegion, facePlane] at eq
  · exact eq hp
  · rw [Set.insert_comm, Set.pair_comm (Q x) (Q z)] at hp
    rw [sqNormPlane_cyclic]
    exact eq hp
  · rw [Set.pair_comm (Q y) (Q z), Set.insert_comm] at hp
    rw [← sqNormPlane_cyclic]
    exact eq hp

theorem hullHeight_edge {p : H} (he : (x, y) ∈ directedSides K) {t : ℝ}
    (ht : t ∈ Icc 0 1) (hp : p.val = AffineMap.lineMap (Q x) (Q y) t) :
    disk.hullHeight p = (1 - t) * ‖Q x‖ ^ 2 + t * ‖Q y‖ ^ 2 := by
  obtain ⟨z, inc⟩ := exists_incident_iff.mpr (mem_directedSides.mp he)
  have hit : p.val ∈ convexHull ℝ ({Q x, Q y, Q z} : Set Pt) := by
    rw [hp]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (lineMap_mem_segment ℝ _ _ ht)
  have plane := sqNormPlane_interpolates (disk.signs.incident_pos inc).ne'
  rw [disk.hullHeight_incident inc hit, hp, AffineMap.apply_lineMap, plane.first, plane.second,
    AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]

theorem hullHeight_eq_foldHeight {p : H} (xy : Incident K x y z) (yx : Incident K y x r)
    (hp : p.val ∈ convexHull ℝ ({Q x, Q y, Q z} : Set Pt) ∪
      convexHull ℝ ({Q y, Q x, Q r} : Set Pt)) :
    disk.hullHeight p = foldHeight (Q x) (Q y) (sqNormPlane (Q x) (Q y) (Q z))
      (sqNormPlane (Q y) (Q x) (Q r)) p.val := by
  have left := disk.signs.incident_pos xy
  have right := disk.signs.incident_pos yx
  rcases hp with h | h
  · have side := ((PositiveTriangle.mem_iff_orient left).mp h).1
    rw [disk.hullHeight_incident xy h, foldHeight, ite_eq_left side]
  · have side := ((PositiveTriangle.mem_iff_orient right).mp h).1
    rw [orient_reverse, neg_nonneg] at side
    rw [disk.hullHeight_incident yx h, foldHeight]
    split
    · rename_i nonneg
      have neg : orient (Q x) (Q y) (Q r) < 0 := by rwa [orient_reverse, neg_lt_zero]
      exact ((sqNormPlane_interpolates left.ne').eq_of_orient_eq_zero
        (sqNormPlane_interpolates right.ne') neg.ne (side.antisymm nonneg)).symm
    · rfl

end SortedDisk
end IndexedFaces
end DelaunayDirect.DelaunayCompletion
