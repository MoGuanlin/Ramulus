module

public import DelaunayChains.Basic
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains
open scoped InnerProductSpace

namespace ChainReduction

theorem convexHull_inter_of_isExtreme {A B X : Set Pt} (hA : Convex ℝ A)
    (hB : Convex ℝ B) (he : IsExtreme ℝ A B) (hX : X ⊆ A) :
    convexHull ℝ X ∩ B = convexHull ℝ (X ∩ B) := by
  have h : convexHull ℝ X ⊆ {p ∈ A | p ∈ B → p ∈ convexHull ℝ (X ∩ B)} := by
    refine convexHull_min ?_ ?_
    · exact fun _ hp => ⟨hX hp, fun hb => subset_convexHull ℝ _ ⟨hp, hb⟩⟩
    apply convex_iff_openSegment_subset.mpr
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ z hz
    refine ⟨hA.openSegment_subset hx hy hz, fun hb => ?_⟩
    exact (convex_convexHull ℝ _).openSegment_subset
      (hx' (he.left_mem_of_mem_openSegment hx hy hb hz))
      (hy' (he.right_mem_of_mem_openSegment hx hy hb hz)) hz
  exact Set.Subset.antisymm (fun _ hp => (h hp.1).2 hp.2)
    (Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_min Set.inter_subset_right hB))

theorem isExposed_zero_of_nonpos {A : Set Pt} (f : Pt →ᵃ[ℝ] ℝ)
    (h : ∀ p ∈ A, f p ≤ 0) : IsExposed ℝ A (A ∩ {p | f p = 0}) := by
  rintro ⟨w, hw, hw0⟩
  change f w = 0 at hw0
  refine ⟨LinearMap.toContinuousLinearMap f.linear, ?_⟩
  change A ∩ {p | f p = 0} = {x ∈ A | ∀ y ∈ A, f.linear y ≤ f.linear x}
  simp only [f.decomp', Pi.sub_apply, sub_le_sub_iff_right]
  ext p
  refine and_congr_right fun hp => ⟨fun h0 q hq => (h q hq).trans_eq h0.symm, ?_⟩
  exact fun hmax => (h p hp).antisymm (hw0.symm.le.trans (hmax w hw))

end ChainReduction

namespace Disk

variable (O : Disk) (S : Finset Pt)

def boundarySites : Set Pt := (S : Set Pt) ∩ O.circle

def face : Set Pt := convexHull ℝ (O.boundarySites S)

theorem boundarySites_finite : (O.boundarySites S).Finite :=
  S.finite_toSet.subset Set.inter_subset_left

theorem boundarySites_subset_face : O.boundarySites S ⊆ O.face S :=
  subset_convexHull ℝ _

theorem convex_face : Convex ℝ (O.face S) := convex_convexHull ℝ _

theorem isCompact_face : IsCompact (O.face S) :=
  (O.boundarySites_finite S).isCompact_convexHull ℝ

theorem isClosed_face : IsClosed (O.face S) := (O.isCompact_face S).isClosed

theorem face_subset_hull : O.face S ⊆ convexHull ℝ (S : Set Pt) :=
  convexHull_mono Set.inter_subset_left

theorem face_subset_closedDisk : O.face S ⊆ O.closedDisk :=
  convexHull_min (fun _ hp => Metric.sphere_subset_closedBall hp.2) (convex_closedBall _ _)

theorem extremePoints_face : (O.face S).extremePoints ℝ = O.boundarySites S := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro p hp
  exact inter_extremePoints_subset_extremePoints_of_subset (O.face_subset_closedDisk S)
    ⟨O.boundarySites_subset_face S hp,
      StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _ hp.2⟩

theorem eq_or_eq_of_mem_circles {O O' : Disk} (hne : O ≠ O') {a b p : Pt} (hab : a ≠ b)
    (ha : a ∈ O.circle ∩ O'.circle) (hb : b ∈ O.circle ∩ O'.circle)
    (hp : p ∈ O.circle ∩ O'.circle) : p = a ∨ p = b := by
  have hs : (⟨O.center, O.radius⟩ : EuclideanGeometry.Sphere Pt) ≠
      ⟨O'.center, O'.radius⟩ := by
    cases O
    cases O'
    simpa using hne
  exact EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    finrank_euclideanSpace_fin hs hab ha.1 hb.1 hp.1 ha.2 hb.2 hp.2

def powerDiff (O' : Disk) : Pt →ᵃ[ℝ] ℝ where
  toFun p := O.power p - O'.power p
  linear := (2 : ℝ) • innerₗ Pt (O'.center - O.center)
  map_vadd' p v := by
    rw [vadd_eq_add, vadd_eq_add, power_sub, power_sub, inner_add_right,
      LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply]
    ring

theorem powerDiff_apply (O' : Disk) (p : Pt) :
    O.powerDiff O' p = O.power p - O'.power p := rfl

theorem convex_power_le (O' : Disk) : Convex ℝ {p | O.power p ≤ O'.power p} := by
  simpa only [Set.preimage, Set.mem_Iic, powerDiff_apply, sub_nonpos] using
    Convex.affine_preimage (O.powerDiff O') (convex_Iic 0)

end Disk

theorem Triangle.circumdisk_eq_of_vertices_subset_circle (T : Triangle) {O : Disk}
    (h : (T.vertices : Set Pt) ⊆ O.circle) : T.circumdisk = O := by
  classical
  by_contra hne
  have hv := Set.subset_inter T.on_circle h
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp T.card_vertices
  simp only [he, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
    Set.singleton_subset_iff] at hv
  exact (Disk.eq_or_eq_of_mem_circles hne hab hv.1 hv.2.1 hv.2.2).elim hac.symm hbc.symm

namespace DelaunayTriangulation

variable {S : Finset Pt} (D : DelaunayTriangulation S)
  {T : Triangle} {O O' : Disk} {p : Pt}

def circumdisks : Finset Disk := by
  classical
  exact D.triangles.image Triangle.circumdisk

theorem mem_circumdisks :
    O ∈ D.circumdisks ↔ ∃ T ∈ D.triangles, T.circumdisk = O := by
  classical
  exact Finset.mem_image

theorem circumdisk_mem (hT : T ∈ D.triangles) : T.circumdisk ∈ D.circumdisks :=
  D.mem_circumdisks.mpr ⟨T, hT, rfl⟩

theorem vertices_subset_boundarySites (hT : T ∈ D.triangles) :
    (T.vertices : Set Pt) ⊆ T.circumdisk.boundarySites S :=
  fun _ hp => ⟨D.vertices_subset T hT hp, T.on_circle hp⟩

theorem noncollinear_boundarySites (hO : O ∈ D.circumdisks) :
    ¬Collinear ℝ (O.boundarySites S) := by
  obtain ⟨T, hT, rfl⟩ := D.mem_circumdisks.mp hO
  exact fun h => T.noncollinear (h.subset (D.vertices_subset_boundarySites hT))

theorem region_subset_face (hT : T ∈ D.triangles) : T.region ⊆ T.circumdisk.face S :=
  convexHull_mono (D.vertices_subset_boundarySites hT)

theorem face_cover (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    ∃ O ∈ D.circumdisks, p ∈ O.face S := by
  obtain ⟨T, hT, ht⟩ := D.cover p hp
  exact ⟨_, D.circumdisk_mem hT, D.region_subset_face hT ht⟩

theorem iUnion_faces :
    (⋃ O ∈ D.circumdisks, O.face S) = convexHull ℝ (S : Set Pt) := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset_iff.mpr fun O _ => O.face_subset_hull S) ?_
  intro p hp
  simpa only [Set.mem_iUnion, exists_prop] using D.face_cover hp

theorem power_nonneg_of_mem_circumdisks (hO : O ∈ D.circumdisks) (hp : p ∈ S) :
    0 ≤ O.power p := by
  obtain ⟨T, hT, rfl⟩ := D.mem_circumdisks.mp hO
  exact D.power_nonneg hT hp

theorem mem_face_iff_of_mem_site (hO : O ∈ D.circumdisks) (hp : p ∈ S) :
    p ∈ O.face S ↔ p ∈ O.circle := by
  refine ⟨fun hf => ?_, fun hc => O.boundarySites_subset_face S ⟨hp, hc⟩⟩
  exact (O.power_eq_zero_iff p).mp
    (((O.power_nonpos_iff p).mpr (O.face_subset_closedDisk S hf)).antisymm
      (D.power_nonneg_of_mem_circumdisks hO hp))

theorem sites_inter_face (hO : O ∈ D.circumdisks) :
    (S : Set Pt) ∩ O.face S = O.boundarySites S := by
  ext p
  exact and_congr_right (D.mem_face_iff_of_mem_site hO)

theorem region_subset_face_iff (hT : T ∈ D.triangles) (hO : O ∈ D.circumdisks) :
    T.region ⊆ O.face S ↔ T.circumdisk = O := by
  constructor
  · intro h
    apply T.circumdisk_eq_of_vertices_subset_circle
    intro p hp
    exact (D.mem_face_iff_of_mem_site hO (D.vertices_subset T hT hp)).mp
      (h (T.vertex_mem_region hp))
  · rintro rfl
    exact D.region_subset_face hT

theorem face_subset_face_iff (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks) :
    O.face S ⊆ O'.face S ↔ O = O' := by
  obtain ⟨T, hT, rfl⟩ := D.mem_circumdisks.mp hO
  exact ⟨fun h => (D.region_subset_face_iff hT hO').mp ((D.region_subset_face hT).trans h),
    fun h => h ▸ Set.Subset.rfl⟩

theorem face_eq_face_iff (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks) :
    O.face S = O'.face S ↔ O = O' :=
  ⟨fun h => (D.face_subset_face_iff hO hO').mp h.subset, fun h => h ▸ rfl⟩

theorem power_le_on_face (hO' : O' ∈ D.circumdisks) (hp : p ∈ O.face S) :
    O.power p ≤ O'.power p := by
  have h : O.boundarySites S ⊆ {q | O.power q ≤ O'.power q} := by
    intro q hq
    exact ((O.power_eq_zero_iff q).mpr hq.2).le.trans
      (D.power_nonneg_of_mem_circumdisks hO' hq.1)
  exact convexHull_min h (O.convex_power_le O') hp

theorem power_eq_of_mem_faces (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks)
    (hp : p ∈ O.face S) (hp' : p ∈ O'.face S) : O.power p = O'.power p :=
  (D.power_le_on_face hO' hp).antisymm (D.power_le_on_face hO hp')

theorem isExposed_face_power_eq (O : Disk) (hO' : O' ∈ D.circumdisks) :
    IsExposed ℝ (O.face S) (O.face S ∩ {p | O.power p = O'.power p}) := by
  simpa only [Disk.powerDiff_apply, sub_eq_zero] using
    ChainReduction.isExposed_zero_of_nonpos (A := O.face S) (O.powerDiff O')
      (fun _ hp => sub_nonpos.mpr (D.power_le_on_face hO' hp))

theorem face_inter_power_eq (O : Disk) (hO' : O' ∈ D.circumdisks) :
    O.face S ∩ {p | O.power p = O'.power p} =
      convexHull ℝ (O.boundarySites S ∩ O'.boundarySites S) := by
  have he := D.isExposed_face_power_eq O hO'
  have hcut := ChainReduction.convexHull_inter_of_isExtreme (O.convex_face S)
    (he.convex (O.convex_face S)) he.isExtreme (O.boundarySites_subset_face S)
  refine (Set.inter_eq_self_of_subset_right he.subset).symm.trans (hcut.trans ?_)
  congr 1
  ext p
  refine and_congr_right fun hp => ?_
  have h0 := (O.power_eq_zero_iff p).mpr hp.2
  exact ⟨fun h => ⟨hp.1, (O'.power_eq_zero_iff p).mp (h.2.symm.trans h0)⟩,
    fun h => ⟨O.boundarySites_subset_face S hp, h0.trans ((O'.power_eq_zero_iff p).mpr h.2).symm⟩⟩

theorem face_inter_face (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks) :
    O.face S ∩ O'.face S = convexHull ℝ (O.boundarySites S ∩ O'.boundarySites S) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rw [← D.face_inter_power_eq O hO']
  exact fun _ hp => ⟨hp.1, D.power_eq_of_mem_faces hO hO' hp.1 hp.2⟩

theorem face_inter_face_eq_power_eq (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks) :
    O.face S ∩ O'.face S = O.face S ∩ {p | O.power p = O'.power p} :=
  (D.face_inter_face hO hO').trans (D.face_inter_power_eq O hO').symm

theorem isExposed_face_inter_face (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks) :
    IsExposed ℝ (O.face S) (O.face S ∩ O'.face S) := by
  rw [D.face_inter_face_eq_power_eq hO hO']
  exact D.isExposed_face_power_eq O hO'

theorem face_inter_face_nonempty_iff (hO : O ∈ D.circumdisks) (hO' : O' ∈ D.circumdisks) :
    (O.face S ∩ O'.face S).Nonempty ↔ (O.boundarySites S ∩ O'.boundarySites S).Nonempty := by
  rw [D.face_inter_face hO hO', convexHull_nonempty_iff]

theorem mem_face_iff_power_min (hO : O ∈ D.circumdisks) (hp : p ∈ convexHull ℝ (S : Set Pt)) :
    p ∈ O.face S ↔ ∀ O' ∈ D.circumdisks, O.power p ≤ O'.power p := by
  refine ⟨fun hf _ hO' => D.power_le_on_face hO' hf, fun hmin => ?_⟩
  obtain ⟨O', hO', hp'⟩ := D.face_cover hp
  have h : p ∈ O'.face S ∩ O.face S := by
    rw [D.face_inter_face_eq_power_eq hO' hO]
    exact ⟨hp', (D.power_le_on_face hO hp').antisymm (hmin O' hO')⟩
  exact h.2

end DelaunayTriangulation
end DelaunayChains
