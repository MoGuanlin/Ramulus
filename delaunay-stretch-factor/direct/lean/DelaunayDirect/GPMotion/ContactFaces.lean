module

public import DelaunayDirect.GPMotion.PolygonCover
public import Mathlib.Analysis.Convex.Exposed

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

variable {S A : Set Pt} {p q x : Pt}

namespace LiftPlane

variable {L M : LiftPlane}

def contactHull (L : LiftPlane) (S : Set Pt) : Set Pt := convexHull ℝ (L.contacts S)

theorem mem_contactHull_iff_eval_eq (hL : L.Below S) (hM : M.Below S)
    (hA : A ⊆ L.contacts S) (hx : x ∈ convexHull ℝ A) :
    x ∈ M.contactHull S ↔ M.eval x = L.eval x := by
  obtain ⟨hle, he⟩ := compare_on_hull hA hM hx
  exact ⟨fun hx' => hle.antisymm (compare_on_hull (Set.Subset.refl _) hL hx').1,
    fun h => convexHull_mono Set.inter_subset_right (he h)⟩

theorem isExposed_inter_contactHull (hL : L.Below S) (hM : M.Below S)
    (hA : A ⊆ L.contacts S) :
    IsExposed ℝ (convexHull ℝ A) (convexHull ℝ A ∩ M.contactHull S) := by
  rintro ⟨z, hz, hz'⟩
  let f : StrongDual ℝ Pt := (2 : ℝ) • (innerSL ℝ M.c - innerSL ℝ L.c)
  have diff (u : Pt) : M.eval u - L.eval u = f u + (M.a - L.a) := by
    rw [eval, eval, add_sub_add_comm, ← mul_sub]
    rfl
  have le (u v : Pt) : f u ≤ f v ↔ M.eval u - L.eval u ≤ M.eval v - L.eval v := by
    rw [diff, diff, add_le_add_iff_right]
  have bound (u) (hu : u ∈ convexHull ℝ A) : M.eval u - L.eval u ≤ 0 :=
    sub_nonpos.mpr (compare_on_hull hA hM hu).1
  refine ⟨f, Set.ext fun u => and_congr_right fun hu => ?_⟩
  rw [mem_contactHull_iff_eval_eq hL hM hA hu, ← sub_eq_zero]
  constructor
  · exact fun he v hv => (le v u).mpr ((bound v hv).trans_eq he.symm)
  · intro hmax
    have h := (le z u).mp (hmax z hz)
    rw [(mem_contactHull_iff_eval_eq hL hM hA hz).mp hz', sub_self] at h
    exact (bound u hu).antisymm h

theorem common_exposed_face (hL : L.Below S) (hM : M.Below S) :
    IsExposed ℝ (L.contactHull S) (L.contactHull S ∩ M.contactHull S) ∧
    IsExposed ℝ (M.contactHull S) (L.contactHull S ∩ M.contactHull S) := by
  refine ⟨isExposed_inter_contactHull hL hM (Set.Subset.refl _), ?_⟩
  rw [Set.inter_comm]
  exact isExposed_inter_contactHull hM hL (Set.Subset.refl _)

theorem site_mem_exposedPoints (hL : L.Below S) (hA : A ⊆ L.contacts S)
    (hp : p ∈ S) (hx : p ∈ convexHull ℝ A) : p ∈ (convexHull ℝ A).exposedPoints ℝ := by
  obtain ⟨hT, ht⟩ := tangent S hp
  have hf := isExposed_inter_contactHull hL hT hA
  rw [contactHull, ht, convexHull_singleton, Set.inter_singleton_of_mem hx] at hf
  exact mem_exposedPoints_iff_exposed_singleton.mpr hf

theorem site_mem_convexHull_iff (hL : L.Below S) (hA : A ⊆ L.contacts S) (hp : p ∈ S) :
    p ∈ convexHull ℝ A ↔ p ∈ A :=
  ⟨fun hx => extremePoints_convexHull_subset (exposedPoints_subset_extremePoints
    (site_mem_exposedPoints hL hA hp hx)), fun ha => subset_convexHull ℝ A ha⟩

theorem exposedPoints_contactHull (hL : L.Below S) :
    (L.contactHull S).exposedPoints ℝ = L.contacts S := by
  refine Set.Subset.antisymm
    (exposedPoints_subset_extremePoints.trans extremePoints_convexHull_subset) ?_
  exact fun _ hp => site_mem_exposedPoints hL (Set.Subset.refl _) hp.1
    (subset_convexHull ℝ _ hp)

theorem extremePoints_contactHull (hL : L.Below S) :
    (L.contactHull S).extremePoints ℝ = L.contacts S :=
  Set.Subset.antisymm extremePoints_convexHull_subset
    ((exposedPoints_contactHull hL).symm.subset.trans exposedPoints_subset_extremePoints)

theorem site_notMem_openSegment (hL : L.Below S) (hp : p ∈ L.contacts S)
    (hq : q ∈ L.contacts S) (hpq : p ≠ q) (hx : x ∈ S) : x ∉ openSegment ℝ p q := by
  intro h
  have hp' := subset_convexHull ℝ _ hp
  have hq' := subset_convexHull ℝ _ hq
  have hx' := (convex_convexHull ℝ _).openSegment_subset hp' hq' h
  have he := exposedPoints_subset_extremePoints
    (site_mem_exposedPoints hL (Set.Subset.refl _) hx hx')
  obtain ⟨hpx, hqx⟩ := (mem_extremePoints.mp he).2 p hp' q hq' h
  exact hpq (hpx.trans hqx.symm)

theorem eq_of_contactHull_subset (hL : L ∈ polygonPlanes S) (hM : M.Below S)
    (hsub : L.contactHull S ⊆ M.contactHull S) : L = M := by
  have common {z} (hz : z ∈ L.contacts S) : z ∈ L.contacts S ∩ M.contacts S :=
    ⟨hz, (site_mem_convexHull_iff hM (Set.Subset.refl _) hz.1).mp
      (hsub (subset_convexHull ℝ _ hz))⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hL.2
  exact eq_of_three_contacts hL.1 hM (common ha) (common hb) (common hc) hab hac hbc

structure IsSide (L : LiftPlane) (S : Set Pt) (p q : Pt) : Prop where
  polygon : L ∈ polygonPlanes S
  ne : p ≠ q
  left : p ∈ L.contacts S
  right : q ∈ L.contacts S
  exposed : IsExposed ℝ (L.contactHull S) (segment ℝ p q)

theorem contacts_inter_eq_pair (hL : L.Below S) (hM : M.Below S) (hne : L ≠ M)
    (hp : p ∈ L.contacts S ∩ M.contacts S) (hq : q ∈ L.contacts S ∩ M.contacts S)
    (hpq : p ≠ q) : L.contacts S ∩ M.contacts S = {p, q} := by
  refine Set.Subset.antisymm (Set.subset_pair_iff.mpr ?_) (Set.pair_subset hp hq)
  intro z hz
  by_contra h
  obtain ⟨hzp, hzq⟩ := not_or.mp h
  exact hne (eq_of_three_contacts hL hM hp hq hz hpq (Ne.symm hzp) (Ne.symm hzq))

theorem contactHull_inter_eq_segment (hL : L.Below S) (hM : M.Below S)
    (hpair : L.contacts S ∩ M.contacts S = {p, q}) :
    L.contactHull S ∩ M.contactHull S = segment ℝ p q := by
  rw [contactHull, contactHull, hull_inter_contacts hL hM (Set.Subset.refl _),
    hpair, convexHull_pair]

theorem isSide_of_common_pair (hL : L ∈ polygonPlanes S) (hM : M.Below S)
    (hpq : p ≠ q) (hpair : L.contacts S ∩ M.contacts S = {p, q}) : L.IsSide S p q := by
  obtain ⟨hp, hq⟩ := Set.pair_subset_iff.mp hpair.symm.subset
  have hf := (common_exposed_face hL.1 hM).1
  rw [contactHull_inter_eq_segment hL.1 hM hpair] at hf
  exact ⟨hL, hpq, hp.1, hq.1, hf⟩

theorem contactHull_inter_cases (hL : L ∈ polygonPlanes S) (hM : M ∈ polygonPlanes S)
    (hne : L ≠ M) :
    L.contactHull S ∩ M.contactHull S = ∅ ∨
    (∃ p ∈ L.contacts S ∩ M.contacts S, L.contactHull S ∩ M.contactHull S = {p}) ∨
    ∃ p q, L.IsSide S p q ∧ M.IsSide S p q ∧
      L.contactHull S ∩ M.contactHull S = segment ℝ p q := by
  rcases (L.contacts S ∩ M.contacts S).subsingleton_or_nontrivial with hs | ⟨p, hp, q, hq, hpq⟩
  · have he : L.contactHull S ∩ M.contactHull S = convexHull ℝ (L.contacts S ∩ M.contacts S) :=
      hull_inter_contacts hL.1 hM.1 (Set.Subset.refl _)
    rcases hs.eq_empty_or_singleton with h | ⟨p, h⟩
    · exact Or.inl (by rw [he, h, convexHull_empty])
    · exact Or.inr (Or.inl ⟨p, h.symm.subset (Set.mem_singleton p),
        by rw [he, h, convexHull_singleton]⟩)
  · have hpair := contacts_inter_eq_pair hL.1 hM.1 hne hp hq hpq
    exact Or.inr (Or.inr ⟨p, q, isSide_of_common_pair hL hM.1 hpq hpair,
      isSide_of_common_pair hM hL.1 hpq ((Set.inter_comm _ _).trans hpair),
      contactHull_inter_eq_segment hL.1 hM.1 hpair⟩)

end LiftPlane

theorem exists_polygon_vertex (hS : S.Finite) (hnc : ¬Collinear ℝ S) (hp : p ∈ S) :
    ∃ L ∈ polygonPlanes S, p ∈ L.contacts S ∧ p ∈ (L.contactHull S).exposedPoints ℝ := by
  obtain ⟨L, hL, hx⟩ := exists_polygonPlane hS hnc (subset_convexHull ℝ _ hp)
  have h := (LiftPlane.site_mem_convexHull_iff hL.1 (Set.Subset.refl _) hp).mp hx
  exact ⟨L, hL, h, (LiftPlane.exposedPoints_contactHull hL.1).symm.subset h⟩

end DelaunayDirect.GPMotion
