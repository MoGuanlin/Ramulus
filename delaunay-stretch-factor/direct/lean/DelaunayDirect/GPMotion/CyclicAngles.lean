module

public import DelaunayDirect.GPMotion.EdgeIncidence
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Angle.Sphere

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry LiftPlane
open scoped Real

open scoped Module.Oriented.Arbitrary in
theorem angle_add_angle_eq_pi_of_cospherical {a b c d : Pt} (hac : a ≠ c)
    (hop : (line[ℝ, a, c]).SOppSide b d) (hs : Cospherical ({a, b, d, c} : Set Pt)) :
    ∠ a b c + ∠ a d c = π := by
  have : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩
  have ha := left_mem_affineSpan_pair ℝ a c
  have hc := right_mem_affineSpan_pair ℝ a c
  have hab : a ≠ b := fun e => hop.left_notMem (e ▸ ha)
  have hcb : c ≠ b := fun e => hop.left_notMem (e ▸ hc)
  have had : a ≠ d := fun e => hop.right_notMem (e ▸ ha)
  have hcd : c ≠ d := fun e => hop.right_notMem (e ▸ hc)
  have hdbl := hs.two_zsmul_oangle_eq hab.symm hcb.symm had.symm hcd.symm
  rw [angle_eq_abs_oangle_toReal hab hcb, angle_comm a d c,
    angle_eq_abs_oangle_toReal hcd had]
  refine Real.Angle.abs_toReal_add_abs_toReal_eq_pi_of_two_zsmul_add_eq_zero_of_sign_eq ?_ ?_ ?_
  · rw [oangle_rev a d c, smul_add, smul_neg, hdbl, add_neg_cancel]
  · rw [oangle_rev a d c, Real.Angle.sign_neg, hop.oangle_sign_eq_neg ha hc, neg_neg]
  · rw [Real.Angle.sign_ne_zero_iff, oangle_ne_zero_and_ne_pi_iff_affineIndependent]
    exact affineIndependent_of_ne_of_mem_of_notMem_of_mem hac ha hop.left_notMem hc

variable {S : Finset Pt} {D : DelaunayTriangulation S} {u v : S}
    {T U : Triangle} {b d : Pt}

theorem trianglePlane_eq_iff_cospherical :
    trianglePlane T = trianglePlane U ↔ Cospherical ((T.vertices : Set Pt) ∪ U.vertices) := by
  constructor
  · intro hp
    have hsub : (T.vertices : Set Pt) ∪ U.vertices ⊆ T.circumdisk.circle := by
      refine Set.union_subset T.on_circle ?_
      rw [circumdisk_eq_of_trianglePlane_eq hp]
      exact U.on_circle
    exact ⟨T.circumdisk.center, T.circumdisk.radius, fun _ hx => hsub hx⟩
  · rintro ⟨c, r, he⟩
    let A := (T.vertices : Set Pt) ∪ U.vertices
    have hA : A ⊆ (radial c r).contacts A := by
      intro x hx
      exact ⟨hx, by rw [eq_comm, ← sub_eq_zero, radial_slack, he x hx, sub_self]⟩
    exact (eq_trianglePlane_of_vertices_subset (T := T) (Set.union_subset_iff.mp hA).1).symm.trans
      (eq_trianglePlane_of_vertices_subset (Set.union_subset_iff.mp hA).2)

namespace IncidentTriangle

variable (h : IncidentTriangle D u v T b) (k : IncidentTriangle D u v U d)

include h in
theorem adj : D.graph.Adj u v := ⟨h.ne, T, h.mem, h.left, h.right⟩

include h in
theorem symm : IncidentTriangle D v u T b :=
  ⟨h.mem, by rw [h.vertices, Set.pair_comm u.val v.val]⟩

include h k

theorem vertices_union :
    (T.vertices : Set Pt) ∪ U.vertices = {u.val, b, d, v.val} := by
  rw [h.vertices, k.vertices]
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem common_empty_circle (hp : trianglePlane T = trianglePlane U) :
    T.circumdisk = U.circumdisk ∧ ({u.val, b, d, v.val} : Set Pt) ⊆ T.circumdisk.circle ∧
      ∀ p ∈ S, p ∉ T.circumdisk.openDisk := by
  have he := circumdisk_eq_of_trianglePlane_eq hp
  refine ⟨he, ?_, D.empty_disk T h.mem⟩
  rw [← h.vertices_union k]
  exact Set.union_subset T.on_circle (he.symm ▸ U.on_circle)

theorem cospherical_iff_trianglePlane_eq :
    Cospherical ({u.val, b, d, v.val} : Set Pt) ↔ trianglePlane T = trianglePlane U := by
  rw [← h.vertices_union k, trianglePlane_eq_iff_cospherical]

theorem angle_add_angle_eq_pi (hne : T ≠ U) (hp : trianglePlane T = trianglePlane U) :
    ∠ u.val b v.val + ∠ u.val d v.val = π :=
  angle_add_angle_eq_pi_of_cospherical (Subtype.val_injective.ne h.ne) (h.sOppSide_of_ne k hne)
    ((h.cospherical_iff_trianglePlane_eq k).mpr hp)

theorem optionalGraph_adj_iff_trianglePlane_eq (hne : T ≠ U) :
    (optionalGraph D).Adj u v ↔ trianglePlane T = trianglePlane U := by
  refine ⟨fun ho => trianglePlane_eq_of_optionalGraph_adj D ho h.mem h.left h.right
    k.mem k.left k.right, fun hp => ?_⟩
  have hL := (trianglePlane_mem_polygonPlanes_iff (T := T)
    (Finset.coe_subset.mpr (D.vertices_subset T h.mem))).mpr (D.empty_disk T h.mem)
  have hsub := (triangle_support D h.mem).2
  have hd : d ∈ (trianglePlane T).contacts S := by
    rw [hp]
    exact (triangle_support D k.mem).2 k.third
  exact (optionalGraph_adj_iff_isDiagonal_of_contacts D h.adj hL (hsub h.left)
    (hsub h.right)).mpr ⟨hL, Subtype.val_injective.ne h.ne, hsub h.left, hsub h.right,
      b, hsub h.third, d, hd, h.sOppSide_of_ne k hne⟩

theorem forcedGraph_adj_iff_trianglePlane_ne (hne : T ≠ U) :
    (forcedGraph (Subtype.val : S → Pt)).Adj u v ↔ trianglePlane T ≠ trianglePlane U := by
  rw [ne_eq, ← h.optionalGraph_adj_iff_trianglePlane_eq k hne, optionalGraph_adj_iff,
    and_iff_right h.adj, not_not]

theorem not_cospherical_of_forcedGraph_adj (hne : T ≠ U)
    (hg : (forcedGraph (Subtype.val : S → Pt)).Adj u v) :
    ¬Cospherical ({u.val, b, d, v.val} : Set Pt) :=
  mt (h.cospherical_iff_trianglePlane_eq k).mp
    ((h.forcedGraph_adj_iff_trianglePlane_ne k hne).mp hg)

end IncidentTriangle

theorem exists_cyclic_pair_of_optionalGraph_adj (D : DelaunayTriangulation S)
    (ho : (optionalGraph D).Adj u v) :
    ∃ T U b d, IncidentTriangle D u v T b ∧ IncidentTriangle D u v U d ∧ T ≠ U ∧
      (openSegment ℝ u.val v.val ∩ openSegment ℝ b d).Nonempty ∧
      T.circumdisk = U.circumdisk ∧ ({u.val, b, d, v.val} : Set Pt) ⊆ T.circumdisk.circle ∧
      (∀ p ∈ S, p ∉ T.circumdisk.openDisk) ∧ ∠ u.val b v.val + ∠ u.val d v.val = π := by
  obtain ⟨T, U, b, d, h, k, hne, _, _, hp, hx⟩ :=
    exists_two_incidentTriangles_of_optionalGraph_adj D ho
  obtain ⟨he, hc, hem⟩ := h.common_empty_circle k hp
  exact ⟨T, U, b, d, h, k, hne, hx, he, hc, hem, h.angle_add_angle_eq_pi k hne hp⟩

theorem exists_two_incidentTriangles_of_internal_forcedGraph_adj (D : DelaunayTriangulation S)
    (hg : (forcedGraph (Subtype.val : S → Pt)).Adj u v)
    (hm : midpoint ℝ u.val v.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∃ T U b d, IncidentTriangle D u v T b ∧ IncidentTriangle D u v U d ∧ T ≠ U ∧
      (incidentTriangles D u v : Set Triangle) = {T, U} ∧ (line[ℝ, u.val, v.val]).SOppSide b d ∧
      trianglePlane T ≠ trianglePlane U ∧ ¬Cospherical ({u.val, b, d, v.val} : Set Pt) := by
  obtain ⟨T, U, b, d, h, k, hne, he, hop⟩ := exists_two_incidentTriangles D (forcedGraph_le D hg) hm
  exact ⟨T, U, b, d, h, k, hne, he, hop, (h.forcedGraph_adj_iff_trianglePlane_ne k hne).mp hg,
    h.not_cospherical_of_forcedGraph_adj k hne hg⟩

def oppositeSites (D : DelaunayTriangulation S) (u v : S) : Finset S :=
  (Set.toFinite {w : S | ∃ T, IncidentTriangle D u v T w.val}).toFinset

@[simp] theorem mem_oppositeSites {w : S} :
    w ∈ oppositeSites D u v ↔ ∃ T, IncidentTriangle D u v T w.val :=
  Set.Finite.mem_toFinset _

theorem oppositeSites_comm (D : DelaunayTriangulation S) (u v : S) :
    oppositeSites D u v = oppositeSites D v u := by
  ext w
  rw [mem_oppositeSites, mem_oppositeSites]
  exact exists_congr fun _ => ⟨IncidentTriangle.symm, IncidentTriangle.symm⟩

def oppositeAngleSum (D : DelaunayTriangulation S) (u v : S) (p : S → Pt) : ℝ :=
  ∑ w ∈ oppositeSites D u v, ∠ (p u) (p w) (p v)

theorem oppositeAngleSum_comm (D : DelaunayTriangulation S) (u v : S) :
    oppositeAngleSum D u v = oppositeAngleSum D v u := by
  funext p
  rw [oppositeAngleSum, oppositeAngleSum, oppositeSites_comm D u v]
  exact Finset.sum_congr rfl fun _ _ => angle_comm _ _ _

namespace IncidentTriangle

variable (h : IncidentTriangle D u v T b)
include h

def thirdSite : S := ⟨b, D.vertices_subset T h.mem h.third⟩

theorem thirdSite_mem : h.thirdSite ∈ oppositeSites D u v :=
  mem_oppositeSites.mpr ⟨T, h⟩

theorem third_eq (k : IncidentTriangle D u v T d) : b = d := by
  have hb : b ∈ ({d, u.val, v.val} : Set Pt) := k.vertices.subset h.third
  simpa [ne₁₂_of_not_collinear h.noncollinear, ne₁₃_of_not_collinear h.noncollinear] using hb

theorem oppositeAngleSum_of_boundary
    (hm : midpoint ℝ u.val v.val ∉ interior (convexHull ℝ (S : Set Pt))) (p : S → Pt) :
    oppositeAngleSum D u v p = ∠ (p u) (p h.thirdSite) (p v) := by
  have hc := card_incidentTriangles_eq_one D h.adj hm
  have he : oppositeSites D u v = {h.thirdSite} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨h.thirdSite_mem, fun w hw => ?_⟩
    obtain ⟨U, k⟩ := mem_oppositeSites.mp hw
    have he := Finset.card_le_one_iff.mp hc.le k.incident h.incident
    subst U
    exact Subtype.ext (k.third_eq h)
  rw [oppositeAngleSum, he, Finset.sum_singleton]

theorem oppositeAngleSum_of_ne (k : IncidentTriangle D u v U d) (hne : T ≠ U) (p : S → Pt) :
    oppositeAngleSum D u v p =
      ∠ (p u) (p h.thirdSite) (p v) + ∠ (p u) (p k.thirdSite) (p v) := by
  classical
  obtain ⟨_, _, hw⟩ := (h.sOppSide_of_ne k hne).exists_sbtw
  have hbd : h.thirdSite ≠ k.thirdSite := fun he => hw.left_ne_right (congrArg Subtype.val he)
  have he : oppositeSites D u v = {h.thirdSite, k.thirdSite} := by
    ext w
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨V, l⟩ := mem_oppositeSites.mp hm
      have hv := (h.incidentTriangles_eq_pair k hne).subset l.incident
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact Or.inl (Subtype.ext (l.third_eq h))
      · exact Or.inr (Subtype.ext (l.third_eq k))
    · rintro (rfl | rfl)
      · exact h.thirdSite_mem
      · exact k.thirdSite_mem
  rw [oppositeAngleSum, he, Finset.sum_pair hbd]

end IncidentTriangle

theorem oppositeAngleSum_eq_pi_of_optionalGraph_adj (D : DelaunayTriangulation S)
    (ho : (optionalGraph D).Adj u v) :
    oppositeAngleSum D u v Subtype.val = π := by
  obtain ⟨_, _, _, _, h, k, hne, _, _, _, _, ha⟩ := exists_cyclic_pair_of_optionalGraph_adj D ho
  rw [h.oppositeAngleSum_of_ne k hne]
  exact ha

end DelaunayDirect.GPMotion
