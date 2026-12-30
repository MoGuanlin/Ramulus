module

public import DelaunayDirect.GPMotion.SectorAngles
import Mathlib.Tactic.Choose

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry Filter Topology
open scoped Classical Real CoordinatePlane

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T U : Triangle}
    {i j u v : S} {b d r : Pt} {s : SignType}

def fanEndpoints (D : DelaunayTriangulation S) (i : S) (s : SignType) : Finset S :=
  Finset.univ.filter fun j => ∃ T b, IncidentTriangle D i j T b ∧ (∡ j.val i.val b).sign = s

theorem mem_fanEndpoints :
    j ∈ fanEndpoints D i s ↔ ∃ T b, IncidentTriangle D i j T b ∧ (∡ j.val i.val b).sign = s := by
  simp only [fanEndpoints, Finset.mem_filter, Finset.mem_univ, true_and]

theorem IncidentTriangle.endpoint_sign_eq_neg (h : IncidentTriangle D i j T b)
    (k : IncidentTriangle D i j U d) (hne : T ≠ U) :
    (∡ j.val i.val d).sign = -(∡ j.val i.val b).sign := by
  rw [← oangle_rotate_sign j.val i.val d, ← oangle_rotate_sign j.val i.val b]
  exact (h.sOppSide_of_ne k hne).oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ _ _)
    (right_mem_affineSpan_pair ℝ _ _)

theorem IncidentTriangle.eq_of_endpoint_sign (h : IncidentTriangle D u v T i.val)
    (k : IncidentTriangle D i j T b) (he : (∡ j.val i.val b).sign = (∡ u.val i.val v.val).sign) :
    j = u := by
  have hj : j = i ∨ j = u ∨ j = v := by
    simpa [h.vertices] using (show j.val ∈ (T.vertices : Set Pt) from k.right)
  rcases hj with rfl | rfl | rfl
  · exact (k.ne rfl).elim
  · rfl
  rw [k.third_eq h.symm.rotate, oangle_rev u.val, Real.Angle.sign_neg,
    SignType.neg_eq_self_iff] at he
  exact (h.oangle_sign_ne_zero he).elim

theorem sum_fanEndpoints {M : Type*} [AddCommMonoid M] {u v : Triangle → S}
    (h : ∀ T ∈ vertexTriangles D i, IncidentTriangle D (u T) (v T) T i.val ∧
      (∡ (u T).val i.val (v T).val).sign = s) (f : S → M) :
    ∑ T ∈ vertexTriangles D i, f (u T) = ∑ j ∈ fanEndpoints D i s, f j := by
  refine Finset.sum_bij (fun T _ => u T) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T hT
    exact mem_fanEndpoints.mpr ⟨T, _, (h T hT).1.rotate, (h T hT).2⟩
  · intro T hT U hU he
    obtain ⟨ht, hst⟩ := h T hT
    obtain ⟨hu, hsu⟩ := h U hU
    have k := ht.rotate
    rw [he] at k hst
    by_contra hne
    have hn := k.endpoint_sign_eq_neg hu.rotate hne
    rw [hst, hsu, SignType.self_eq_neg_iff] at hn
    exact hu.oangle_sign_ne_zero (hsu.trans hn)
  · intro j hj
    obtain ⟨T, b, k, hk⟩ := mem_fanEndpoints.mp hj
    have hT := mem_vertexTriangles.mpr ⟨k.mem, k.left⟩
    exact ⟨T, hT, ((h T hT).1.eq_of_endpoint_sign k (hk.trans (h T hT).2.symm)).symm⟩

private theorem ordered_sectors (D : DelaunayTriangulation S) (i : S) :
    ∃ u v : Triangle → S,
      (∀ T ∈ vertexTriangles D i, IncidentTriangle D (u T) (v T) T i.val ∧
        (∡ (u T).val i.val (v T).val).sign = 1) ∧
      (∀ T ∈ vertexTriangles D i, IncidentTriangle D (v T) (u T) T i.val ∧
        (∡ (v T).val i.val (u T).val).sign = -1) := by
  have : Nonempty S := ⟨i⟩
  have hex := fun T (hT : T ∈ vertexTriangles D i) => exists_positive_sector hT
  choose! u v h using hex
  refine ⟨u, v, h, fun T hT => ⟨(h T hT).1.symm, ?_⟩⟩
  rw [oangle_rev, Real.Angle.sign_neg, (h T hT).2]

theorem card_fanEndpoints (D : DelaunayTriangulation S) (i : S) (hs : s ≠ 0) :
    (fanEndpoints D i s).card = (vertexTriangles D i).card := by
  obtain ⟨_, _, h, rev⟩ := ordered_sectors D i
  rcases s.trichotomy with rfl | hz | rfl
  · simpa using (sum_fanEndpoints rev (fun _ => (1 : ℕ))).symm
  · exact (hs hz).elim
  · simpa using (sum_fanEndpoints h (fun _ => (1 : ℕ))).symm

theorem union_fanEndpoints (D : DelaunayTriangulation S) (i : S) :
    fanEndpoints D i 1 ∪ fanEndpoints D i (-1) = D.graph.neighborFinset i := by
  ext j
  rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, mem_fanEndpoints, mem_fanEndpoints]
  constructor
  · rintro (⟨_, _, h, _⟩ | ⟨_, _, h, _⟩) <;> exact h.adj
  · intro hj
    obtain ⟨T, b, h⟩ := exists_incidentTriangle_of_adj D hj
    rcases (∡ j.val i.val b).sign.trichotomy with hs | hs | hs
    · exact Or.inr ⟨T, b, h, hs⟩
    · rw [← oangle_rotate_sign j.val i.val b] at hs
      exact (h.oangle_sign_ne_zero hs).elim
    · exact Or.inl ⟨T, b, h, hs⟩

theorem mem_neg_fanEndpoints_iff (hj : j ∈ fanEndpoints D i s) :
    j ∈ fanEndpoints D i (-s) ↔ midpoint ℝ i.val j.val ∈ interior (convexHull ℝ (S : Set Pt)) := by
  obtain ⟨T, b, h, hs⟩ := mem_fanEndpoints.mp hj
  constructor
  · intro hj'
    obtain ⟨U, d, k, hk⟩ := mem_fanEndpoints.mp hj'
    by_contra hm
    have hc := card_incidentTriangles_eq_one D h.adj hm
    have he := Finset.card_le_one_iff.mp hc.le h.incident k.incident
    subst U
    rw [k.third_eq h, hs, SignType.self_eq_neg_iff] at hk
    rw [← oangle_rotate_sign j.val i.val b] at hs
    exact h.oangle_sign_ne_zero (hs.trans hk)
  · intro hm
    obtain ⟨U, hU, hne⟩ := h.exists_other hm
    obtain ⟨d, k⟩ := exists_incidentTriangle h.ne hU
    exact mem_fanEndpoints.mpr ⟨U, d, k, by rw [h.endpoint_sign_eq_neg k hne, hs]⟩

theorem fanEndpoints_eq_of_interior (D : DelaunayTriangulation S)
    (hi : i.val ∈ interior (convexHull ℝ (S : Set Pt))) (s : SignType) :
    fanEndpoints D i s = fanEndpoints D i (-s) := by
  have step (t : SignType) : fanEndpoints D i t ⊆ fanEndpoints D i (-t) := by
    intro j hj
    exact (mem_neg_fanEndpoints_iff hj).mpr
      ((convex_convexHull ℝ _).openSegment_interior_self_subset_interior hi
        (subset_convexHull ℝ _ j.property) (midpoint_mem_openSegment _ _))
  exact Finset.Subset.antisymm (step s) (by simpa only [neg_neg] using step (-s))

theorem FanReference.eventually_vertexAngleSum (hr : FanReference D i r) :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), vertexAngleSum D i p =
      (∑ j ∈ fanEndpoints D i (-1), fanArg r (p j - p i)) -
      (∑ j ∈ fanEndpoints D i 1, fanArg r (p j - p i)) +
      ∑ T ∈ vertexTriangles D i, if -r ∈ interior (vertexSector T i) then 2 * π else 0 := by
  obtain ⟨u, v, h, rev⟩ := ordered_sectors D i
  have he : ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), ∀ T ∈ vertexTriangles D i,
      triangleAngleAt T i p =
        fanArg r (p (v T) - p i) - fanArg r (p (u T) - p i) +
          if -r ∈ interior (vertexSector T i) then 2 * π else 0 :=
    (eventually_all_finset _).mpr fun T ht =>
      (h T ht).1.eventually_triangleAngleAt_eq_sub_fanArg (h T ht).2 hr
  filter_upwards [he] with p hp
  rw [vertexAngleSum, Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_fanEndpoints rev (fun j => fanArg r (p j - p i)),
    sum_fanEndpoints h (fun j => fanArg r (p j - p i))]

theorem FanReference.sum_corrections (hr : FanReference D i r)
    (hi : i.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    (∑ T ∈ vertexTriangles D i, if -r ∈ interior (vertexSector T i) then 2 * π else 0) =
      2 * π := by
  obtain ⟨T, ⟨hT, ht⟩, hu⟩ := existsUnique_interior_vertexSector hi hr.avoids
  rw [Finset.sum_eq_single_of_mem T hT, ite_eq_left ht]
  exact fun U hU hne => ite_eq_right fun hd => hne (hu U ⟨hU, hd⟩)

theorem eventually_vertexAngleSum_of_interior (D : DelaunayTriangulation S)
    (hi : i.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), vertexAngleSum D i p = 2 * π := by
  obtain ⟨r, hr⟩ := exists_fanReference D i
  filter_upwards [hr.eventually_vertexAngleSum] with p hp
  rw [hp, fanEndpoints_eq_of_interior D hi 1, sub_self, zero_add, hr.sum_corrections hi]

theorem vertexAngleSum_of_interior (D : DelaunayTriangulation S)
    (hi : i.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    vertexAngleSum D i Subtype.val = 2 * π :=
  (eventually_vertexAngleSum_of_interior D hi).self_of_nhds

theorem eventually_sum_incidenceFinset_edgeAngleSum_of_interior (D : DelaunayTriangulation S)
    (hi : i.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), ∑ e ∈ D.graph.incidenceFinset i, edgeAngleSum D e p =
      (vertexTriangles D i).card * π - 2 * π := by
  filter_upwards [eventually_sum_incidenceFinset_edgeAngleSum D,
    eventually_vertexAngleSum_of_interior D hi] with p he hp
  rw [he i, hp]

theorem sum_incidenceFinset_edgeAngleRate_eq_zero (D : DelaunayTriangulation S)
    (hi : i.val ∈ interior (convexHull ℝ (S : Set Pt))) :
    ∑ e ∈ D.graph.incidenceFinset i, edgeAngleRate D e = 0 :=
  sum_incidenceFinset_edgeAngleRate_eq_zero_of_eventuallyEq D i
    (eventually_vertexAngleSum_of_interior D hi)

end DelaunayDirect.GPMotion
