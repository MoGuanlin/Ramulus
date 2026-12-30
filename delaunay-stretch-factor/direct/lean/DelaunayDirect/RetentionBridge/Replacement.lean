import DelaunayDirect.RetentionBridge.Sides
import DelaunayDirect.DelaunayCompletion.AllPairs
import Mathlib.Analysis.Normed.Affine.Convex

namespace DelaunayDirect.RetentionBridge

open DelaunayCompletion

variable {S : Finset Pt} (D : DelaunayTriangulation S)

private theorem segment_subset_oldSide_of_consecutive (i j : S)
    (h : ∀ T ∈ D.triangles, Disjoint (segment ℝ i.val j.val) (interior T.region))
    (hgap : Disjoint (openSegment ℝ i.val j.val) (S : Set Pt)) :
    ∃ E ∈ oldSides D, segment ℝ i.val j.val ⊆ convexHull ℝ (E : Set Pt) := by
  classical
  obtain ⟨E, hE, hm⟩ := segment_covered_by_oldSides D i j h (midpoint_mem_segment ..)
  have hclosed := E.finite_toSet.isClosed_convexHull ℝ
  refine ⟨E, hE, segment_subset_closure_openSegment.trans (closure_minimal ?_ hclosed)⟩
  let others := ⋃ F ∈ (oldSides D).erase E, convexHull ℝ (F : Set Pt)
  have hc : IsClosed others :=
    isClosed_biUnion_finset fun F _ => F.finite_toSet.isClosed_convexHull ℝ
  have hcover : openSegment ℝ i.val j.val ⊆ convexHull ℝ (E : Set Pt) ∪ others := by
    intro z hz
    obtain ⟨F, hF, hzF⟩ := segment_covered_by_oldSides D i j h
      (openSegment_subset_segment ℝ _ _ hz)
    by_cases he : F = E
    · exact Or.inl (he ▸ hzF)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨F, Finset.mem_erase.mpr ⟨he, hF⟩, hzF⟩)
  intro z hz
  by_contra hn
  obtain ⟨x, hx, hxE, hx'⟩ := isPreconnected_closed_iff.mp
    (convex_openSegment (𝕜 := ℝ) i.val j.val).isPreconnected _ _ hclosed hc hcover
    ⟨_, midpoint_mem_openSegment .., hm⟩ ⟨z, hz, (hcover hz).resolve_left hn⟩
  obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hx'
  obtain ⟨hne, hF⟩ := Finset.mem_erase.mp hF
  exact hne (oldSides_eq_of_meet_off_sites D hF hE (Set.disjoint_left.mp hgap hx) hxF hxE)

theorem adj_of_consecutive_of_disjoint_interiors (i j : S) (hij : i ≠ j)
    (h : ∀ T ∈ D.triangles, Disjoint (segment ℝ i.val j.val) (interior T.region))
    (hgap : Disjoint (openSegment ℝ i.val j.val) (S : Set Pt)) : D.graph.Adj i j := by
  obtain ⟨E, hE, hsub⟩ := segment_subset_oldSide_of_consecutive D i j h hgap
  obtain ⟨T, hT, hET, _⟩ := (mem_oldSides D).mp hE
  exact ⟨hij, T, hT, hET (site_mem_oldSide D hE i.property (hsub (left_mem_segment ..))),
    hET (site_mem_oldSide D hE j.property (hsub (right_mem_segment ..)))⟩

private theorem exists_next_site {i j : S} (hij : i ≠ j) :
    ∃ k : S, i ≠ k ∧ k.val ∈ segment ℝ i.val j.val ∧
      Disjoint (openSegment ℝ i.val k.val) (S : Set Pt) := by
  classical
  let A := Finset.univ.filter fun k : S => i ≠ k ∧ k.val ∈ segment ℝ i.val j.val
  have mem (k : S) : k ∈ A ↔ i ≠ k ∧ k.val ∈ segment ℝ i.val j.val := by simp [A]
  obtain ⟨k, hk, hmin⟩ := A.exists_min_image (dist i)
    ⟨j, (mem j).mpr ⟨hij, right_mem_segment ..⟩⟩
  obtain ⟨hik, hseg⟩ := (mem k).mp hk
  refine ⟨k, hik, hseg, Set.disjoint_left.mpr ?_⟩
  intro z hz hzS
  have hne : i.val ≠ k.val := Subtype.val_injective.ne hik
  have hzi : z ≠ i.val := by
    rintro rfl
    exact hne (left_mem_openSegment_iff.mp hz)
  have hzk : z ≠ k.val := by
    rintro rfl
    exact hne (right_mem_openSegment_iff.mp hz)
  have hz' := openSegment_subset_segment ℝ _ _ hz
  have hsub : segment ℝ i.val k.val ⊆ segment ℝ i.val j.val :=
    (convex_segment _ _).segment_subset (left_mem_segment ..) hseg
  have hle : dist i.val k.val ≤ dist i.val z := hmin ⟨z, hzS⟩
    ((mem _).mpr ⟨fun he => hzi (congrArg Subtype.val he).symm, hsub hz'⟩)
  exact hle.not_gt ((lt_add_of_pos_right _ (dist_pos.mpr hzk)).trans_eq
    (dist_add_dist_of_mem_segment hz'))

theorem exactReplacement_of_disjoint_interiors (i j : S)
    (h : ∀ T ∈ D.triangles, Disjoint (segment ℝ i.val j.val) (interior T.region)) :
    ExactReplacement D i j := by
  have wf := Finite.wellFounded_of_trans_of_irrefl
    (InvImage (· < ·) fun k : S => dist k j)
  induction i using wf.induction with
  | h i ih =>
    by_cases hij : i = j
    · subst i
      exact ⟨.nil, by simp⟩
    obtain ⟨k, hik, hk, hgap⟩ := exists_next_site hij
    have hleft : segment ℝ i.val k.val ⊆ segment ℝ i.val j.val :=
      (convex_segment _ _).segment_subset (left_mem_segment ..) hk
    have hright : segment ℝ k.val j.val ⊆ segment ℝ i.val j.val :=
      (convex_segment _ _).segment_subset hk (right_mem_segment ..)
    have hadj := adj_of_consecutive_of_disjoint_interiors D i k hik
      (fun T hT => (h T hT).mono_left hleft) hgap
    have hdist : dist i k + dist k j = dist i j := dist_add_dist_of_mem_segment hk
    have hlt : dist k j < dist i j :=
      (lt_add_of_pos_left _ (dist_pos.mpr hik)).trans_eq hdist
    obtain ⟨w, hw⟩ := ih k hlt fun T hT => (h T hT).mono_left hright
    exact ⟨.cons hadj w, by rw [walkCost_cons, hw, hdist]⟩

end DelaunayDirect.RetentionBridge
