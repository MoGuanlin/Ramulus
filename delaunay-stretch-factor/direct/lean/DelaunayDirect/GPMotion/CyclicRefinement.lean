module

public import DelaunayDirect.GPMotion.CyclicDiagonal
import Mathlib.Analysis.Convex.Join

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

variable {a c : Pt} {f : Pt →ₗ[ℝ] ℝ} {S V A B : Set Pt} {L : LiftPlane}

theorem exists_linearMap_of_line (hac : a ≠ c) :
    ∃ f : Pt →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ p, f p = f a ↔ p ∈ line[ℝ, a, c] := by
  let D := (line[ℝ, a, c]).direction
  have hD : Module.finrank ℝ D = 1 := by
    unfold D
    rw [direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hac)]
  have hlt : D < ⊤ := Submodule.lt_top_of_finrank_lt_finrank
    (by rw [hD, finrank_euclideanSpace_fin]; decide)
  obtain ⟨f, hne, hle⟩ := D.exists_le_ker_of_lt_top hlt
  have hk := Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hne)
  rw [finrank_euclideanSpace_fin] at hk
  have he : D = f.ker := Submodule.eq_of_le_of_finrank_le hle
    (by rw [hD]; exact Nat.le_of_lt_succ hk)
  unfold D at he
  refine ⟨f, hne, fun p => ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ a c),
    he, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]

namespace LiftPlane

theorem exists_diagonal_cut (hL : L.Below S) (hV : V ⊆ L.contacts S) (h4 : 4 ≤ V.ncard) :
    ∃ a c, a ∈ V ∧ c ∈ V ∧ a ≠ c ∧ ∃ f : Pt →ₗ[ℝ] ℝ,
      (∀ p, f p = f a ↔ p ∈ line[ℝ, a, c]) ∧
      (∃ b ∈ V, f b < f a) ∧ (∃ d ∈ V, f a < f d) := by
  obtain ⟨a, c, ha, hc, hac, b, hb, d, hd, hop⟩ := exists_separating_diagonal hL hV h4
  obtain ⟨f, _, hf⟩ := exists_linearMap_of_line hac
  obtain ⟨z, hz, hbtw⟩ := hop.exists_sbtw
  have he := (hf z).mpr hz
  have hba : f b ≠ f a := mt (hf b).mp hop.left_notMem
  have hda : f d ≠ f a := mt (hf d).mp hop.right_notMem
  refine ⟨a, c, ha, hc, hac, f, hf, ?_⟩
  rcases hba.lt_or_gt with h | h <;> rcases hda.lt_or_gt with k | k
  · exact (he.not_lt ((convex_halfSpace_lt f.isLinear (f a)).mem_of_wbtw hbtw.wbtw h k)).elim
  · exact ⟨⟨b, hb, h⟩, ⟨d, hd, k⟩⟩
  · exact ⟨⟨d, hd, k⟩, ⟨b, hb, h⟩⟩
  · exact (he.not_gt ((convex_halfSpace_gt f.isLinear (f a)).mem_of_wbtw hbtw.wbtw h k)).elim

theorem mem_hull_chord_of_level (hL : L.Below S) (ha : a ∈ L.contacts S)
    (hc : c ∈ L.contacts S) (hac : a ≠ c) (hf : ∀ p, f p = f a ↔ p ∈ line[ℝ, a, c])
    (hA : A ⊆ L.contacts S) (hle : ∀ p ∈ A, f p ≤ f a)
    {z : Pt} (hz : z ∈ convexHull ℝ A) (he : f z = f a) :
    z ∈ convexHull ℝ (A ∩ {a, c}) := by
  let M := L.tilt f.toContinuousLinearMap a 1
  have evalM (p : Pt) : M.eval p = L.eval p + (f p - f a) := by
    unfold M
    rw [eval_tilt, one_mul]
    rfl
  have hM : M.Below A := by
    intro p hp
    rw [evalM, (hA hp).2, add_le_iff_nonpos_right, sub_nonpos]
    exact hle p hp
  have hA' : A ⊆ L.contacts A := fun _ hp => ⟨hp, (hA hp).2⟩
  have h := (compare_on_hull hA' hM hz).2 (by rw [evalM, he, sub_self, add_zero])
  refine convexHull_mono ?_ h
  rintro p ⟨hp, _, hpM⟩
  rw [evalM, (hA hp).2, add_eq_left, sub_eq_zero] at hpM
  exact ⟨hp, (contacts_inter_line hL ha hc hac).subset ⟨hA hp, (hf p).mp hpM⟩⟩

theorem hull_inter_hull_across_chord (hL : L.Below S) (ha : a ∈ L.contacts S)
    (hc : c ∈ L.contacts S) (hac : a ≠ c) (hf : ∀ p, f p = f a ↔ p ∈ line[ℝ, a, c])
    (hA : A ⊆ L.contacts S) (hB : B ⊆ L.contacts S)
    (hle : ∀ p ∈ A, f p ≤ f a) (hge : ∀ p ∈ B, f a ≤ f p) :
    convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro z ⟨hzA, hzB⟩
  have le : f z ≤ f a := convexHull_min (fun p hp => hle p hp)
    (convex_halfSpace_le f.isLinear (f a)) hzA
  have ge : f a ≤ f z := convexHull_min (fun p hp => hge p hp)
    (convex_halfSpace_ge f.isLinear (f a)) hzB
  have hx := mem_hull_chord_of_level hL ha hc hac hf hA hle hzA (le.antisymm ge)
  rcases (A ∩ ({a, c} : Set Pt)).subsingleton_or_nontrivial with hs | hn
  · have hm := hs.convex.convexHull_eq.subset hx
    exact subset_convexHull ℝ _ ⟨hm.1, (site_mem_convexHull_iff hL hB (hA hm.1).1).mp hzB⟩
  · have hfin : (A ∩ ({a, c} : Set Pt)).Finite :=
      ({a, c} : Set Pt).toFinite.subset Set.inter_subset_right
    have he : A ∩ ({a, c} : Set Pt) = {a, c} :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by
        rw [Set.ncard_pair hac]
        exact Set.one_lt_ncard_iff_nontrivial_and_finite.mpr ⟨hn, hfin⟩)
    have hy := mem_hull_chord_of_level (f := -f) hL ha hc hac
      (fun p => by simpa using hf p) hB (fun p hp => neg_le_neg (hge p hp)) hzB
      (congrArg Neg.neg (le.antisymm ge))
    refine convexHull_mono ?_ hy
    exact fun _ hp => ⟨(he.symm.subset hp.2).1, hp.1⟩

theorem convexHull_split (hL : L.Below S) (hV : V ⊆ L.contacts S)
    (ha : a ∈ V) (hc : c ∈ V) (hac : a ≠ c) (hf : ∀ p, f p = f a ↔ p ∈ line[ℝ, a, c]) :
    convexHull ℝ V = convexHull ℝ {p ∈ V | f p ≤ f a} ∪ convexHull ℝ {p ∈ V | f a ≤ f p} := by
  let A := {p ∈ V | f p ≤ f a}
  let B := {p ∈ V | f a ≤ f p}
  have hA : A ⊆ V := Set.sep_subset _ _
  have hB : B ⊆ V := Set.sep_subset _ _
  have hAB : A ∪ B = V := Set.Subset.antisymm (Set.union_subset hA hB) fun p hp =>
    (le_total (f p) (f a)).imp (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩)
  have he := (hf c).mpr (right_mem_affineSpan_pair ℝ a c)
  have hpair : ({a, c} : Set Pt) ⊆ A ∩ B :=
    Set.pair_subset ⟨⟨ha, le_rfl⟩, ha, le_rfl⟩ ⟨⟨hc, he.le⟩, hc, he.ge⟩
  refine Set.Subset.antisymm ?_ (Set.union_subset (convexHull_mono hA) (convexHull_mono hB))
  intro x hx
  rw [← hAB, convexHull_union (s := A) (t := B) ⟨a, ha, le_rfl⟩ ⟨a, ha, le_rfl⟩,
    mem_convexJoin] at hx
  obtain ⟨p, hp, q, hq, hx⟩ := hx
  have hcut : f a ∈ f.toAffineMap '' segment ℝ p q := by
    rw [image_segment]
    have hp' : f p ≤ f a := convexHull_min (fun x (h : x ∈ A) => h.2)
      (convex_halfSpace_le f.isLinear (f a)) hp
    have hq' : f a ≤ f q := convexHull_min (fun x (h : x ∈ B) => h.2)
      (convex_halfSpace_ge f.isLinear (f a)) hq
    exact Icc_subset_segment ⟨hp', hq'⟩
  obtain ⟨z, hz, hez⟩ := hcut
  have hzV := (convex_convexHull ℝ V).segment_subset (convexHull_mono hA hp)
    (convexHull_mono hB hq) hz
  have hzch := (convexHull_inter_line hL hV ha hc hac).subset ⟨hzV, (hf z).mp hez⟩
  rw [← convexHull_pair] at hzch
  have hzA := convexHull_mono (hpair.trans Set.inter_subset_left) hzch
  have hzB := convexHull_mono (hpair.trans Set.inter_subset_right) hzch
  rcases eq_or_ne p x with rfl | hpx
  · exact Or.inl hp
  rcases eq_or_ne q x with rfl | hqx
  · exact Or.inr hq
  have hline := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (mem_segment_iff_wbtw.mp hz).mem_affineSpan
  rcases openSegment_subset_union p q hline (mem_openSegment_of_ne_left_right hpx hqx hx)
      with rfl | h | h
  · exact Or.inl hzA
  · exact Or.inl ((convex_convexHull ℝ A).openSegment_subset hp hzA h)
  · exact Or.inr ((convex_convexHull ℝ B).openSegment_subset hzB hq h)

end LiftPlane

def PolygonTriangulation.glue (P : PolygonTriangulation A) (Q : PolygonTriangulation B)
    (hA : A ⊆ V) (hB : B ⊆ V) (hcover : convexHull ℝ V = convexHull ℝ A ∪ convexHull ℝ B)
    (hface : ∀ T ∈ P.triangles, ∀ U ∈ Q.triangles,
      T.region ∩ U.region = convexHull ℝ ((T.vertices : Set Pt) ∩ (U.vertices : Set Pt))) :
    PolygonTriangulation V := by
  classical
  refine ⟨P.triangles ∪ Q.triangles, ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_union.mp hT with h | h
    · exact (P.vertices_subset T h).trans hA
    · exact (Q.vertices_subset T h).trans hB
  · intro x hx
    rcases hcover.subset hx with h | h
    · obtain ⟨T, hT, ht⟩ := P.cover x h
      exact ⟨T, Finset.mem_union_left _ hT, ht⟩
    · obtain ⟨T, hT, ht⟩ := Q.cover x h
      exact ⟨T, Finset.mem_union_right _ hT, ht⟩
  · intro T hT U hU
    rcases Finset.mem_union.mp hT with ht | ht <;> rcases Finset.mem_union.mp hU with hu | hu
    · exact P.common_face T ht U hu
    · exact hface T ht U hu
    · rw [Set.inter_comm, hface U hu T ht, Set.inter_comm]
    · exact Q.common_face T ht U hu

namespace LiftPlane

theorem nonempty_polygonTriangulation (hL : L.Below S) (hV : V ⊆ L.contacts S)
    (h3 : 3 ≤ V.ncard) : Nonempty (PolygonTriangulation V) := by
  induction hn : V.ncard using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rcases h3.eq_or_lt with h | h
    · exact nonempty_polygonTriangulation_of_ncard_eq_three hL hV h.symm
    obtain ⟨a, c, ha, hc, hac, f, hf, ⟨b, hb, hb'⟩, d, hd, hd'⟩ :=
      exists_diagonal_cut hL hV h
    have he := (hf c).mpr (right_mem_affineSpan_pair ℝ a c)
    have hvf := Set.finite_of_ncard_pos (lt_trans (by decide : 0 < 3) h)
    have smaller {U : Set Pt} (hu : U ⊆ V) (ha' : a ∈ U) (hc' : c ∈ U)
        {p : Pt} (hp : p ∈ U) (hne : f p ≠ f a) (hout : ∃ q ∈ V, q ∉ U) :
        Nonempty (PolygonTriangulation U) := by
      have hlt := Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hu).mpr hout) hvf
      have hu3 : 3 ≤ U.ncard := (Set.two_lt_ncard_iff (hvf.subset hu)).mpr
        ⟨p, a, c, hp, ha', hc', fun h => hne (congrArg f h),
          fun h => hne ((congrArg f h).trans he), hac⟩
      exact ih _ (hlt.trans_eq hn) (hu.trans hV) hu3 rfl
    let A := {p ∈ V | f p ≤ f a}
    let B := {p ∈ V | f a ≤ f p}
    have hA : A ⊆ V := Set.sep_subset _ _
    have hB : B ⊆ V := Set.sep_subset _ _
    obtain ⟨P⟩ := smaller hA ⟨ha, le_rfl⟩ ⟨hc, he.le⟩ (p := b) ⟨hb, hb'.le⟩ hb'.ne
      ⟨d, hd, fun h => hd'.not_ge h.2⟩
    obtain ⟨Q⟩ := smaller hB ⟨ha, le_rfl⟩ ⟨hc, he.ge⟩ (p := d) ⟨hd, hd'.le⟩ hd'.ne'
      ⟨b, hb, fun h => hb'.not_ge h.2⟩
    refine ⟨P.glue Q hA hB (convexHull_split hL hV ha hc hac hf) ?_⟩
    intro T hT U hU
    have ht := P.vertices_subset T hT
    have hu := Q.vertices_subset U hU
    exact hull_inter_hull_across_chord hL (hV ha) (hV hc) hac hf
      (ht.trans (hA.trans hV)) (hu.trans (hB.trans hV))
      (fun _ hp => (ht hp).2) (fun _ hp => (hu hp).2)

end LiftPlane

theorem nonempty_delaunayTriangulation {S : Finset Pt} (hnc : ¬Collinear ℝ (S : Set Pt)) :
    Nonempty (DelaunayTriangulation S) := by
  refine (nonempty_delaunayTriangulation_iff hnc).mpr fun L hL =>
    LiftPlane.nonempty_polygonTriangulation hL.1 (Set.Subset.refl _) ?_
  exact (Set.two_lt_ncard_iff (S.finite_toSet.subset (L.contacts_subset S))).mpr hL.2

theorem nonempty_delaunayTriangulation_iff_not_collinear {S : Finset Pt} :
    Nonempty (DelaunayTriangulation S) ↔ ¬Collinear ℝ (S : Set Pt) :=
  ⟨fun ⟨D⟩ => D.noncollinear, nonempty_delaunayTriangulation⟩

end DelaunayDirect.GPMotion
