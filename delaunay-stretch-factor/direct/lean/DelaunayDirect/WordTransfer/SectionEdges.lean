module

public import DelaunayDirect.WordTransfer.SegmentSplit
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Geometry.Euclidean.Basic

@[expose] public section

namespace DelaunayDirect.WordTransfer

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T : Triangle}
  {u v : S} {A B X : Pt}

private theorem pair_sum_pos {w : Pt → ℝ} (hw : ∀ i ∈ T.vertices, 0 ≤ w i)
    (hone : ∑ i ∈ T.vertices, w i = 1) (hsum : ∑ i ∈ T.vertices, w i • i = X)
    (hne : X ∉ T.vertices) :
    0 < ∑ i ∈ T.vertices, ∑ j ∈ T.vertices, w i * w j * dist i j ^ 2 := by
  obtain ⟨a, ha, hwa⟩ := (Finset.sum_pos_iff_of_nonneg hw).mp (hone.symm ▸ one_pos)
  have second : ∃ b ∈ T.vertices, b ≠ a ∧ 0 < w b := by
    by_contra h
    have only (b : Pt) (hb : b ∈ T.vertices) (hba : b ≠ a) : w b = 0 :=
      le_antisymm (le_of_not_gt fun hwb => h ⟨b, hb, hba, hwb⟩) (hw b hb)
    rw [Finset.sum_eq_single_of_mem a ha only] at hone
    rw [Finset.sum_eq_single_of_mem a ha (fun b hb hba => by rw [only b hb hba, zero_smul]),
      hone, one_smul] at hsum
    exact hne (hsum ▸ ha)
  obtain ⟨b, hb, hba, hwb⟩ := second
  have nonneg (i : Pt) (hi : i ∈ T.vertices) (j : Pt) (hj : j ∈ T.vertices) :
      0 ≤ w i * w j * dist i j ^ 2 :=
    mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg (nonneg i hi)) ⟨a, ha, ?_⟩
  exact Finset.sum_pos' (nonneg a ha)
    ⟨b, hb, mul_pos (mul_pos hwa hwb) (sq_pos_of_pos (dist_pos.mpr hba.symm))⟩

theorem mem_openDisk_of_mem_region (hx : X ∈ T.region) (hne : X ∉ T.vertices) :
    X ∈ T.circumdisk.openDisk := by
  obtain ⟨w, hw, hone, hsum⟩ := Finset.mem_convexHull'.mp hx
  have hsq := EuclideanGeometry.dist_affineCombination_const_sq id T.circumdisk.center hone
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hone] at hsq
  simp only [id_eq, hsum] at hsq
  have mean : (∑ i ∈ T.vertices, w i * dist i T.circumdisk.center ^ 2) =
      T.circumdisk.radius ^ 2 := by
    calc
      _ = ∑ i ∈ T.vertices, w i * T.circumdisk.radius ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(T.circumdisk.mem_circle i).mp (T.on_circle hi)]
      _ = _ := by rw [← Finset.sum_mul, hone, one_mul]
  rw [T.circumdisk.mem_openDisk, ← sq_lt_sq₀ dist_nonneg T.circumdisk.radius_pos.le, hsq, mean]
  exact sub_lt_self _ (half_pos (pair_sum_pos hw hone hsum hne))

theorem vertex_of_site_mem_region (hT : T ∈ D.triangles) (hX : X ∈ S)
    (hx : X ∈ T.region) : X ∈ T.vertices := by
  by_contra hne
  exact D.empty_disk T hT X hX (mem_openDisk_of_mem_region hx hne)

theorem region_subset_closedDisk (T : Triangle) : T.region ⊆ T.circumdisk.closedDisk := by
  refine convexHull_min ?_ (convex_closedBall _ _)
  intro p hp
  exact (T.circumdisk.mem_closedDisk p).mpr ((T.circumdisk.mem_circle p).mp (T.on_circle hp)).le

theorem mem_openDisk_of_sbtw (hA : A ∈ T.region) (hB : B ∈ T.region)
    (hx : Sbtw ℝ A X B) : X ∈ T.circumdisk.openDisk := by
  rw [T.circumdisk.mem_openDisk]
  apply (hx.dist_lt_max_dist T.circumdisk.center).trans_le
  exact max_le ((T.circumdisk.mem_closedDisk A).mp (region_subset_closedDisk T hA))
    ((T.circumdisk.mem_closedDisk B).mp (region_subset_closedDisk T hB))

theorem consecutive_of_adj (h : D.graph.Adj u v) : Consecutive u v := by
  obtain ⟨hne, T, hT, hu, hv⟩ := h
  refine ⟨hne, ?_⟩
  intro z hz hb
  exact D.empty_disk T hT z hz (mem_openDisk_of_sbtw
    (T.vertex_mem_region hu) (T.vertex_mem_region hv) hb)

theorem wbtw_of_mem_section (hT : T ∈ D.triangles)
    (hx : Sbtw ℝ u.val X v.val) (hxT : X ∈ T.region)
    (hA : A ∈ T.region) (hline : A ∈ line[ℝ, u.val, v.val]) :
    Wbtw ℝ u.val A v.val := by
  rcases (collinear_insert_of_mem_affineSpan_pair hline).wbtw_or_wbtw_or_wbtw with h | h | h
  · by_cases hu : u.val = A
    · rw [← hu]
      exact wbtw_self_left _ _ _
    have hs : Sbtw ℝ A u.val v.val := ⟨h, hu, hx.left_ne_right⟩
    exact (D.empty_disk T hT _ u.property
      (mem_openDisk_of_sbtw hA hxT (hs.trans_right_left hx))).elim
  · by_cases hv : v.val = A
    · rw [← hv]
      exact wbtw_self_right _ _ _
    have hs : Sbtw ℝ u.val v.val A := ⟨h, hx.left_ne_right.symm, hv⟩
    exact (D.empty_disk T hT _ v.property
      (mem_openDisk_of_sbtw hxT hA (hs.trans_left_right hx))).elim
  · exact h.symm

theorem Consecutive.proper_crossing (huv : Consecutive u v) (hn : ¬ D.graph.Adj u v)
    (hT : T ∈ D.triangles) (hA : A ∈ T.vertices) (hB : B ∈ T.vertices)
    (hx : Sbtw ℝ u.val X v.val) (he : Wbtw ℝ A X B) :
    Sbtw ℝ A X B ∧ A ∉ line[ℝ, u.val, v.val] ∧ B ∉ line[ℝ, u.val, v.val] := by
  have hxS := huv.notMem hx
  have hs : Sbtw ℝ A X B :=
    ⟨he, fun h => hxS (h.symm ▸ D.vertices_subset T hT hA),
      fun h => hxS (h.symm ▸ D.vertices_subset T hT hB)⟩
  have hxT : X ∈ T.region := (convex_convexHull ℝ (T.vertices : Set Pt)).mem_of_wbtw he
    (T.vertex_mem_region hA) (T.vertex_mem_region hB)
  have terminal {p : Pt} (hp : p ∈ T.vertices) (hl : p ∈ line[ℝ, u.val, v.val]) :
      p = u.val ∨ p = v.val :=
    huv.eq_endpoint (D.vertices_subset T hT hp)
      (wbtw_of_mem_section hT hx hxT (T.vertex_mem_region hp) hl)
  have not_both (ha : A ∈ line[ℝ, u.val, v.val]) (hb : B ∈ line[ℝ, u.val, v.val]) : False := by
    apply hn
    refine ⟨huv.ne, T, hT, ?_⟩
    rcases terminal hA ha with rfl | rfl <;> rcases terminal hB hb with rfl | rfl
    · exact (hs.left_ne_right rfl).elim
    · exact ⟨hA, hB⟩
    · exact ⟨hB, hA⟩
    · exact (hs.left_ne_right rfl).elim
  exact ⟨hs, fun ha => not_both ha
    (AffineSubspace.right_mem_of_wbtw he ha hx.wbtw.mem_affineSpan hs.left_ne),
    fun hb => not_both
      (AffineSubspace.right_mem_of_wbtw he.symm hb hx.wbtw.mem_affineSpan hs.right_ne) hb⟩

theorem Consecutive.crossing_unique (huv : Consecutive u v) (hn : ¬ D.graph.Adj u v)
    {a b : S} (hab : D.graph.Adj a b) {Y : Pt}
    (hx : Sbtw ℝ u.val X v.val) (he : Wbtw ℝ a.val X b.val)
    (hy : Sbtw ℝ u.val Y v.val) (hf : Wbtw ℝ a.val Y b.val) : X = Y := by
  by_contra hne
  obtain ⟨_, T, hT, ha, hb⟩ := hab
  apply (huv.proper_crossing hn hT ha hb hx he).2.1
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hx.wbtw.mem_affineSpan hy.wbtw.mem_affineSpan hne,
    affineSpan_pair_eq_of_mem_of_mem_of_ne he.mem_affineSpan hf.mem_affineSpan hne]
  exact left_mem_affineSpan_pair _ _ _

def crossings (D : DelaunayTriangulation S) (u v : S) : Set Pt :=
  {p | Sbtw ℝ u.val p v.val ∧ ∃ a b : S, D.graph.Adj a b ∧ Wbtw ℝ a.val p b.val}

theorem Consecutive.finite_crossings (huv : Consecutive u v) (hn : ¬ D.graph.Adj u v) :
    (crossings D u v).Finite := by
  let hits (a b : S) := {p | Sbtw ℝ u.val p v.val ∧ D.graph.Adj a b ∧ Wbtw ℝ a.val p b.val}
  have one (a b : S) : (hits a b).Subsingleton := by
    rintro X ⟨hx, hab, he⟩ Y ⟨hy, _, hf⟩
    exact huv.crossing_unique hn hab hx he hy hf
  apply (Set.finite_iUnion (fun a => Set.finite_iUnion (fun b => (one a b).finite))).subset
  rintro X ⟨hx, a, b, hab, he⟩
  exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, hx, hab, he⟩⟩

end DelaunayDirect.WordTransfer
