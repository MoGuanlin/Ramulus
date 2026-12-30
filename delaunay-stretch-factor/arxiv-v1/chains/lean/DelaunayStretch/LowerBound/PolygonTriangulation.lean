module

public import DelaunayStretch.LowerBound.EarDecomposition

@[expose] public noncomputable section

namespace DelaunayStretch.Disk
open scoped Classical

variable {O : Disk} {T : Finset Pt} {f : Pt → ℝ} {a v b p q : Pt}
  {vs ws : List Pt} {F G : Finset Triangle} {U : Triangle}

def CutDiagonal (O : Disk) (T : Finset Pt) (p q : Pt) : List Pt → Prop
  | [] => False
  | v :: vs =>
    ((O.ClockwiseNext T p v ∧ O.ClockwiseNext T v q) ∨
      (O.ClockwiseNext T q v ∧ O.ClockwiseNext T v p)) ∨
      O.CutDiagonal (T.erase v) p q vs

theorem ClockwiseNext.cutDiagonal_cons_iff (hav : O.ClockwiseNext T a v)
    (hvb : O.ClockwiseNext T v b) :
    O.CutDiagonal T p q (v :: vs) ↔
      ((p = a ∧ q = b) ∨ (p = b ∧ q = a)) ∨ O.CutDiagonal (T.erase v) p q vs := by
  rw [CutDiagonal]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro (⟨hp, hq⟩ | ⟨hq, hp⟩)
    · exact Or.inl ⟨hp.unique_left hav, hq.unique hvb⟩
    · exact Or.inr ⟨hp.unique hvb, hq.unique_left hav⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨hav, hvb⟩
    · exact Or.inr ⟨hav, hvb⟩

inductive EarFamily (O : Disk) (f : Pt → ℝ) : Finset Pt → List Pt → Finset Triangle → Prop
  | triangle {T : Finset Pt} (hT : (T : Set Pt) ⊆ O.circle) (hc : T.card = 3) :
      EarFamily O f T [] {⟨T, hc, O, hT⟩}
  | cut {T : Finset Pt} {a v b : Pt} {vs : List Pt} {F : Finset Triangle}
      (hT : (T : Set Pt) ⊆ O.circle) (hv : O.FirstEar T f v)
      (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b) (hab : a ≠ b)
      (rest : EarFamily O f (T.erase v) vs F) :
      EarFamily O f T (v :: vs) (insert (hav.earTriangle hvb hab) F)

namespace EarFamily

theorem earCuts (h : O.EarFamily f T vs F) : O.EarCuts T f vs := by
  induction h with
  | triangle _ hc => exact hc
  | cut _ hv _ _ _ _ ih => exact ⟨hv, ih⟩

theorem unique (h : O.EarFamily f T vs F) (h' : O.EarFamily f T ws G) : F = G := by
  obtain rfl := h.earCuts.unique h'.earCuts
  induction h generalizing G with
  | triangle => cases h'; rfl
  | cut _ _ hav hvb _ _ ih =>
    cases h' with
    | cut _ _ hav' hvb' _ rest =>
      obtain rfl := hav.unique_left hav'
      obtain rfl := hvb.unique hvb'
      rw [ih rest]

theorem circumdisk_eq (h : O.EarFamily f T vs F) (hU : U ∈ F) : U.circumdisk = O := by
  induction h with
  | triangle => obtain rfl := Finset.mem_singleton.mp hU; rfl
  | cut _ _ _ _ _ _ ih =>
    rcases Finset.mem_insert.mp hU with rfl | hr
    · rfl
    · exact ih hr

end EarFamily

theorem isFaceEdge_of_card_three (hT : (T : Set Pt) ⊆ O.circle) (hc : T.card = 3)
    (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) : O.IsFaceEdge T p q := by
  obtain ⟨a, b, hap, hpb, hab⟩ := exists_clockwiseNeighbors hT hc.ge hp
  have he := Finset.eq_of_subset_of_card_le (hap.earTriangle_vertices_subset hpb hab)
    (by rw [Triangle.card_vertices, hc])
  rw [← he, hap.earTriangle_vertices hpb hab] at hq
  rw [hap.isFaceEdge_iff_eq hpb]
  simpa [hpq.symm] using hq

namespace EarFamily

theorem edge_iff (h : O.EarFamily f T vs F) (hpq : p ≠ q) :
    (∃ U ∈ F, p ∈ U.vertices ∧ q ∈ U.vertices) ↔
      O.IsFaceEdge T p q ∨ O.CutDiagonal T p q vs := by
  induction h with
  | triangle hT hc =>
    simp only [Finset.mem_singleton, exists_eq_left, CutDiagonal, or_false]
    exact ⟨fun ⟨hp, hq⟩ => isFaceEdge_of_card_three hT hc hp hq hpq,
      fun he => ⟨he.left_mem.1, he.right_mem.1⟩⟩
  | cut hT hv hav hvb hab _ ih =>
    rw [Finset.exists_mem_insert, ih, ← or_assoc,
      hav.earTriangle_or_erase_iff hvb hab hT (Nat.le_of_succ_le hv.1.1) hpq,
      hav.cutDiagonal_cons_iff hvb, or_assoc]

theorem side_mem (h : O.EarFamily f T vs F) (he : O.IsFaceEdge T p q) :
    ∃ U ∈ F, p ∈ U.vertices ∧ q ∈ U.vertices :=
  (h.edge_iff he.ne).mpr (Or.inl he)

theorem bounds (h : O.EarFamily f T vs F) (hf : O.SideBounds T f)
    (hU : U ∈ F) (hp : p ∈ U.vertices) (hq : q ∈ U.vertices) : |f p - f q| ≤ dist p q := by
  induction h with
  | triangle hT hc =>
    obtain rfl := Finset.mem_singleton.mp hU
    by_cases hpq : p = q
    · simp [hpq]
    · exact hf (isFaceEdge_of_card_three hT hc hp hq hpq)
  | cut hT hv hav hvb hab _ ih =>
    rcases Finset.mem_insert.mp hU with rfl | hr
    · exact (hav.earTriangle_bounds_iff hvb hab hT hf hv.1.1).mpr hv.1 hp hq
    · exact ih (hv.1.sideBounds_erase hT hf) hr

end EarFamily

def ClockwiseNext.insertEar (hav : O.ClockwiseNext T a v) (hvb : O.ClockwiseNext T v b)
    (hab : a ≠ b) (hT : (T : Set Pt) ⊆ O.circle) (D : DelaunayTriangulation (T.erase v))
    (hd : ∀ U ∈ D.triangles, U.circumdisk = O) : DelaunayTriangulation T where
  triangles := insert (hav.earTriangle hvb hab) D.triangles
  nonempty := Finset.insert_nonempty ..
  vertices_subset := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hr
    · exact hav.earTriangle_vertices_subset hvb hab
    · exact (D.vertices_subset U hr).trans (Finset.erase_subset ..)
  uses_sites := by
    intro p hp
    by_cases hpv : p = v
    · subst p
      exact ⟨_, Finset.mem_insert_self .., hav.tip_mem_earTriangle hvb hab⟩
    obtain ⟨U, hU, h⟩ := D.uses_sites p (Finset.mem_erase.mpr ⟨hpv, hp⟩)
    exact ⟨U, Finset.mem_insert_of_mem hU, h⟩
  cover := by
    intro p hp
    rw [hav.convexHull_eq_earTriangle_union hvb hab hT] at hp
    rcases hp with he | hr
    · exact ⟨_, Finset.mem_insert_self .., he⟩
    · obtain ⟨U, hU, h⟩ := D.cover p hr
      exact ⟨U, Finset.mem_insert_of_mem hU, h⟩
  common_face := by
    intro U hU V hV
    rcases Finset.mem_insert.mp hU with rfl | hu <;>
      rcases Finset.mem_insert.mp hV with rfl | hv
    · simp only [Set.inter_self, Triangle.region]
    · exact hav.earTriangle_inter_region hvb hab hT (D.vertices_subset V hv)
    · rw [Set.inter_comm, Set.inter_comm (U.vertices : Set Pt)]
      exact hav.earTriangle_inter_region hvb hab hT (D.vertices_subset U hu)
    · exact D.common_face U hu V hv
  empty_disk := by
    intro U hU p hp
    have hu : U.circumdisk = O := by
      rcases Finset.mem_insert.mp hU with rfl | hr
      · rfl
      · exact hd U hr
    rw [hu, mem_openDisk, (O.mem_circle p).mp (hT hp)]
    exact lt_irrefl _

namespace SideBounds

theorem existsUnique_polygonTriangulation (hf : O.SideBounds T f)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 3 ≤ T.card) :
    ∃! D : DelaunayTriangulation T, O.EarFamily f T (hf.earTips hT hc).val D.triangles := by
  have hex : ∃ D : DelaunayTriangulation T, ∃ vs, O.EarFamily f T vs D.triangles := by
    refine hf.earInduction hT hc (P := fun S =>
      ∃ D : DelaunayTriangulation S, ∃ vs, O.EarFamily f S vs D.triangles) ?_ ?_
    · intro S hs _ he
      exact ⟨.single ⟨S, he, O, hs⟩, [], .triangle hs he⟩
    · rintro S v hs _ hv ⟨D, vs, hr⟩
      obtain ⟨a, b, hav, hvb, hab⟩ := exists_clockwiseNeighbors hs
        (Nat.le_of_succ_le hv.1.1) hv.mem
      exact ⟨hav.insertEar hvb hab hs D (fun _ hU => hr.circumdisk_eq hU),
        v :: vs, .cut hs hv hav hvb hab hr⟩
  obtain ⟨D, vs, h⟩ := hex
  obtain rfl := h.earCuts.unique (hf.earTips hT hc).property
  refine ⟨D, h, fun D' h' => ?_⟩
  have he := h'.unique h
  cases D
  cases D'
  cases he
  rfl

def polygonTriangulation (hf : O.SideBounds T f) (hT : (T : Set Pt) ⊆ O.circle)
    (hc : 3 ≤ T.card) : DelaunayTriangulation T :=
  (hf.existsUnique_polygonTriangulation hT hc).exists.choose

theorem earFamily_polygonTriangulation (hf : O.SideBounds T f)
    (hT : (T : Set Pt) ⊆ O.circle) (hc : 3 ≤ T.card) :
    O.EarFamily f T (hf.earTips hT hc).val (hf.polygonTriangulation hT hc).triangles :=
  (hf.existsUnique_polygonTriangulation hT hc).exists.choose_spec

end SideBounds

end DelaunayStretch.Disk

namespace DelaunayStretch.ParabolicLift

variable {S : Finset Pt} {O : Disk} (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
  (u : S) (hO : O ∈ facetDisks S)

def facetTriangulation : DelaunayTriangulation (O.boundaryFinset S) :=
  (sideBounds_sideDistLabel hspan u hO).polygonTriangulation (O.boundaryFinset_subset_circle S)
    (three_le_card_boundaryFinset hO)

theorem earFamily_facetTriangulation :
    O.EarFamily (sideDistLabel u) (O.boundaryFinset S)
      ((sideBounds_sideDistLabel hspan u hO).earTips (O.boundaryFinset_subset_circle S)
        (three_le_card_boundaryFinset hO)).val (facetTriangulation hspan u hO).triangles :=
  (sideBounds_sideDistLabel hspan u hO).earFamily_polygonTriangulation
    (O.boundaryFinset_subset_circle S) (three_le_card_boundaryFinset hO)

theorem empty_disk_facetTriangulation {U : Triangle}
    (hU : U ∈ (facetTriangulation hspan u hO).triangles) :
    Disjoint U.circumdisk.openDisk (S : Set Pt) := by
  rw [(earFamily_facetTriangulation hspan u hO).circumdisk_eq hU]
  exact (mem_facetDisks.mp hO).1

theorem abs_sideDist_sub_le_of_facetTriangle {U : Triangle}
    (hU : U ∈ (facetTriangulation hspan u hO).triangles) {p q : S}
    (hp : p.val ∈ U.vertices) (hq : q.val ∈ U.vertices) :
    |sideDist u p - sideDist u q| ≤ dist p q := by
  rw [← sideDistLabel_val u p, ← sideDistLabel_val u q]
  exact (earFamily_facetTriangulation hspan u hO).bounds (sideBounds_sideDistLabel hspan u hO)
    hU hp hq

end DelaunayStretch.ParabolicLift
