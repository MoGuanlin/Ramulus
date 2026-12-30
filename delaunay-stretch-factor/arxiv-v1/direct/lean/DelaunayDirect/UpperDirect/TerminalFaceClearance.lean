module

public import DelaunayDirect.UpperDirect.TerminalSiteExit
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace DelaunayDirect

open AffineMap EuclideanGeometry Set
open scoped RealInnerProductSpace

variable {S : Finset Point} {c d : Sphere Point} {P : Point}

private theorem linear_eq_zero_of_interior {T : Set Point} (f : Point →ᵃ[ℝ] ℝ)
    (hn : ∀ X ∈ T, 0 ≤ f X) (hp : P ∈ interior T) (hz : f P ≤ 0) : f.linear = 0 := by
  by_contra hne
  have ho : IsOpenMap f := isOpenMap_linear_iff.mp
    (f.linear.isOpenMap_of_finiteDimensional (LinearMap.surjective_iff_ne_zero.mpr hne))
  have h : f P ∈ interior (Ici 0) := ho.mapsTo_interior (show MapsTo f T (Ici 0) from hn) hp
  rw [interior_Ici] at h
  exact hz.not_gt h

open TerminalRefinement

namespace EmptyCircle

theorem power_le_on_cellHull (hd : EmptyCircle S d) (hr : 0 ≤ d.radius)
    (hp : P ∈ cellHull S c) : c.power P ≤ d.power P := by
  have h : cellHull S c ⊆ powerDifference d c ⁻¹' Ici 0 := by
    refine convexHull_min ?_ ((convex_Ici _).affine_preimage _)
    rintro X ⟨hx, hx'⟩
    change 0 ≤ d.power X - c.power X
    rw [(Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem hx')).mpr hx', sub_zero]
    exact (Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr (hd ⟨X, hx⟩)
  exact sub_nonneg.mp (h hp)

theorem eq_of_mem_interior_cellHull (hc : EmptyCircle S c) (hd : EmptyCircle S d)
    (hp : P ∈ interior (cellHull S c)) (hp' : P ∈ cellHull S d) : c = d := by
  have hr := dist_nonneg.trans (Metric.mem_closedBall.mp
    (cellHull_subset_closedBall S c (interior_subset hp)))
  have hr' := dist_nonneg.trans (Metric.mem_closedBall.mp (cellHull_subset_closedBall S d hp'))
  have he := le_antisymm (hd.power_le_on_cellHull hr' (interior_subset hp))
    (hc.power_le_on_cellHull hr hp')
  have hlin := linear_eq_zero_of_interior (powerDifference d c)
    (fun _ hx => sub_nonneg.mpr (hd.power_le_on_cellHull hr' hx)) hp (sub_nonpos.mpr he.ge)
  have hcenter : c.center = d.center := by
    have h := LinearMap.congr_fun hlin (c.center - d.center)
    change (2 : ℝ) * ⟪c.center - d.center, c.center - d.center⟫ = 0 at h
    exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero))
  rw [Sphere.power, Sphere.power, hcenter, sub_right_inj] at he
  exact Sphere.ext hcenter ((sq_eq_sq₀ hr hr').mp he)

end EmptyCircle

variable {D : LegalDelaunay S} {A B Q Z U V : S}

theorem LegalDelaunay.mem_of_edge_inter_interior_cellHull (D : LegalDelaunay S)
    (hc : EmptyCircle S c) (e : D.graph.Adj U V) (hp : P ∈ interior (cellHull S c))
    (he : P ∈ segment ℝ (U : Point) (V : Point)) : (U : Point) ∈ c ∧ (V : Point) ∈ c := by
  obtain ⟨d, hu, hv, hd⟩ := D.empty_circle e
  have hp' : P ∈ cellHull S d := (convex_convexHull ℝ _).segment_subset
    ((hd.mem_cellHull_iff U).mpr hu) ((hd.mem_cellHull_iff V).mpr hv) he
  rw [hc.eq_of_mem_interior_cellHull hd hp hp']
  exact ⟨hu, hv⟩

namespace TerminalRefinement.IncidentTriangle

theorem convexHull_subset_cellHull (h : IncidentTriangle D A B Q Z)
    (hc : IncidentCircle A B Q c) :
    convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point) ⊆ cellHull S c := by
  apply convexHull_mono
  exact insert_subset ⟨A.property, hc.left_mem⟩ (insert_subset ⟨B.property, hc.right_mem⟩
    (singleton_subset_iff.mpr ⟨Z.property, h.mem hc⟩))

private theorem exists_normal (h : IncidentTriangle D A B Q Z)
    (hc : IncidentCircle A B Q c) (e : D.graph.Adj U V)
    (hu : (U : Point) ∈ c) (hv : (V : Point) ∈ c) :
    ∃ n : Point, n ≠ 0 ∧ ⟪n, (V : Point) - U⟫ = 0 ∧
      ∀ X ∈ ({↑A, ↑B, ↑Z} : Set Point), 0 ≤ ⟪n, X - U⟫ := by
  have hoff : ∃ C ∈ ({A, B, Z} : Set S), (C : Point) ∉ line[ℝ, (U : Point), (V : Point)] := by
    by_contra! hall
    simp only [forall_mem_insert, forall_mem_singleton] at hall
    apply h.side.left_notMem
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne hall.1 hall.2.1
      (Subtype.coe_ne_coe.mpr h.edgeAB.ne)]
    exact hall.2.2
  obtain ⟨C, hC, ho⟩ := hoff
  have huv := Subtype.coe_ne_coe.mpr e.ne
  obtain ⟨n, hn, hp⟩ := exists_normal_toward huv ho
  have hne : n ≠ 0 := fun he => by simp [he] at hp
  have hmem : ∀ X ∈ ({A, B, Z} : Set S), (X : Point) ∈ c := by
    simp [hc.left_mem, hc.right_mem, h.mem hc]
  have hedges : ({A, B, Z} : Set S).Pairwise D.graph.Adj := by
    have : Std.Symm D.graph.Adj := D.graph.symm
    simp [pairwise_insert_of_symm, h.edgeAB, h.edgeAZ, h.edgeBZ]
  have hheight (X : S) (hx : X ∈ ({A, B, Z} : Set S)) : 0 ≤ ⟪n, (X : Point) - U⟫ := by
    by_cases hx' : (X : Point) ∈ line[ℝ, (U : Point), (V : Point)]
    · exact ((inner_sub_eq_zero_iff_mem_line huv hne hn).mpr hx').ge
    rcases eq_or_ne X C with rfl | hxc
    · exact hp.le
    have hs := D.sSameSide_of_cell_edges e (hedges hx hC hxc) hc.empty hu hv
      (hmem X hx) (hmem C hC) hx' ho
    exact ((sSameSide_iff_inner_pos huv hn hp).mp hs).le
  refine ⟨n, hne, hn, ?_⟩
  simp only [forall_mem_insert, forall_mem_singleton]
  exact ⟨hheight A (by simp), hheight B (by simp), hheight Z (by simp)⟩

theorem notMem_line_of_cell_edge (h : IncidentTriangle D A B Q Z)
    (hc : IncidentCircle A B Q c) (e : D.graph.Adj U V)
    (hu : (U : Point) ∈ c) (hv : (V : Point) ∈ c)
    (hp : P ∈ interior (convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point))) :
    P ∉ line[ℝ, (U : Point), (V : Point)] := by
  obtain ⟨n, hne, hn, hheight⟩ := h.exists_normal hc e hu hv
  let f : Point →ᵃ[ℝ] ℝ := AffineMap.mk' (fun X => ⟪n, X - U⟫) (innerₗ Point n)
    (U : Point) (by intro X; simp)
  have hsub : convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point) ⊆ f ⁻¹' Ici 0 :=
    convexHull_min (fun X hx => hheight X hx) ((convex_Ici _).affine_preimage f)
  intro hline
  have hz := (inner_sub_eq_zero_iff_mem_line (Subtype.coe_ne_coe.mpr e.ne) hne hn).mpr hline
  have hlin := linear_eq_zero_of_interior f (fun _ hx => hsub hx) hp hz.le
  exact hne (inner_self_eq_zero.mp (show ⟪n, n⟫ = 0 from LinearMap.congr_fun hlin n))

theorem interior_disjoint_edge (h : IncidentTriangle D A B Q Z) (e : D.graph.Adj U V) :
    Disjoint (interior (convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point)))
      (segment ℝ (U : Point) (V : Point)) := by
  obtain ⟨c, hc, _⟩ := h.onCircle
  refine disjoint_left.mpr fun P hp he => ?_
  obtain ⟨hu, hv⟩ := D.mem_of_edge_inter_interior_cellHull hc.empty e
    (interior_mono (h.convexHull_subset_cellHull hc) hp) he
  exact h.notMem_line_of_cell_edge hc e hu hv hp (mem_segment_iff_wbtw.mp he).mem_affineSpan

variable {Y W : Point}

private theorem openSegment_subset_interior_basis (b : AffineBasis (Fin 3) ℝ Point)
    (hy : Sbtw ℝ (b 0) Y (b 1))
    (hw : W = b 2 ∨ Sbtw ℝ (b 0) W (b 2) ∨ Sbtw ℝ (b 1) W (b 2)) :
    openSegment ℝ Y W ⊆ interior (convexHull ℝ (range b)) := by
  have hY : 0 < b.coord 0 Y ∧ 0 < b.coord 1 Y ∧ b.coord 2 Y = 0 := by
    obtain ⟨r, hr, rfl⟩ := hy.mem_image_Ioo
    simp [apply_lineMap, lineMap_apply_ring, b.coord_apply, hr.1, hr.2]
  have hW : 0 ≤ b.coord 0 W ∧ 0 ≤ b.coord 1 W ∧ 0 < b.coord 2 W := by
    rcases hw with rfl | hw | hw
    · simp [b.coord_apply]
    all_goals
      obtain ⟨r, hr, rfl⟩ := hw.mem_image_Ioo
      simp [apply_lineMap, lineMap_apply_ring, b.coord_apply, hr.1, hr.2.le]
  rw [b.interior_convexHull, openSegment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩ i
  rw [apply_lineMap, lineMap_apply_ring]
  have ht' := sub_pos.mpr ht.2
  fin_cases i
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' hY.1) (mul_nonneg ht.1.le hW.1)
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' hY.2.1) (mul_nonneg ht.1.le hW.2.1)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ht'.le hY.2.2.ge) (mul_pos ht.1 hW.2.2)

theorem openSegment_subset_interior (h : IncidentTriangle D A B Q Z)
    (hy : Sbtw ℝ (A : Point) Y (B : Point))
    (hw : W = Z ∨ Sbtw ℝ (A : Point) W (Z : Point) ∨ Sbtw ℝ (B : Point) W (Z : Point)) :
    openSegment ℝ Y W ⊆ interior (convexHull ℝ ({↑A, ↑B, ↑Z} : Set Point)) := by
  have hi := affineIndependent_iff_not_collinear_set.mpr
    (D.not_collinear_of_triangle h.edgeAB h.edgeBZ h.edgeAZ)
  let b : AffineBasis (Fin 3) ℝ Point := ⟨![(A : Point), B, Z], hi,
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Point])⟩
  have hb : range b = ({↑A, ↑B, ↑Z} : Set Point) := by
    change range ![(A : Point), B, Z] = _
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]
  rw [← hb]
  exact openSegment_subset_interior_basis b hy hw

theorem exit_clear (h : IncidentTriangle D A B Q Z)
    (hy : Sbtw ℝ (A : Point) Y (B : Point))
    (hw : W = Z ∨ Sbtw ℝ (A : Point) W (Z : Point) ∨ Sbtw ℝ (B : Point) W (Z : Point))
    (e : D.graph.Adj U V) :
    Disjoint (openSegment ℝ Y W) (segment ℝ (U : Point) (V : Point)) :=
  (h.interior_disjoint_edge e).mono_left (h.openSegment_subset_interior hy hw)

end TerminalRefinement.IncidentTriangle

end DelaunayDirect
