module

public import DelaunayDirect.LowerGP.FaceCircle
public import DelaunayDirect.LowerGP.FaceSupport
public import DelaunayDirect.LowerGP.Maximality

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open EuclideanGeometry Real Set

namespace Face.Clockwise

variable {G F : Face Site} (hG : G.Clockwise) (hF : F.Clockwise) (he : F.edge = G.edge.swap)
include hF he

theorem circumcircle_power_apex :
    G.circumcircle.power F.apex.point =
      -orient F.src.point F.dst.point F.apex.point * (cot G.angle + cot F.angle) := by
  have hs : F.src = G.dst := congrArg Prod.fst he
  have hd : F.dst = G.src := congrArg Prod.snd he
  rw [G.circumcircle_power, ← hF.heightPlane_apex, heightPlane_sub_of_reverse he,
    ← hs, ← hd, orient_swap_left]

include hG

theorem circumcircle_radius_le_dist_apex_iff :
    G.circumcircle.radius ≤ dist F.apex.point G.circumcircle.center ↔ G.angle + F.angle ≤ π := by
  rw [← Sphere.power_nonneg_iff_radius_le_dist_center G.circumcircle_radius_nonneg,
    hF.circumcircle_power_apex he, mul_nonneg_iff_of_pos_left (neg_pos.mpr hF),
    hG.cot_add_cot_nonneg_iff hF]

theorem circumcircle_radius_lt_dist_apex_iff :
    G.circumcircle.radius < dist F.apex.point G.circumcircle.center ↔ G.angle + F.angle < π := by
  rw [← Sphere.power_pos_iff_radius_lt_dist_center G.circumcircle_radius_nonneg,
    hF.circumcircle_power_apex he, mul_pos_iff_of_pos_left (neg_pos.mpr hF),
    hG.cot_add_cot_pos_iff hF]

end Face.Clockwise

namespace RhombusSort

variable {n k : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {i j : Fin D.faces.length} {G : Face D.Vertex} {J : Hinge D.Vertex}

namespace Sorted

variable {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem face_emptyCircle (i : Fin D.faces.length) :
    EmptyCircle D.sitePoints ((D.faces.get i).map D.site).circumcircle :=
  fun z => (Face.circumcircle_radius_le_dist_iff _ _).mpr (H.heightPlane_le_norm_sq i z.property)

theorem faceSide_emptyCircle (hg : G ∈ D.faceSides) :
    EmptyCircle D.sitePoints (G.map D.site).circumcircle :=
  fun z => (Face.circumcircle_radius_le_dist_iff _ _).mpr
    (H.faceSide_heightPlane_le_norm_sq hg z.property)

theorem site_mem_circumcircle_iff (i : Fin D.faces.length) (u : D.Vertex) :
    (D.site u).point ∈ ((D.faces.get i).map D.site).circumcircle ↔
      (D.site u).point ∈ D.equalityRegion i := by
  rw [Face.mem_circumcircle_iff, H.site_mem_equalityRegion_iff]

theorem circumcircle_radius_lt_dist_iff_notMem_equalityRegion (i : Fin D.faces.length)
    (u : D.Vertex) :
    let c := ((D.faces.get i).map D.site).circumcircle
    c.radius < dist (D.site u).point c.center ↔ (D.site u).point ∉ D.equalityRegion i := by
  dsimp only
  have hle := H.face_emptyCircle i (H.vertexEquiv u)
  rw [H.coe_vertexEquiv] at hle
  rw [← H.site_mem_circumcircle_iff, mem_sphere, lt_iff_le_and_ne, and_iff_right hle, ne_comm]

theorem sideGraph_empty_circle {p q : D.sitePoints} (hpq : H.sideGraph.Adj p q) :
    ∃ c : Sphere Point, (p : Point) ∈ c ∧ (q : Point) ∈ c ∧ EmptyCircle D.sitePoints c := by
  obtain ⟨G, hg, heq⟩ := H.sideGraph_adj_iff.mp hpq
  have hs := (G.map D.site).src_mem_circumcircle
  have hd := (G.map D.site).dst_mem_circumcircle
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, hs, hd, H.faceSide_emptyCircle hg⟩
  · exact ⟨_, hd, hs, H.faceSide_emptyCircle hg⟩

def legalDelaunay : LegalDelaunay D.sitePoints where
  card_ge := le_trans (by decide : 2 ≤ 4) H.four_le_card_sitePoints
  graph := H.sideGraph
  clear := fun _ _ => H.sideGraph_clear
  noncrossing := fun _ _ => H.sideGraph_noncrossing
  maximal := H.sideGraph_maximal
  empty_circle := fun _ _ => H.sideGraph_empty_circle

@[simp] theorem legalDelaunay_graph : H.legalDelaunay.graph = H.sideGraph := rfl

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
