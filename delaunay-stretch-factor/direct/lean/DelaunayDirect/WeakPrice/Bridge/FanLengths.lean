module

public import DelaunayDirect.WeakPrice.Bridge.FanGraph
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonPlacement
public import Mathlib.Geometry.Euclidean.Congruence

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open EuclideanGeometry Real

theorem Polygon.ValidLengths.relabel {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {P : Polygon ι} {L : Sym2 ι → ℝ} {K : Sym2 κ → ℝ} (hL : P.ValidLengths L)
    (e : ι ↪ κ) (hw : ∀ p, K (p.map e) = L p) : (P.relabel e).ValidLengths K where
  pos p hp := by
    rw [Polygon.edges_relabel] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact (hL.pos q hq).trans_eq (hw q).symm
  triangle a b c hf := by
    obtain ⟨ha, hb, hc⟩ := Polygon.vertices_of_face hf
    rw [Polygon.vertices_relabel] at ha hb hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hc
    have h (i j : ι) : K s(e i, e j) = L s(i, j) := hw s(i, j)
    rw [h, h, h]
    exact hL.triangle x y z ((P.mem_relabel_faces e {x, y, z}).mp (by simpa using hf))

namespace FanCap.Base

variable {b : ℕ} {X : Type} {F : FanCap b} {G : WeightedGraph X} (B : F.Base G)

theorem dist_eq_weight_of_inFan {x y : F.WithFan X} (hx : B.InFan x) (hy : B.InFan y)
    (hne : x ≠ y) : dist (B.develop x) (B.develop y) = B.attach.weight s(x, y) := by
  change _ = B.cost x y
  cases x <;> cases y <;> try rfl
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · rw [cost, B.develop_u, B.develop_v, dist_comm, F.dist_base, B.length_eq]
  · rw [cost, B.develop_v, B.develop_u, F.dist_base, Sym2.eq_swap, B.length_eq]
  · exact (hne rfl).elim

variable [DecidableEq X]

theorem inFan_of_mem_fanFace (i : Fin (F.J - 1)) (x : F.WithFan X) (hx : x ∈ B.fanFace i) :
    B.InFan x := by
  simp only [fanFace, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl rfl
  · rcases F.rimIndex_cases i with ⟨j, hij⟩ | rfl
    · rw [B.nextRim_of_succ hij]
      exact trivial
    · rw [nextRim_last]
      exact Or.inr rfl
  · exact trivial

theorem fanFace_noncollinear (i : Fin (F.J - 1)) :
    ¬ Collinear ℝ (B.develop '' (B.fanFace i : Set (F.WithFan X))) := by
  rw [fanFace, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_pair, B.develop_u, B.develop_nextRim,
    Set.pair_comm, Set.insert_comm]
  exact F.face_noncollinear (i := i.val + 2) (by omega) (by omega)

theorem fanFace_triangle (i : Fin (F.J - 1)) {x y z : F.WithFan X}
    (he : B.fanFace i = {x, y, z}) :
    B.attach.weight s(x, y) < B.attach.weight s(x, z) + B.attach.weight s(y, z) := by
  have hc : (B.fanFace i).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨B.center_ne_nextRim i, by simp, B.nextRim_ne_tip i⟩
  have hm := B.inFan_of_mem_fanFace i
  have hn := B.fanFace_noncollinear i
  rw [he] at hc hm hn
  obtain ⟨hxy, hxz, hyz⟩ := Finset.card_triple_eq_three_iff.mp hc
  have hx := hm x (by simp)
  have hy := hm y (by simp)
  have hz := hm z (by simp)
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_pair] at hn
  rw [← B.dist_eq_weight_of_inFan hx hy hxy, ← B.dist_eq_weight_of_inFan hx hz hxz,
    ← B.dist_eq_weight_of_inFan hy hz hyz]
  exact ((Polygon.not_collinear_iff_triangle_bounds ..).mp hn).2

variable {P : Polygon X} (h : s(B.u, B.v) ∈ P.boundary)

theorem oldPolygon_validLengths (hL : P.ValidLengths G.weight) :
    (F.oldPolygon P).ValidLengths B.attach.weight :=
  hL.relabel Function.Embedding.inl B.weight_map_inl

theorem fanPolygon_validLengths (hL : P.ValidLengths G.weight) :
    (B.fanPolygon h).ValidLengths B.attach.weight where
  pos e he := by
    change e ∈ ((B.fanPolygon h).edges : Set _) at he
    rw [B.fanPolygon_edges_union h] at he
    rcases he with ⟨p, hp, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [weight_map_inl]
      exact hL.pos p hp
    · rw [weight_spokeEdge]
      exact zero_lt_one.trans_le (F.one_le_spoke (by omega) (by omega))
    · rw [weight_rimEdge]
      exact zero_lt_one
  triangle x y z hf := by
    rcases (B.mem_fanPolygon_faces_iff h _).mp hf with ⟨i, hi⟩ | ho
    · exact B.fanFace_triangle i hi
    · exact (B.oldPolygon_validLengths hL).triangle x y z ho

def fanCenter : (B.fanPolygon h).vertices :=
  ⟨.inl B.u, (B.inl_mem_fanPolygon_vertices h B.u).mpr
    (Polygon.edge_vertices (P.boundary_subset_edges h)).2.1⟩

def fanTip (i : Fin (F.J - 1)) : (B.fanPolygon h).vertices :=
  ⟨.inr i, B.inr_mem_fanPolygon_vertices h i⟩

def fanNext (i : Fin (F.J - 1)) : (B.fanPolygon h).vertices :=
  ⟨B.nextRim i, (Polygon.vertices_of_face (B.fanFace_mem_fanPolygon_faces h i)).2.1⟩

@[simp] theorem fanCenter_val : (B.fanCenter h).val = .inl B.u := rfl

@[simp] theorem fanTip_val (i : Fin (F.J - 1)) : (B.fanTip h i).val = .inr i := rfl

@[simp] theorem fanNext_val (i : Fin (F.J - 1)) : (B.fanNext h i).val = B.nextRim i := rfl

theorem fanNext_of_succ {i j : Fin (F.J - 1)} (hij : i.val + 1 = j.val) :
    B.fanNext h i = B.fanTip h j :=
  Subtype.ext (B.nextRim_of_succ hij)

variable {Y : (B.fanPolygon h).vertices → Point}
  (hY : (B.fanPolygon h).RealizesLengths B.attach.weight Y)

include hY

theorem fanFace_distances (i : Fin (F.J - 1)) :
    dist (Y (B.fanCenter h)) (Y (B.fanTip h i)) = F.spoke (i.val + 1) ∧
    dist (Y (B.fanTip h i)) (Y (B.fanNext h i)) = 1 ∧
    dist (Y (B.fanNext h i)) (Y (B.fanCenter h)) = F.spoke (i.val + 2) := by
  obtain ⟨hn, ht, hr⟩ := Polygon.edges_of_face (B.fanFace_mem_fanPolygon_faces h i)
  rw [dist_comm (Y (B.fanTip h i)), dist_comm (Y (B.fanNext h i)) (Y (B.fanCenter h))]
  exact ⟨(hY _ _ ht).trans (B.weight_spokeEdge i), (hY _ _ hr).trans (B.weight_rimEdge i),
    (hY _ _ hn).trans (B.weight_nextSpoke i)⟩

theorem fanFace_congruent (i : Fin (F.J - 1)) :
    Congruent ![Y (B.fanCenter h), Y (B.fanTip h i), Y (B.fanNext h i)]
      ![(0 : Point), F.point (i.val + 1), F.point (i.val + 2)] := by
  obtain ⟨ht, hr, hn⟩ := B.fanFace_distances h hY i
  apply side_side_side
  · rw [ht, dist_comm, F.dist_spoke (by omega) (by omega)]
  · exact hr.trans (F.dist_step (i.val + 1)).symm
  · rw [hn, F.dist_spoke (by omega) (by omega)]

theorem fanFace_angles (i : Fin (F.J - 1)) :
    ∠ (Y (B.fanTip h i)) (Y (B.fanCenter h)) (Y (B.fanNext h i)) = F.d₀ ∧
    ∠ (Y (B.fanCenter h)) (Y (B.fanTip h i)) (Y (B.fanNext h i)) =
      π - F.θ (i.val + 2) ∧
    ∠ (Y (B.fanCenter h)) (Y (B.fanNext h i)) (Y (B.fanTip h i)) = F.θ (i.val + 1) := by
  have hc := B.fanFace_congruent h hY i
  obtain ⟨ha, hb, hd⟩ := F.triangle_angles (i := i.val + 2) (by omega) (by omega)
  exact ⟨(angle_eq_of_congruent hc 1 0 2).trans ha,
    (angle_eq_of_congruent hc 0 1 2).trans hb, (angle_eq_of_congruent hc 0 2 1).trans hd⟩

theorem fanFace_firstSpoke_angle :
    ∠ (Y (B.fanCenter h)) (Y (B.fanNext h F.firstRimIndex))
      (Y (B.fanTip h F.firstRimIndex)) = F.d₀ := by
  rw [(B.fanFace_angles h hY F.firstRimIndex).2.2, firstRimIndex_val, Nat.zero_add, θ_one]

theorem fanFace_base_angle :
    ∠ (Y (B.fanCenter h)) (Y (B.fanTip h F.lastRimIndex))
      (Y (B.fanNext h F.lastRimIndex)) = π - F.β := by
  rw [(B.fanFace_angles h hY F.lastRimIndex).2.1, lastRimIndex_spec, θ_J]

end FanCap.Base

end DelaunayDirect.WeakPrice.UnitPolygon
