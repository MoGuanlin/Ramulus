module

public import DelaunayDirect.WeakPrice.Bridge.FanLengths

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open EuclideanGeometry Real

namespace Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {a b c d x y w z : ι}

theorem triple_eq_of_pair (he : s(x, y) = s(a, b)) (w : ι) :
    ({x, y, w} : Finset ι) = {a, b, w} := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.insert_comm ..

theorem tip_eq_of_boundary (hw : {x, y, w} ∈ P.faces) (he : s(x, y) = s(a, b))
    (hb : s(a, b) ∈ P.boundary) (hc : {a, b, c} ∈ P.faces) : w = c := by
  rw [triple_eq_of_pair he] at hw
  by_contra hne
  exact Finset.disjoint_left.mp P.disjoint_boundary_hinges hb (hinge_of_two_tips hw hc hne)

theorem tips_eq_of_incident (hw : {x, y, w} ∈ P.faces) (hz : {x, y, z} ∈ P.faces)
    (hne : w ≠ z) (he : s(x, y) = s(a, b))
    (hi : P.incident s(a, b) = {{a, b, c}, {a, b, d}}) : s(w, z) = s(c, d) := by
  rw [triple_eq_of_pair he] at hw hz
  have ht := (incident_of_two_tips hw hz hne).symm.trans hi
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff] at ht
  exact Sym2.eq_iff.mpr (ht.imp (And.imp (tip_eq_of_face_eq hw) (tip_eq_of_face_eq hz))
    (And.imp (tip_eq_of_face_eq hw) (tip_eq_of_face_eq hz)))

theorem angle_eq_of_pair (Y : P.vertices → Point) {x y a b : P.vertices}
    (he : s(x.val, y.val) = s(a.val, b.val)) (w : P.vertices) :
    ∠ (Y x) (Y w) (Y y) = ∠ (Y a) (Y w) (Y b) := by
  have hp : s(x, y) = s(a, b) := Sym2.map.injective Subtype.val_injective he
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact angle_comm ..

end Polygon

namespace FanCap.Base

variable {b : ℕ} {X : Type} {F : FanCap b} {G : WeightedGraph X}
    (B : F.Base G) {i j : Fin (F.J - 1)}

variable [DecidableEq X] {P : Polygon X} (h : s(B.u, B.v) ∈ P.boundary)

theorem fanFace_of_succ (hij : i.val + 1 = j.val) :
    B.fanFace j = {Sum.inl B.u, B.nextRim i, B.nextRim j} := by
  rw [fanFace, B.nextRim_of_succ hij, Finset.pair_comm]

theorem fanPolygon_incident_nextSpoke (hij : i.val + 1 = j.val) :
    (B.fanPolygon h).incident (B.nextSpoke i) = {B.fanFace i, B.fanFace j} := by
  have hne : Sum.inr i ≠ B.nextRim j := by
    intro he
    have hji := B.le_of_inr_mem_fanFace (i := j) (j := i) (by rw [he]; simp [fanFace])
    omega
  have hj := B.fanFace_mem_fanPolygon_faces h j
  rw [B.fanFace_of_succ hij] at hj ⊢
  exact Polygon.incident_of_two_tips (B.fanFace_mem_fanPolygon_faces h i) hj hne

variable {x y w z : (B.fanPolygon h).vertices}

theorem fanPolygon_spoke_tips (hij : i.val + 1 = j.val)
    (he : s(x.val, y.val) = B.nextSpoke i)
    (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (hz : {x.val, y.val, z.val} ∈ (B.fanPolygon h).faces) (hne : w ≠ z) :
    s(w, z) = s(B.fanTip h i, B.fanNext h j) := by
  have hi := B.fanPolygon_incident_nextSpoke h hij
  rw [B.fanFace_of_succ hij] at hi
  exact Sym2.map.injective Subtype.val_injective
    (Polygon.tips_eq_of_incident hw hz (Subtype.coe_ne_coe.mpr hne) he hi)

theorem fanPolygon_incident_base {c : X} (hc : {B.u, B.v, c} ∈ P.faces) :
    (B.fanPolygon h).incident s(Sum.inl B.u, Sum.inl B.v) =
      {B.fanFace F.lastRimIndex, {Sum.inl B.u, Sum.inl B.v, Sum.inl c}} := by
  have hold := (B.map_mem_fanPolygon_faces_iff h _).mpr hc
  simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.inl_apply] at hold
  have hnew := B.fanFace_mem_fanPolygon_faces h F.lastRimIndex
  rw [fanFace, nextRim_last] at hnew ⊢
  exact Polygon.incident_of_two_tips hnew hold (by simp)

theorem fanPolygon_base_tips (he : s(x.val, y.val) = s(Sum.inl B.u, Sum.inl B.v))
    (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (hz : {x.val, y.val, z.val} ∈ (B.fanPolygon h).faces) (hne : w ≠ z) :
    ∃ c : X, {B.u, B.v, c} ∈ P.faces ∧
      s(w.val, z.val) = s(Sum.inr F.lastRimIndex, Sum.inl c) := by
  obtain ⟨f, ⟨hf, hs⟩, _⟩ := Polygon.incident_boundary h
  obtain ⟨c, rfl⟩ := Polygon.exists_tip_of_side hf hs
  have hi := B.fanPolygon_incident_base h hf
  rw [fanFace, nextRim_last] at hi
  exact ⟨c, hf, Polygon.tips_eq_of_incident hw hz (Subtype.coe_ne_coe.mpr hne) he hi⟩

variable {Y : (B.fanPolygon h).vertices → Point}
    (hY : (B.fanPolygon h).RealizesLengths B.attach.weight Y)

include hY

theorem fanFace_spoke_angle_add (hij : i.val + 1 = j.val) :
    ∠ (Y (B.fanCenter h)) (Y (B.fanTip h i)) (Y (B.fanNext h i)) +
      ∠ (Y (B.fanCenter h)) (Y (B.fanNext h j)) (Y (B.fanNext h i)) = π := by
  rw [(B.fanFace_angles h hY i).2.1, B.fanNext_of_succ h hij,
    (B.fanFace_angles h hY j).2.2, ← hij, sub_add_cancel]

theorem fanPolygon_spoke_angle_add (hij : i.val + 1 = j.val)
    (he : s(x.val, y.val) = B.nextSpoke i)
    (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (hz : {x.val, y.val, z.val} ∈ (B.fanPolygon h).faces) (hne : w ≠ z) :
    ∠ (Y x) (Y w) (Y y) + ∠ (Y x) (Y z) (Y y) = π := by
  have hp : s(x.val, y.val) = s((B.fanCenter h).val, (B.fanNext h i).val) := he
  rw [Polygon.angle_eq_of_pair Y hp w, Polygon.angle_eq_of_pair Y hp z]
  rcases Sym2.eq_iff.mp (B.fanPolygon_spoke_tips h hij he hw hz hne) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact B.fanFace_spoke_angle_add h hY hij
  · rw [add_comm]
    exact B.fanFace_spoke_angle_add h hY hij

theorem fanPolygon_base_angle (he : s(x.val, y.val) = s(Sum.inl B.u, Sum.inl B.v)) :
    let a := ∠ (Y x) (Y (B.fanTip h F.lastRimIndex)) (Y y)
    a = π - F.β ∧ a ∈ Set.Ioo 0 (s b / 16) := by
  have hp : s(x.val, y.val) =
      s((B.fanCenter h).val, (B.fanNext h F.lastRimIndex).val) := by
    rw [fanCenter_val, fanNext_val, nextRim_last, he]
  dsimp only
  rw [Polygon.angle_eq_of_pair Y hp, B.fanFace_base_angle h hY]
  exact ⟨rfl, F.base_margin⟩

theorem fanPolygon_base_angle_add (he : s(x.val, y.val) = s(Sum.inl B.u, Sum.inl B.v))
    (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (hz : {x.val, y.val, z.val} ∈ (B.fanPolygon h).faces) (hne : w ≠ z) :
    ∃ (c : X) (t : (B.fanPolygon h).vertices), {B.u, B.v, c} ∈ P.faces ∧ t.val = Sum.inl c ∧
      ∠ (Y x) (Y w) (Y y) + ∠ (Y x) (Y z) (Y y) =
        (π - F.β) + ∠ (Y x) (Y t) (Y y) := by
  obtain ⟨c, hc, ht⟩ := B.fanPolygon_base_tips h he hw hz hne
  have ha := (B.fanPolygon_base_angle h hY he).1
  rcases Sym2.eq_iff.mp ht with ⟨hw', hz'⟩ | ⟨hw', hz'⟩
  · refine ⟨c, z, hc, hz', ?_⟩
    rw [show w = B.fanTip h F.lastRimIndex from Subtype.ext hw', ha]
  · refine ⟨c, w, hc, hw', ?_⟩
    rw [add_comm, show z = B.fanTip h F.lastRimIndex from Subtype.ext hz', ha]

theorem fanPolygon_unit (he : s(x.val, y.val) = B.spokeEdge F.firstRimIndex ∨
    s(x.val, y.val) ∈ Set.range B.rimEdge) : dist (Y x) (Y y) = 1 := by
  have hb : s(x.val, y.val) ∈ (B.fanPolygon h).boundary ∧
      B.attach.weight s(x.val, y.val) = 1 := by
    rcases he with he | ⟨i, hi⟩
    · rw [he]
      exact ⟨(B.spokeEdge_mem_fanPolygon_boundary_iff h _).mpr rfl, B.weight_firstSpoke⟩
    · rw [← hi]
      exact ⟨B.rimEdge_mem_fanPolygon_boundary h i, B.weight_rimEdge i⟩
  exact (hY x y ((B.fanPolygon h).boundary_subset_edges hb.1)).trans hb.2

theorem fanPolygon_rim_angle (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (he : s(x.val, y.val) = B.rimEdge i) :
    w = B.fanCenter h ∧ ∠ (Y x) (Y w) (Y y) = F.d₀ := by
  have hf : {B.nextRim i, Sum.inr i, Sum.inl B.u} ∈ (B.fanPolygon h).faces := by
    rw [Finset.pair_comm, Finset.insert_comm]
    exact B.fanFace_mem_fanPolygon_faces h i
  have ht : w = B.fanCenter h := Subtype.ext (Polygon.tip_eq_of_boundary hw he
    (B.rimEdge_mem_fanPolygon_boundary h i) hf)
  have hp : s(x.val, y.val) = s((B.fanNext h i).val, (B.fanTip h i).val) := he
  refine ⟨ht, ?_⟩
  rw [ht, Polygon.angle_eq_of_pair Y hp, angle_comm]
  exact (B.fanFace_angles h hY i).1

theorem fanPolygon_firstSpoke_angle (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (he : s(x.val, y.val) = B.spokeEdge F.firstRimIndex) :
    w = B.fanNext h F.firstRimIndex ∧ ∠ (Y x) (Y w) (Y y) = F.d₀ := by
  have hf := B.fanFace_mem_fanPolygon_faces h F.firstRimIndex
  rw [fanFace, Finset.pair_comm] at hf
  have ht : w = B.fanNext h F.firstRimIndex := Subtype.ext (Polygon.tip_eq_of_boundary hw he
    ((B.spokeEdge_mem_fanPolygon_boundary_iff h _).mpr rfl) hf)
  have hp : s(x.val, y.val) = s((B.fanCenter h).val, (B.fanTip h F.firstRimIndex).val) := he
  refine ⟨ht, ?_⟩
  rw [ht, Polygon.angle_eq_of_pair Y hp, B.fanFace_firstSpoke_angle h hY]

theorem fanPolygon_exposed_edge (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (he : s(x.val, y.val) = B.spokeEdge F.firstRimIndex ∨ s(x.val, y.val) ∈ Set.range B.rimEdge) :
    let a := ∠ (Y x) (Y w) (Y y)
    dist (Y x) (Y y) = 1 ∧ a = F.d₀ ∧ a ∈ Set.Ioo 0 (π / 2) ∧ sin a ≤ 1 / R b := by
  have ha : ∠ (Y x) (Y w) (Y y) = F.d₀ := by
    rcases he with he | ⟨i, hi⟩
    · exact (B.fanPolygon_firstSpoke_angle h hY hw he).2
    · exact (B.fanPolygon_rim_angle h hY hw hi.symm).2
  dsimp only
  rw [ha]
  exact ⟨B.fanPolygon_unit h hY he, rfl, F.d₀_mem, F.sin_d₀_lt.le⟩

end FanCap.Base

end DelaunayDirect.WeakPrice.UnitPolygon
