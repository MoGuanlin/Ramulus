module

public import DelaunayDirect.WeakPrice.Bridge.FanExtension
public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonTests

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open EuclideanGeometry Real

namespace Polygon

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι}

def OppositeAngleLE (P : Polygon ι) (X : P.vertices → Point) (e : Sym2 ι) (θ : ℝ) : Prop :=
  ∀ ⦃u v w : P.vertices⦄, {u.val, v.val, w.val} ∈ P.faces → s(u.val, v.val) = e →
    ∠ (X u) (X w) (X v) ≤ θ

theorem oppositeAngleLE_iff_of_boundary {X : P.vertices → Point} {e : Sym2 ι} {θ : ℝ}
    {u v t : P.vertices} (hb : e ∈ P.boundary) (hf : {u.val, v.val, t.val} ∈ P.faces)
    (he : s(u.val, v.val) = e) :
    P.OppositeAngleLE X e θ ↔ ∠ (X u) (X t) (X v) ≤ θ := by
  subst e
  refine ⟨fun ha => ha hf rfl, ?_⟩
  intro ha x y w hw hp
  have ht : w = t := Subtype.ext (tip_eq_of_boundary hw hp hb hf)
  rwa [angle_eq_of_pair X hp, ht]

end Polygon

namespace FanCap.Base

variable {b : ℕ} {ι : Type} [DecidableEq ι] {F : FanCap b} {G : WeightedGraph ι}
    (B : F.Base G) {P : Polygon ι} (h : s(B.u, B.v) ∈ P.boundary)
    {X : P.vertices → Point} {Y : (B.fanPolygon h).vertices → Point}
    {u v r t : P.vertices} {x y w z : (B.fanPolygon h).vertices}

theorem fanOldVertex_face (hf : {u.val, v.val, t.val} ∈ P.faces) :
    {(B.fanOldVertex h u).val, (B.fanOldVertex h v).val, (B.fanOldVertex h t).val} ∈
      (B.fanPolygon h).faces := by
  simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.inl_apply,
    fanOldVertex_val] using (B.map_mem_fanPolygon_faces_iff h _).mpr hf

section Extension

variable (hext : ∀ v, Y (B.fanOldVertex h v) = X v)

include hext

theorem fanPolygon_oppositeAngleLE_iff {a c : ι} {θ : ℝ}
    (hb : s(Sum.inl a, Sum.inl c) ∈ (B.fanPolygon h).boundary) :
    (B.fanPolygon h).OppositeAngleLE Y s(Sum.inl a, Sum.inl c) θ ↔
      P.OppositeAngleLE X s(a, c) θ := by
  have hb' := ((B.inl_mem_fanPolygon_boundary_iff h a c).mp hb).2
  obtain ⟨u, v, t, he, hf⟩ := Polygon.exists_boundary_triple hb'
  have ht : {u.val, v.val, t.val} ∈ P.faces := hf ▸ (Polygon.boundaryFace hb').property
  have hp : s((B.fanOldVertex h u).val, (B.fanOldVertex h v).val) =
      s(Sum.inl a, Sum.inl c) := congrArg (Sym2.map Sum.inl) he.symm
  rw [Polygon.oppositeAngleLE_iff_of_boundary hb (B.fanOldVertex_face h ht) hp,
    Polygon.oppositeAngleLE_iff_of_boundary hb' ht he.symm, hext, hext, hext]

theorem fanPolygon_old_hinge_angle_add (hr : {u.val, v.val, r.val} ∈ P.faces)
    (ht : {u.val, v.val, t.val} ∈ P.faces) (hrt : r ≠ t)
    (he : s(x.val, y.val) = s((B.fanOldVertex h u).val, (B.fanOldVertex h v).val))
    (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (hz : {x.val, y.val, z.val} ∈ (B.fanPolygon h).faces) (hne : w ≠ z) :
    ∠ (Y x) (Y w) (Y y) + ∠ (Y x) (Y z) (Y y) =
      ∠ (X u) (X r) (X v) + ∠ (X u) (X t) (X v) := by
  have hi := Polygon.incident_of_two_tips (B.fanOldVertex_face h hr) (B.fanOldVertex_face h ht)
    (Subtype.coe_ne_coe.mpr ((B.fanOldVertex h).injective.ne hrt))
  have hp : s(w, z) = s(B.fanOldVertex h r, B.fanOldVertex h t) :=
    Sym2.map.injective Subtype.val_injective
      (Polygon.tips_eq_of_incident hw hz (Subtype.coe_ne_coe.mpr hne) he hi)
  rw [Polygon.angle_eq_of_pair Y he w, Polygon.angle_eq_of_pair Y he z]
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [hext]
  · simp only [hext, add_comm]

theorem fanPolygon_old_hinge_le_pi (hleg : P.LegalPlacement X)
    (hold : s(x.val, y.val) ∈ (F.oldPolygon P).hinges)
    (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (hz : {x.val, y.val, z.val} ∈ (B.fanPolygon h).faces) (hne : w ≠ z) :
    ∠ (Y x) (Y w) (Y y) + ∠ (Y x) (Y z) (Y y) ≤ π := by
  rw [oldPolygon, Polygon.hinges_relabel] at hold
  obtain ⟨q, hq, he⟩ := Finset.mem_map.mp hold
  obtain ⟨u, v, r, t, rfl, hr, ht, hrt, _⟩ := hleg.opposite.at_hinge hq
  rw [B.fanPolygon_old_hinge_angle_add h hext hr ht hrt he.symm hw hz hne]
  exact hleg.hinge hr ht hrt

variable (hY : (B.fanPolygon h).RealizesLengths B.attach.weight Y)

include hY

theorem fanPolygon_base_hinge_le_pi (hβ : P.OppositeAngleLE X s(B.u, B.v) F.β)
    (he : s(x.val, y.val) = s(Sum.inl B.u, Sum.inl B.v))
    (hw : {x.val, y.val, w.val} ∈ (B.fanPolygon h).faces)
    (hz : {x.val, y.val, z.val} ∈ (B.fanPolygon h).faces) (hne : w ≠ z) :
    ∠ (Y x) (Y w) (Y y) + ∠ (Y x) (Y z) (Y y) ≤ π := by
  obtain ⟨c, t, hc, ht, hsum⟩ := B.fanPolygon_base_angle_add h hY he hw hz hne
  obtain ⟨hu, hv, hc'⟩ := Polygon.vertices_of_face hc
  let a : P.vertices := ⟨B.u, hu⟩
  let d : P.vertices := ⟨B.v, hv⟩
  let k : P.vertices := ⟨c, hc'⟩
  have hp : s(x.val, y.val) = s((B.fanOldVertex h a).val, (B.fanOldVertex h d).val) := he
  rw [hsum, Polygon.angle_eq_of_pair Y hp, show t = B.fanOldVertex h k from Subtype.ext ht,
    hext, hext, hext, ← le_sub_iff_add_le', sub_sub_cancel]
  exact hβ (u := a) (v := d) (w := k) hc rfl

theorem oppositeAngleLE_of_fanPolygon_legalPlacement (hleg : (B.fanPolygon h).LegalPlacement Y) :
    P.OppositeAngleLE X s(B.u, B.v) F.β := by
  intro u v t ht he
  have hp : s((B.fanOldVertex h u).val, (B.fanOldVertex h v).val) =
      s(Sum.inl B.u, Sum.inl B.v) := congrArg (Sym2.map Sum.inl) he
  have hf : {(B.fanOldVertex h u).val, (B.fanOldVertex h v).val,
      (B.fanTip h F.lastRimIndex).val} ∈ (B.fanPolygon h).faces := by
    rw [Polygon.triple_eq_of_pair hp]
    simpa only [fanFace, nextRim_last, fanTip_val] using
      B.fanFace_mem_fanPolygon_faces h F.lastRimIndex
  have hne : B.fanTip h F.lastRimIndex ≠ B.fanOldVertex h t :=
    Subtype.coe_ne_coe.mp (by simp)
  have ha := hleg.entry_le_exit hf (B.fanOldVertex_face h ht) hne
  rwa [(B.fanPolygon_base_angle h hY hp).1, sub_sub_cancel, hext, hext, hext] at ha

theorem fanPolygon_legalPlacement_iff (hleg : P.LegalPlacement X)
    (hnY : (B.fanPolygon h).Nondegenerate Y) (hoY : (B.fanPolygon h).OppositeTips Y) :
    (B.fanPolygon h).LegalPlacement Y ↔ P.OppositeAngleLE X s(B.u, B.v) F.β := by
  refine ⟨B.oppositeAngleLE_of_fanPolygon_legalPlacement h hext hY, fun hβ => ⟨hnY, hoY, ?_⟩⟩
  intro x y w z hw hz hne
  have hh := Polygon.hinge_of_two_tips hw hz (Subtype.coe_ne_coe.mpr hne)
  rw [B.fanPolygon_hinges h, Finset.mem_union] at hh
  rcases hh with hnew | hold
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hnew
    rcases F.rimIndex_cases i with ⟨j, hij⟩ | rfl
    · exact (B.fanPolygon_spoke_angle_add h hY hij hi.symm hw hz hne).le
    · rw [nextSpoke, nextRim_last] at hi
      exact B.fanPolygon_base_hinge_le_pi h hext hY hβ hi.symm hw hz hne
  · exact B.fanPolygon_old_hinge_le_pi h hext hleg hold hw hz hne

end Extension

theorem existsUnique_fanPolygon_legal_extension (hX : P.RealizesLengths G.weight X)
    (hleg : P.LegalPlacement X) (hβ : P.OppositeAngleLE X s(B.u, B.v) F.β) :
    ∃! Y : (B.fanPolygon h).vertices → Point,
      (B.fanPolygon h).RealizesLengths B.attach.weight Y ∧ (B.fanPolygon h).LegalPlacement Y ∧
      ∀ v, Y (B.fanOldVertex h v) = X v := by
  obtain ⟨Y, ⟨hY, hnY, hoY, he⟩, hu⟩ :=
    B.existsUnique_fanPolygon_extension h hX hleg.nondegenerate hleg.opposite
  refine ⟨Y, ⟨hY, (B.fanPolygon_legalPlacement_iff h he hY hleg hnY hoY).mpr hβ, he⟩, ?_⟩
  rintro Z ⟨hZ, hlZ, heZ⟩
  exact hu Z ⟨hZ, hlZ.nondegenerate, hlZ.opposite, heZ⟩

end FanCap.Base

end DelaunayDirect.WeakPrice.UnitPolygon
