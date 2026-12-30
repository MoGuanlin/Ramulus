module

public import DelaunayDirect.GPMotion.VertexFan
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
import DelaunayDirect.GPMotion.GenericSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

namespace CoordinatePlane

scoped instance : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩

scoped instance : Module.Oriented ℝ Pt (Fin 2) :=
  ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation⟩

end CoordinatePlane

open EuclideanGeometry Filter Topology
open scoped Classical Real CoordinatePlane

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T : Triangle}
    {i u v : S} {d r x y : Pt}

theorem IncidentTriangle.oangle_sign_ne_zero {b : Pt} (h : IncidentTriangle D u v T b) :
    (∡ u.val b v.val).sign ≠ 0 := by
  rw [ne_eq, oangle_sign_eq_zero_iff_collinear, Set.insert_comm]
  exact h.noncollinear

theorem exists_positive_sector (hT : T ∈ vertexTriangles D i) :
    ∃ u v : S, IncidentTriangle D u v T i.val ∧ (∡ u.val i.val v.val).sign = 1 := by
  obtain ⟨u, v, h⟩ := exists_incidentTriangle_at_vertex hT
  rcases (∡ u.val i.val v.val).sign.trichotomy with hs | hs | hs
  · exact ⟨v, u, h.symm, by rw [oangle_rev, Real.Angle.sign_neg, hs, neg_neg]⟩
  · exact (h.oangle_sign_ne_zero hs).elim
  · exact ⟨u, v, h, hs⟩

theorem IncidentTriangle.mem_interior_vertexSector_iff_sign (h : IncidentTriangle D u v T i.val)
    (hs : (∡ u.val i.val v.val).sign = 1) :
    d ∈ interior (vertexSector T i) ↔
      (o.oangle (u.val - i.val) d).sign = 1 ∧ (o.oangle d (v.val - i.val)).sign = 1 := by
  change (o.oangle (u.val - i.val) (v.val - i.val)).sign = 1 at hs
  rw [h.mem_interior_vertexSector_iff]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [o.oangle_sign_smul_add_smul_right, o.oangle_sign_smul_add_smul_left, hs, mul_one,
      mul_one, sign_eq_one_iff, sign_eq_one_iff]
    exact ⟨hb, ha⟩
  · intro hd
    have he := h.eq_smul_add_smul_vertexCoords d
    rw [he, o.oangle_sign_smul_add_smul_right, o.oangle_sign_smul_add_smul_left, hs,
      mul_one, mul_one, sign_eq_one_iff, sign_eq_one_iff] at hd
    exact ⟨_, _, hd.2, hd.1, he⟩

theorem IncidentTriangle.neg_mem_interior_vertexSector_iff (h : IncidentTriangle D u v T i.val)
    (hs : (∡ u.val i.val v.val).sign = 1) :
    -r ∈ interior (vertexSector T i) ↔
      (o.oangle r (u.val - i.val)).sign = 1 ∧ (o.oangle r (v.val - i.val)).sign = -1 := by
  rw [h.mem_interior_vertexSector_iff_sign hs, o.oangle_sign_neg_right, o.oangle_rev r,
    Real.Angle.sign_neg, neg_neg, o.oangle_sign_neg_left, neg_eq_iff_eq_neg]

structure FanReference (D : DelaunayTriangulation S) (i : S) (r : Pt) : Prop where
  ne_zero : r ≠ 0
  transverse : ∀ j, D.graph.Adj i j → (o.oangle r (j.val - i.val)).sign ≠ 0

theorem dense_fanReference (D : DelaunayTriangulation S) (i : S) :
    Dense {r | FanReference D i r} := by
  let L (j : S) := line[ℝ, (0 : Pt), j.val - i.val]
  refine Dense.mono ?_ (open_dense_off_subspaces L fun _ h =>
    affineSpan_eq_top_iff_not_collinear.mp h (collinear_pair ℝ _ _)).2
  intro r hr
  refine ⟨fun he => hr i (he ▸ left_mem_affineSpan_pair ℝ _ _), ?_⟩
  intro j hj hz
  rw [o.oangle_rev, Real.Angle.sign_neg, SignType.neg_eq_zero_iff, Real.Angle.sign_eq_zero_iff,
    o.oangle_eq_zero_or_eq_pi_iff_right_eq_smul] at hz
  obtain ⟨a, ha⟩ := hz.resolve_left (sub_ne_zero.mpr (Subtype.val_injective.ne hj.ne.symm))
  apply hr j
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨a, by rw [AffineMap.lineMap_apply_module', sub_zero, add_zero, ← ha]⟩

theorem exists_fanReference (D : DelaunayTriangulation S) (i : S) :
    ∃ r, FanReference D i r :=
  (dense_fanReference D i).nonempty

theorem FanReference.avoids (hr : FanReference D i r) (j : S) (hj : D.graph.Adj i j) :
    ¬SameRay ℝ (-r) (j.val - i.val) := by
  intro h
  apply hr.transverse j hj
  have he := congrArg Real.Angle.sign (o.oangle_eq_zero_iff_sameRay.mpr h)
  rwa [o.oangle_sign_neg_left, Real.Angle.sign_zero, SignType.neg_eq_zero_iff] at he

def fanArg (r x : Pt) : ℝ := (o.oangle r x).toReal

private theorem turn_eq_sub_arguments {α β δ : Real.Angle} (he : α + δ = β)
    (ha : α ≠ π) (hd : δ.sign = 1) :
    δ.toReal = β.toReal - α.toReal + if α.sign = 1 ∧ β.sign = -1 then 2 * π else 0 := by
  have hsum : ((α.toReal + δ.toReal : ℝ) : Real.Angle) = β := by
    rw [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal, he]
  have hα := α.toReal_le_pi.lt_of_ne (Real.Angle.toReal_eq_pi_iff.not.mpr ha)
  obtain ⟨hδ, hδ'⟩ := Real.Angle.toReal_mem_Ioo_iff_sign_pos.mpr hd
  rcases le_or_gt (α.toReal + δ.toReal) π with h | h
  · have hb : β.toReal = α.toReal + δ.toReal := by
      rw [← hsum, Real.Angle.toReal_coe_eq_self_iff]
      exact ⟨by linarith [α.neg_pi_lt_toReal], h⟩
    have hn : ¬(α.sign = 1 ∧ β.sign = -1) := by
      rintro ⟨hp, hn⟩
      linarith [(Real.Angle.toReal_mem_Ioo_iff_sign_pos.mpr hp).1,
        Real.Angle.toReal_neg_iff_sign_neg.mpr hn]
    rw [ite_eq_right hn, hb]
    ring
  · have hb : β.toReal = α.toReal + δ.toReal - 2 * π := by
      rw [← hsum, Real.Angle.toReal_coe_eq_self_sub_two_pi_iff]
      exact ⟨h, by linarith⟩
    have hp : α.sign = 1 := Real.Angle.toReal_mem_Ioo_iff_sign_pos.mp ⟨by linarith, hα⟩
    have hn : β.sign = -1 := Real.Angle.toReal_neg_iff_sign_neg.mp (by linarith)
    rw [ite_eq_left ⟨hp, hn⟩, hb]
    ring

theorem angle_eq_sub_fanArg (hr : r ≠ 0) (hx : o.oangle r x ≠ π)
    (hs : (o.oangle x y).sign = 1) :
    InnerProductGeometry.angle x y = fanArg r y - fanArg r x +
      if (o.oangle r x).sign = 1 ∧ (o.oangle r y).sign = -1 then 2 * π else 0 := by
  have hx' := o.left_ne_zero_of_oangle_sign_eq_one hs
  have hy' := o.right_ne_zero_of_oangle_sign_eq_one hs
  rw [o.angle_eq_abs_oangle_toReal hx' hy',
    abs_of_pos (Real.Angle.toReal_mem_Ioo_iff_sign_pos.mpr hs).1]
  exact turn_eq_sub_arguments (o.oangle_add hr hx' hy') hx hs

theorem IncidentTriangle.angle_eq_sub_fanArg (h : IncidentTriangle D u v T i.val)
    (hs : (∡ u.val i.val v.val).sign = 1) (hr : r ≠ 0)
    (hu : ¬SameRay ℝ (-r) (u.val - i.val)) :
    ∠ u.val i.val v.val = fanArg r (v.val - i.val) - fanArg r (u.val - i.val) +
      if -r ∈ interior (vertexSector T i) then 2 * π else 0 := by
  have hx : o.oangle r (u.val - i.val) ≠ π :=
    fun he => hu (sameRay_neg_swap.mpr (o.oangle_eq_pi_iff_sameRay_neg.mp he).2.2)
  change InnerProductGeometry.angle (u.val - i.val) (v.val - i.val) = _
  rw [GPMotion.angle_eq_sub_fanArg (y := v.val - i.val) hr hx hs,
    h.neg_mem_interior_vertexSector_iff hs]
  split_ifs <;> rfl

theorem eventually_oangle_sign_eq {X : Type*} [TopologicalSpace X] {a : X} {f g : X → Pt}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hs : (o.oangle (f a) (g a)).sign ≠ 0) :
    ∀ᶠ p in 𝓝 a, (o.oangle (f p) (g p)).sign = (o.oangle (f a) (g a)).sign := by
  have hc : ContinuousAt (fun p => o.oangle (f p) (g p)) a :=
    (o.continuousAt_oangle (x := (f a, g a)) (o.left_ne_zero_of_oangle_sign_ne_zero hs)
      (o.right_ne_zero_of_oangle_sign_ne_zero hs)).comp₂ hf hg
  obtain ⟨h₀, hπ⟩ := Real.Angle.sign_ne_zero_iff.mp hs
  have ht := ((Real.Angle.continuousAt_sign h₀ hπ).comp_of_eq hc rfl).tendsto
  rw [nhds_discrete SignType, tendsto_pure] at ht
  exact ht

theorem IncidentTriangle.eventually_triangleAngleAt_eq_sub_fanArg
    (h : IncidentTriangle D u v T i.val) (hs : (∡ u.val i.val v.val).sign = 1)
    (hr : FanReference D i r) :
    ∀ᶠ p in 𝓝 (Subtype.val : S → Pt), triangleAngleAt T i p =
      fanArg r (p v - p i) - fanArg r (p u - p i) +
        if -r ∈ interior (vertexSector T i) then 2 * π else 0 := by
  have hc (j : S) : ContinuousAt (fun p : S → Pt => p j - p i) Subtype.val :=
    ((continuous_apply j).sub (continuous_apply i)).continuousAt
  have hu := hr.transverse u h.rotate.adj
  have hv := hr.transverse v h.symm.rotate.adj
  change (o.oangle (u.val - i.val) (v.val - i.val)).sign = 1 at hs
  filter_upwards [eventually_oangle_sign_eq (hc u) (hc v) h.oangle_sign_ne_zero,
    eventually_oangle_sign_eq (continuousAt_const (y := r)) (hc u) hu,
    eventually_oangle_sign_eq (continuousAt_const (y := r)) (hc v) hv] with p hp hpu hpv
  rw [h.triangleAngleAt_eq, h.neg_mem_interior_vertexSector_iff hs]
  change InnerProductGeometry.angle (p u - p i) (p v - p i) = _
  rw [GPMotion.angle_eq_sub_fanArg hr.ne_zero (Real.Angle.sign_ne_zero_iff.mp (hpu.trans_ne hu)).2
    (hp.trans hs), hpu, hpv]
  split_ifs <;> rfl

end DelaunayDirect.GPMotion
