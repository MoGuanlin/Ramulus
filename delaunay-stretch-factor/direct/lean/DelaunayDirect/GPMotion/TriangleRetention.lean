import DelaunayDirect.GPMotion.PolygonHeightSlopes
import DelaunayDirect.GPMotion.GeneralPositionSubdivision
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases

noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

theorem continuous_det_liftMatrix :
    Continuous (fun p : Fin 4 → Pt => (liftMatrix (x ∘ p) (y ∘ p)).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  fin_cases j <;> simp [liftMatrix, x, y] <;> fun_prop

def determinantSlack (p : Fin 4 → Pt) : ℝ :=
  (liftMatrix (x ∘ p) (y ∘ p)).det / orientDet (p 0) (p 1) (p 2)

theorem continuousAt_determinantSlack (p : Fin 4 → Pt)
    (hn : ¬Collinear ℝ ({p 0, p 1, p 2} : Set Pt)) : ContinuousAt determinantSlack p := by
  have hc : Continuous (fun r : Fin 4 → Pt => orientDet (r 0) (r 1) (r 2)) := by
    unfold orientDet planeCross x y
    fun_prop
  exact continuous_det_liftMatrix.continuousAt.div hc.continuousAt
    (mt (orientDet_eq_zero_iff_collinear _ _ _).mp hn)

theorem determinantSlack_eq (p : Fin 4 → Pt) {V : Triangle}
    (hv : (V.vertices : Set Pt) = {p 0, p 1, p 2}) :
    determinantSlack p = height (p 3) - (trianglePlane V).eval (p 3) := by
  have hn := V.noncollinear
  have he := trianglePlane_eqOn_vertices V
  rw [hv, ← orientDet_eq_zero_iff_collinear] at hn
  rw [hv] at he
  rw [determinantSlack, det_liftMatrix_eq_orient_mul_slack p (L := trianglePlane V)
    (he (by simp)) (he (by simp)) (he (by simp)), mul_div_cancel_left₀ _ hn]

variable {S : Finset Pt} {D : DelaunayTriangulation S} {T : Triangle}
  {q : S → Pt} {a b c i : S}

theorem IncidentTriangle.tendsto_determinantSlack (t : IncidentTriangle D a c T b.val) (i : S) :
    Tendsto (fun q : S → Pt => determinantSlack (q ∘ ![b, a, c, i])) (𝓝 Subtype.val)
      (𝓝 (height i.val - (trianglePlane T).eval i.val)) := by
  let f (q : S → Pt) := q ∘ ![b, a, c, i]
  have hc : Continuous f := continuous_pi fun _ => continuous_apply _
  have ht := (continuousAt_determinantSlack (f Subtype.val) t.noncollinear).tendsto.comp
    (hc.tendsto Subtype.val)
  rw [determinantSlack_eq (f Subtype.val) t.vertices] at ht
  exact ht

theorem eventually_eval_lt_height_of_not_contact (hT : T ∈ D.triangles)
    (hi : i.val ∉ (trianglePlane T).contacts S) :
    ∀ᶠ q : S → Pt in 𝓝 Subtype.val, ∀ h : PreservesOrientations Subtype.val q,
      (trianglePlane (h.movedTriangle hT)).eval (q i) < height (q i) := by
  obtain ⟨a, c, b, t⟩ := exists_incidentTriangle_of_mem hT
  have hg := ((triangle_support D hT).1 i.val i.property).lt_of_ne
    fun he => hi ⟨i.property, he⟩
  filter_upwards [tendsto_const_nhds.eventually_lt (t.tendsto_determinantSlack i)
    (sub_pos.mpr hg)] with q hq h
  rw [determinantSlack_eq (q ∘ ![b, a, c, i]) (t.vertices_movedTriangle h)] at hq
  exact sub_pos.mp hq

theorem eventually_exterior_slacks (D : DelaunayTriangulation S) :
    ∀ᶠ q : S → Pt in 𝓝 Subtype.val, ∃ h : PreservesOrientations Subtype.val q,
      ∀ (T : Triangle) (hT : T ∈ D.triangles) (i : S), i.val ∉ (trianglePlane T).contacts S →
        (trianglePlane (h.movedTriangle hT)).eval (q i) < height (q i) := by
  have hall : ∀ᶠ q : S → Pt in 𝓝 Subtype.val, ∀ T : D.triangles, ∀ i : S,
      i.val ∉ (trianglePlane T.val).contacts S → ∀ h : PreservesOrientations Subtype.val q,
        (trianglePlane (h.movedTriangle T.property)).eval (q i) < height (q i) := by
    simp only [eventually_all]
    exact fun T _ hi => eventually_eval_lt_height_of_not_contact T.property hi
  filter_upwards [eventually_preservesOrientations (Subtype.val : S → Pt), hall] with q h hq
  exact ⟨h, fun T hT i hi => hq ⟨T, hT⟩ i hi h⟩

def StrictLowerTriangles (D : DelaunayTriangulation S)
    (h : PreservesOrientations Subtype.val q) : Prop :=
  ∀ ⦃T : Triangle⦄ (hT : T ∈ D.triangles), ∀ z ∈ siteImage q,
    z ∉ (h.movedTriangle hT).vertices →
      (trianglePlane (h.movedTriangle hT)).eval z < height z

variable {w : S → Pt} {m : ℕ} {h : PreservesOrientations Subtype.val q}

theorem StrictAngleDirection.eventually_strictLowerTriangles_parabolaMotion
    (hw : StrictAngleDirection D w) (e : S ≃ Fin m) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∃ h : PreservesOrientations Subtype.val (parabolaMotion e Subtype.val w τ),
        StrictLowerTriangles D h := by
  have hext := (tendsto_parabolaMotion e Subtype.val w).eventually (eventually_exterior_slacks D)
  filter_upwards [hw.eventually_strict_polygon_slacks_parabolaMotion e,
    hext.filter_mono nhdsWithin_le_nhds] with τ hp he
  obtain ⟨h, hin⟩ := hp
  obtain ⟨_, hout⟩ := he
  refine ⟨h, fun T hT z hz hnv => ?_⟩
  obtain ⟨i, rfl⟩ := mem_siteImage_iff.mp hz
  by_cases hi : i.val ∈ (trianglePlane T).contacts S
  · exact hin T hT i hi (mt (h.mem_movedTriangle_iff hT).mpr hnv)
  · exact hout T hT i hi

theorem StrictLowerTriangles.support (hs : StrictLowerTriangles D h) (hT : T ∈ D.triangles) :
    let X := h.movedTriangle hT
    (trianglePlane X).Below (siteImage q) ∧
      (trianglePlane X).contacts (siteImage q) = (X.vertices : Set Pt) := by
  have hc := vertices_subset_trianglePlane_contacts
    (Finset.coe_subset.mpr (h.vertices_movedTriangle_subset hT))
  refine ⟨fun z hz => ?_, Set.Subset.antisymm (fun z hz => ?_) hc⟩
  · by_cases hx : z ∈ (h.movedTriangle hT).vertices
    · exact (hc hx).2.le
    · exact (hs hT z hz hx).le
  · by_contra hn
    exact (hs hT z hz.1 hn).ne hz.2

theorem trianglePlane_eval_lt_height_iff (V : Triangle) (z : Pt) :
    (trianglePlane V).eval z < height z ↔ V.circumdisk.radius < dist z V.circumdisk.center := by
  rw [← sub_pos, trianglePlane, LiftPlane.radial_slack, sub_pos,
    sq_lt_sq₀ V.circumdisk.radius_pos.le dist_nonneg]

theorem StrictLowerTriangles.strict_empty_disk (hs : StrictLowerTriangles D h)
    (hT : T ∈ D.triangles) :
    let X := h.movedTriangle hT
    ∀ z ∈ siteImage q, z ∉ X.vertices → X.circumdisk.radius < dist z X.circumdisk.center :=
  fun z hz hn => (trianglePlane_eval_lt_height_iff _ _).mp (hs hT z hz hn)

def RetainsTriangles (D : DelaunayTriangulation S)
    (E : DelaunayTriangulation (siteImage q)) : Prop :=
  ∀ T ∈ D.triangles, ∃ X ∈ E.triangles, (X.vertices : Set Pt) = movedVertices q T.vertices

theorem StrictLowerTriangles.retainsTriangles (hs : StrictLowerTriangles D h)
    (E : DelaunayTriangulation (siteImage q)) : RetainsTriangles D E := by
  intro T hT
  exact ⟨h.movedTriangle hT, mem_triangles_of_strict_empty_disk E
    (h.vertices_movedTriangle_subset hT) (hs.strict_empty_disk hT), h.vertices_movedTriangle hT⟩

namespace RetainsTriangles

variable {E : DelaunayTriangulation (siteImage q)} (hr : RetainsTriangles D E)
include hr

theorem movedTriangle_mem (h : PreservesOrientations Subtype.val q) (hT : T ∈ D.triangles) :
    h.movedTriangle hT ∈ E.triangles := by
  obtain ⟨X, hX, hv⟩ := hr T hT
  exact (triangle_eq_of_vertices_eq (Finset.coe_injective
    (hv.trans (h.vertices_movedTriangle hT).symm))) ▸ hX

theorem movedTriangles_subset (h : PreservesOrientations Subtype.val q)
    {A : Finset Triangle} (hA : A ⊆ D.triangles) : h.movedTriangles hA ⊆ E.triangles := by
  intro X hX
  obtain ⟨T, hT, rfl⟩ := (h.mem_movedTriangles hA).mp hX
  exact hr.movedTriangle_mem h (hA hT)

theorem adj (hq : Function.Injective q) {i j : S} (hij : D.graph.Adj i j) :
    E.graph.Adj (siteImageEquiv hq i) (siteImageEquiv hq j) := by
  obtain ⟨hne, T, hT, hi, hj⟩ := hij
  obtain ⟨X, hX, hv⟩ := hr T hT
  exact ⟨(siteImageEquiv hq).injective.ne hne, X, hX,
    hv.symm.subset (mem_movedVertices q hi), hv.symm.subset (mem_movedVertices q hj)⟩

end RetainsTriangles

theorem StrictLowerTriangles.existsUnique_retainsTriangles (hs : StrictLowerTriangles D h)
    (hg : GeneralPosition (siteImage q)) :
    ∃! E : DelaunayTriangulation (siteImage q), RetainsTriangles D E := by
  obtain ⟨T, hT⟩ := D.nonempty
  have h3 : 3 ≤ (siteImage q).card := (h.movedTriangle hT).card_vertices.ge.trans
    (Finset.card_le_card (h.vertices_movedTriangle_subset hT))
  let u := uniqueDelaunayTriangulation hg h3
  exact ⟨u.default, hs.retainsTriangles _, fun E _ => u.uniq E⟩

theorem StrictAngleDirection.eventually_triangleRetention_parabolaMotion
    (hw : StrictAngleDirection D w) (e : S ≃ Fin m) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      let q := parabolaMotion e Subtype.val w τ
      Function.Injective q ∧ GeneralPosition (siteImage q) ∧
        ∃! E : DelaunayTriangulation (siteImage q), RetainsTriangles D E := by
  filter_upwards [hw.eventually_strictLowerTriangles_parabolaMotion e,
    eventually_generalPosition_parabolaMotion e w Subtype.val_injective] with τ hs hg
  obtain ⟨_, hs⟩ := hs
  exact ⟨hg.1, hg.2, hs.existsUnique_retainsTriangles hg.2⟩

end DelaunayDirect.GPMotion
