import DelaunayDirect.GPMotion.PolygonVertexSegment
import DelaunayDirect.GPMotion.StrictFolding
import Mathlib.Topology.LocallyFinite

noncomputable section

namespace DelaunayDirect.GPMotion

open AffineMap Filter
open scoped Topology

theorem LiftPlane.continuous_eval (L : LiftPlane) : Continuous L.eval :=
  (continuous_const.mul (continuous_const.inner continuous_id)).add continuous_const

namespace PolygonTriangulation

variable {V : Set Pt} (P : PolygonTriangulation V) {X Y : Triangle}

theorem planes_eqOn_inter (hX : X ∈ P.triangles) (hY : Y ∈ P.triangles) :
    Set.EqOn (trianglePlane X).eval (trianglePlane Y).eval (X.region ∩ Y.region) := by
  rw [P.common_face X hX Y hY]
  let E := {z | (trianglePlane X).eval z = (trianglePlane Y).eval z}
  have hc : Convex ℝ E := by
    intro x hx y hy s t _ _ hst
    simp only [E, Set.mem_ofPred_eq] at hx hy ⊢
    rw [LiftPlane.eval_combo _ _ _ hst, LiftPlane.eval_combo _ _ _ hst, hx, hy]
  change convexHull ℝ ((X.vertices : Set Pt) ∩ Y.vertices) ⊆ E
  refine convexHull_min ?_ hc
  exact fun _ hz => (trianglePlane_eqOn_vertices X hz.1).trans
    (trianglePlane_eqOn_vertices Y hz.2).symm

def interpolant (z : Pt) : ℝ := by
  classical
  exact if hz : ∃ X ∈ P.triangles, z ∈ X.region then (trianglePlane hz.choose).eval z else 0

theorem interpolant_eqOn (hX : X ∈ P.triangles) :
    Set.EqOn P.interpolant (trianglePlane X).eval X.region := by
  intro z hz
  have he : ∃ Y ∈ P.triangles, z ∈ Y.region := ⟨X, hX, hz⟩
  rw [interpolant, dite_eq_left he]
  exact P.planes_eqOn_inter he.choose_spec.1 hX ⟨he.choose_spec.2, hz⟩

theorem continuousOn_interpolant : ContinuousOn P.interpolant (convexHull ℝ V) := by
  have hf := locallyFinite_of_finite (fun X : P.triangles => X.val.region)
  refine (hf.continuousOn_iUnion (fun X => X.val.isClosed_region) (fun X =>
    (trianglePlane X.val).continuous_eval.continuousOn.congr
      (P.interpolant_eqOn X.property))).mono ?_
  intro z hz
  obtain ⟨X, hX, hzX⟩ := P.cover z hz
  exact Set.mem_iUnion.mpr ⟨⟨X, hX⟩, hzX⟩

end PolygonTriangulation

variable {S : Finset Pt} {D : DelaunayTriangulation S} {L : LiftPlane}
  {q : S → Pt} {h : PreservesOrientations Subtype.val q} {i : S}

namespace PolygonVertexSegment

variable {T A B : polygonTriangles D L} (g : PolygonVertexSegment h T i) {u t v : ℝ}

def interpolant : ℝ → ℝ :=
  (h.movedPolygonTriangulation D g.polygon).interpolant ∘ g.point

theorem movedPiece_mem (A : polygonTriangles D L) :
    h.movedPiece A ∈ (h.movedPolygonTriangulation D g.polygon).triangles :=
  (h.mem_movedPolygonTriangulation D g.polygon).mpr ⟨A.val, A.property, rfl⟩

theorem continuousOn_interpolant : ContinuousOn g.interpolant (Set.Icc 0 1) := by
  let P := h.movedPolygonTriangulation D g.polygon
  have hs := convexHull_mono (𝕜 := ℝ) (P.vertices_subset _ (g.movedPiece_mem T))
    (interior_subset g.inside)
  exact P.continuousOn_interpolant.comp g.continuous_point.continuousOn fun _ hr =>
    (convex_convexHull ℝ _).segment_subset hs
      (subset_convexHull ℝ _ (mem_movedVertices q g.contact)) (lineMap_mem_segment ℝ _ _ hr)

def planeHeight (A : polygonTriangles D L) (t : ℝ) : ℝ :=
  (trianglePlane (h.movedPiece A)).eval (g.point t)

def planeSlope (A : polygonTriangles D L) : ℝ :=
  g.planeHeight A 1 - g.planeHeight A 0

theorem planeHeight_sub (A : polygonTriangles D L) (u v : ℝ) :
    g.planeHeight A v - g.planeHeight A u = (v - u) * g.planeSlope A := by
  simp only [planeSlope, planeHeight, point, lineMap_apply_module,
    LiftPlane.eval_combo _ _ _ (sub_add_cancel 1 _)]
  ring

namespace Piece

variable {g}

theorem interpolant_eqOn (p : g.Piece u v A) :
    Set.EqOn g.interpolant (g.planeHeight A) (Set.Icc u v) :=
  fun _ ht => (h.movedPolygonTriangulation D g.polygon).interpolant_eqOn
    (g.movedPiece_mem A) (p.closed ht)

theorem interpolant_sub (p : g.Piece u v A) :
    g.interpolant v - g.interpolant u = (v - u) * g.planeSlope A := by
  rw [p.interpolant_eqOn (Set.right_mem_Icc.mpr p.lt.le),
    p.interpolant_eqOn (Set.left_mem_Icc.mpr p.lt.le), g.planeHeight_sub]

theorem slope_eq (p : g.Piece u v A) {x y : ℝ} (hx : u ≤ x) (hy : y ≤ v) (hxy : x < y) :
    slope g.interpolant x y = g.planeSlope A := by
  rw [slope_def_field, p.interpolant_eqOn (show y ∈ Set.Icc u v from ⟨hx.trans hxy.le, hy⟩),
    p.interpolant_eqOn (show x ∈ Set.Icc u v from ⟨hx, hxy.le.trans hy⟩),
    g.planeHeight_sub, mul_div_cancel_left₀ _ (sub_pos.mpr hxy).ne']

theorem interpolant_one (p : g.Piece u 1 A) : g.interpolant 1 = height (q i) := by
  rw [p.interpolant_eqOn (Set.right_mem_Icc.mpr p.lt.le), planeHeight, point_one]
  exact trianglePlane_eqOn_vertices _ ((h.mem_movedTriangle_iff _).mpr p.terminal)

end Piece

theorem planeSlope_lt (hf : StrictFolding D h) (ht : t ∈ g.crossingTimes)
    (p : g.Piece u t A) (r : g.Piece t v B) : g.planeSlope A < g.planeSlope B := by
  obtain ⟨a, b, c, d, F, hz, hsep⟩ := g.exists_diagonal_between_pieces ht p r
  have he : g.planeHeight A t = g.planeHeight B t :=
    F.moved_planes_eqOn h (openSegment_subset_segment _ _ _ hz)
  have hv : g.planeHeight A v < g.planeHeight B v :=
    hf.eval_lt_on_second F r.right fun hs =>
      hsep.right_notMem (mem_segment_iff_wbtw.mp hs).mem_affineSpan
  apply (mul_lt_mul_iff_right₀ (sub_pos.mpr r.lt)).mp
  rw [← g.planeHeight_sub, ← g.planeHeight_sub, he]
  exact (sub_lt_sub_iff_right _).mpr hv

theorem slope_lt_at_crossing (hf : StrictFolding D h) (ht : t ∈ g.crossingTimes) :
    ∃ u ∈ insert 0 g.crossingTimes, ∃ v ∈ insert 1 g.crossingTimes,
      u < t ∧ t < v ∧ ∀ x ∈ Set.Ico u t, ∀ y ∈ Set.Ioc t v,
        slope g.interpolant x t < slope g.interpolant t y := by
  obtain ⟨u, hu, v, hv, A, B, p, r⟩ := g.exists_adjacent_pieces ht
  refine ⟨u, hu, v, hv, p.lt, r.lt, fun x hx y hy => ?_⟩
  rw [p.slope_eq hx.1 le_rfl hx.2, r.slope_eq le_rfl hy.2 hy.1]
  exact g.planeSlope_lt hf ht p r

theorem exists_terminal_piece_above (hf : StrictFolding D h) :
    ∃ u ∈ g.crossingTimes, ∃ A : polygonTriangles D L, g.Piece u 1 A ∧
      g.planeSlope T < g.planeSlope A ∧ g.planeHeight T 1 < g.interpolant 1 := by
  let P (u v : ℝ) (A : polygonTriangles D L) :=
    (u = 0 ∧ A = T) ∨ (g.planeSlope T < g.planeSlope A ∧ g.planeHeight T v < g.interpolant v)
  have hfirst : ∀ ⦃t⦄, t ∈ g.crossingTimes → g.Piece 0 t T → P 0 t T :=
    fun _ _ _ => Or.inl ⟨rfl, rfl⟩
  have hstep : ∀ ⦃u t v A B⦄, t ∈ g.crossingTimes → g.Piece u t A → g.Piece t v B →
      P u t A → P t v B := by
    intro u t v A B ht p r hp
    have hprev : g.planeSlope T ≤ g.planeSlope A ∧ g.planeHeight T t ≤ g.interpolant t := by
      rcases hp with ⟨_, rfl⟩ | ⟨hs, he⟩
      · exact ⟨le_rfl, (p.interpolant_eqOn (Set.right_mem_Icc.mpr p.lt.le)).symm.le⟩
      · exact ⟨hs.le, he.le⟩
    have hs := hprev.1.trans_lt (g.planeSlope_lt hf ht p r)
    have hinc := mul_lt_mul_of_pos_left hs (sub_pos.mpr r.lt)
    rw [← g.planeHeight_sub, ← r.interpolant_sub] at hinc
    exact Or.inr ⟨hs, by linarith only [hinc, hprev.2]⟩
  obtain ⟨u, hu, A, p, hp⟩ := g.exists_terminal_piece_of_step hfirst hstep
  exact ⟨u, hu, A, p, hp.resolve_left fun he => (g.crossingTimes_subset hu).1.ne' he.1⟩

include g in
theorem eval_lt_height (hf : StrictFolding D h) :
    (trianglePlane (h.movedPiece T)).eval (q i) < height (q i) := by
  obtain ⟨u, _, A, p, _, he⟩ := g.exists_terminal_piece_above hf
  simpa only [planeHeight, point_one, p.interpolant_one] using he

end PolygonVertexSegment

theorem StrictFolding.eval_lt_height_of_contact (hf : StrictFolding D h)
    {T : Triangle} (hT : T ∈ D.triangles) (hi : i.val ∈ (trianglePlane T).contacts S)
    (hout : i.val ∉ T.vertices) :
    (trianglePlane (h.movedTriangle hT)).eval (q i) < height (q i) := by
  have hL := (trianglePlane_mem_polygonPlanes_iff (D.vertices_subset T hT)).mpr (D.empty_disk T hT)
  have ht := mem_polygonTriangles.mpr ⟨hT, vertices_subset_trianglePlane_contacts
    (D.vertices_subset T hT)⟩
  obtain ⟨g⟩ := h.exists_polygonVertexSegment hL (D := D) ⟨T, ht⟩ hi hout
  exact g.eval_lt_height hf

theorem StrictFolding.movedPiece_support (hf : StrictFolding D h) (A : polygonTriangles D L) :
    let V := movedVertices q (L.contacts S)
    let X := h.movedPiece A
    (trianglePlane X).Below V ∧ (trianglePlane X).contacts V = (X.vertices : Set Pt) := by
  let V := movedVertices q (L.contacts S)
  let X := h.movedPiece A
  obtain ⟨ht, ha⟩ := mem_polygonTriangles.mp A.property
  have hv : (X.vertices : Set Pt) ⊆ V :=
    (h.vertices_movedTriangle ht).subset.trans (movedVertices_mono q ha)
  have hc := vertices_subset_trianglePlane_contacts hv
  have hs {z : Pt} (hz : z ∈ V) (hn : z ∉ X.vertices) :
      (trianglePlane X).eval z < height z := by
    obtain ⟨i, hi, rfl⟩ := hz
    have he := LiftPlane.eq_trianglePlane_of_vertices_subset ha
    exact hf.eval_lt_height_of_contact ht (i := i) (he ▸ hi)
      (mt (h.mem_movedTriangle_iff ht).mpr hn)
  refine ⟨fun z hz => ?_, Set.Subset.antisymm (fun z hz => ?_) hc⟩
  · by_cases hx : z ∈ X.vertices
    · exact (hc hx).2.le
    · exact (hs hz hx).le
  · by_contra hn
    exact (hs hz.1 hn).ne hz.2

theorem StrictAngleDirection.eventually_strict_polygon_slacks_parabolaMotion
    {w : S → Pt} (hw : StrictAngleDirection D w) {m : ℕ} (e : S ≃ Fin m) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      let q := parabolaMotion e Subtype.val w τ
      ∃ h : PreservesOrientations Subtype.val q, ∀ (T : Triangle) (hT : T ∈ D.triangles),
        ∀ i : S, i.val ∈ (trianglePlane T).contacts S → i.val ∉ T.vertices →
          (trianglePlane (h.movedTriangle hT)).eval (q i) < height (q i) := by
  filter_upwards [hw.eventually_strictFolding_parabolaMotion e] with τ hτ
  obtain ⟨h, hf⟩ := hτ
  exact ⟨h, fun _ hT _ hi hout => hf.eval_lt_height_of_contact hT hi hout⟩

end DelaunayDirect.GPMotion
