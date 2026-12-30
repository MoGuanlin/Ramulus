import DelaunayDirect.GPMotion.FoldingCoordinates
import DelaunayDirect.GPMotion.MovedTriangle
import DelaunayDirect.GPMotion.OptionalRank
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry Filter
open Real (cot)
open scoped Real Topology

variable {S : Finset Pt} {D : DelaunayTriangulation S} {w q : S → Pt} {m : ℕ}

theorem StrictAngleDirection.eventually_oppositeAngleSum_lt_pi (hw : StrictAngleDirection D w)
    {f : ℝ → S → Pt} (h₀ : f 0 = Subtype.val) (hf : HasDerivAt f w 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a c, (optionalGraph D).Adj a c →
      oppositeAngleSum D a c (f t) < π := by
  simp only [eventually_all]
  intro a c hac
  have hd := hasDerivAt_oppositeAngleSum D a c h₀ hf
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually_lt_const (hw hac)
  filter_upwards [hs, self_mem_nhdsWithin] with t ht hpos
  have h := (slope_neg_iff_of_le (Set.mem_Ioi.mp hpos).le).mp ht
  simpa only [h₀, oppositeAngleSum_eq_pi_of_optionalGraph_adj D hac] using h

theorem StrictAngleDirection.eventually_oppositeAngleSum_lt_pi_parabolaMotion
    (hw : StrictAngleDirection D w) (e : S ≃ Fin m) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ a c, (optionalGraph D).Adj a c →
      oppositeAngleSum D a c (parabolaMotion e Subtype.val w τ) < π :=
  hw.eventually_oppositeAngleSum_lt_pi (parabolaMotion_zero e _ _) (hasDerivAt_parabolaMotion e _ _)

namespace LiftPlane

variable {a b c d : Pt} {L : LiftPlane}

private theorem slack_of_orientDet_pos (hac : a ≠ c) (hb : 0 < orientDet a c b)
    (hd : orientDet a c d < 0) (hL : Set.EqOn L.eval height {b, a, c}) :
    height d - L.eval d = |orientDet a c d| * (cot (∠ a b c) + cot (∠ a d c)) := by
  have hs := sq_pos_of_pos (dist_pos.mpr hac)
  have hb' : 0 < y (terminalSimilarity hac b) := by
    rw [y_terminalSimilarity]
    exact div_pos hb hs
  have hd' : y (terminalSimilarity hac d) < 0 := by
    rw [y_terminalSimilarity]
    exact div_neg_of_neg_of_pos hd hs
  have hL' := normalized_eqOn hac hL
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    terminalSimilarity_left, terminalSimilarity_right] at hL'
  have ha (p : Pt) : ∠ (0 : Pt) (terminalSimilarity hac p) !₂[1, 0] = ∠ a p c := by
    simpa only [terminalSimilarity_left, terminalSimilarity_right] using
      terminalSimilarity_angle hac a p c
  have he := slack_unitChord hb' hd' hL'
  rw [slack_normalized, ha, ha, y_terminalSimilarity, ← neg_div, div_mul_eq_mul_div] at he
  rw [abs_of_neg hd]
  exact (div_left_inj₀ hs.ne').mp he

theorem slack_eq_abs_orientDet_mul_cot_add (hac : a ≠ c)
    (hop : (line[ℝ, a, c]).SOppSide b d) (hL : Set.EqOn L.eval height {b, a, c}) :
    height d - L.eval d = |orientDet a c d| * (cot (∠ a b c) + cot (∠ a d c)) := by
  rcases (sOppSide_iff_orientDet hac).mp hop with ⟨hb, hd⟩ | ⟨hb, hd⟩
  · rw [Set.pair_comm a c] at hL
    have he := slack_of_orientDet_pos (b := b) (d := d) hac.symm
      (by rwa [orientDet_swap, neg_pos]) (by rwa [orientDet_swap, neg_neg_iff_pos]) hL
    rwa [orientDet_swap, abs_neg, angle_comm c b a, angle_comm c d a] at he
  · exact slack_of_orientDet_pos hac hb hd hL

theorem eval_lt_height_of_angle_add_lt_pi (hac : a ≠ c)
    (hop : (line[ℝ, a, c]).SOppSide b d) (hL : Set.EqOn L.eval height {b, a, c})
    (hθ : ∠ a b c + ∠ a d c < π) : L.eval d < height d := by
  have hn (p : Pt) (hp : p ∉ line[ℝ, a, c]) : ¬Collinear ℝ ({a, p, c} : Set Pt) := by
    rwa [Set.pair_comm p c, ← orientDet_eq_zero_iff_collinear, orientDet_eq_zero_iff_mem_line hac]
  have hb := hn b hop.left_notMem
  have hd := hn d hop.right_notMem
  have hα := sin_pos_of_not_collinear hb
  have hβ := sin_pos_of_not_collinear hd
  have hpos := add_pos (angle_pos_of_not_collinear hb) (angle_pos_of_not_collinear hd)
  rw [← sub_pos, slack_eq_abs_orientDet_mul_cot_add hac hop hL,
    cot_add_cot_eq_sin_add hα.ne' hβ.ne']
  exact mul_pos (abs_pos.mpr (mt (orientDet_eq_zero_iff_mem_line hac d).mp hop.right_notMem))
    (div_pos (Real.sin_pos_of_pos_of_lt_pi hpos hθ) (mul_pos hα hβ))

end LiftPlane

variable {a b c d : S} {T U : Triangle} {h : PreservesOrientations Subtype.val q}

theorem trianglePlane_eqOn_vertices (V : Triangle) :
    Set.EqOn (trianglePlane V).eval height V.vertices :=
  fun _ hz => (vertices_subset_trianglePlane_contacts (T := V) (Set.Subset.refl _) hz).2

theorem IncidentTriangle.moved_plane_eqOn (t : IncidentTriangle D a c T b.val)
    (h : PreservesOrientations Subtype.val q) :
    Set.EqOn (trianglePlane (h.movedTriangle t.mem)).eval height {q b, q a, q c} := by
  rw [← t.vertices_movedTriangle h]
  exact trianglePlane_eqOn_vertices _

theorem FlipQuadrilateral.moved_strict_slacks (F : FlipQuadrilateral D a b c d T U)
    (h : PreservesOrientations Subtype.val q) (hθ : oppositeAngleSum D a c q < π) :
    (trianglePlane (h.movedTriangle F.first.mem)).eval (q d) < height (q d) ∧
    (trianglePlane (h.movedTriangle F.second.mem)).eval (q b) < height (q b) := by
  have hac := (h.injective_of_triangulation D).ne F.first.ne
  have hop := F.moved_sOppSide h
  have hsum : ∠ (q a) (q b) (q c) + ∠ (q a) (q d) (q c) < π := by
    rw [F.first.oppositeAngleSum_of_ne F.second F.ne] at hθ
    exact hθ
  exact ⟨LiftPlane.eval_lt_height_of_angle_add_lt_pi hac hop (F.first.moved_plane_eqOn h) hsum,
    LiftPlane.eval_lt_height_of_angle_add_lt_pi hac hop.symm (F.second.moved_plane_eqOn h)
      (by rwa [add_comm])⟩

def StrictFolding (D : DelaunayTriangulation S) (h : PreservesOrientations Subtype.val q) : Prop :=
  ∀ ⦃a b c d : S⦄ ⦃T U : Triangle⦄ (F : FlipQuadrilateral D a b c d T U),
    (trianglePlane (h.movedTriangle F.first.mem)).eval (q d) < height (q d) ∧
    (trianglePlane (h.movedTriangle F.second.mem)).eval (q b) < height (q b)

theorem FlipQuadrilateral.moved_planes_eqOn (F : FlipQuadrilateral D a b c d T U)
    (h : PreservesOrientations Subtype.val q) :
    Set.EqOn (trianglePlane (h.movedTriangle F.first.mem)).eval
      (trianglePlane (h.movedTriangle F.second.mem)).eval (segment ℝ (q a) (q c)) := by
  have he (p : Pt) (hp : p ∈ ({q a, q c} : Set Pt)) :
      (trianglePlane (h.movedTriangle F.first.mem)).eval p =
        (trianglePlane (h.movedTriangle F.second.mem)).eval p :=
    (F.first.moved_plane_eqOn h (Or.inr hp)).trans (F.second.moved_plane_eqOn h (Or.inr hp)).symm
  rintro _ ⟨s, t, _, _, hst, rfl⟩
  rw [LiftPlane.eval_combo _ _ _ hst, LiftPlane.eval_combo _ _ _ hst,
    he (q a) (by simp), he (q c) (by simp)]

theorem StrictFolding.eval_lt_on_second (hf : StrictFolding D h)
    (F : FlipQuadrilateral D a b c d T U) {z : Pt}
    (hz : z ∈ (h.movedTriangle F.second.mem).region) (hoff : z ∉ segment ℝ (q a) (q c)) :
    (trianglePlane (h.movedTriangle F.first.mem)).eval z <
      (trianglePlane (h.movedTriangle F.second.mem)).eval z := by
  have hb : (trianglePlane (h.movedTriangle F.first.mem)).Below
      (h.movedTriangle F.second.mem).vertices := by
    rw [F.second.vertices_movedTriangle h]
    rintro p (rfl | hp)
    · exact (hf F).1.le
    · exact (F.first.moved_plane_eqOn h (Or.inr hp)).le
  have hc := vertices_subset_trianglePlane_contacts (T := h.movedTriangle F.second.mem)
    (Set.Subset.refl _)
  obtain ⟨hle, he⟩ := LiftPlane.compare_on_hull hc hb hz
  refine hle.lt_of_ne fun heq => hoff ?_
  rw [← convexHull_pair]
  refine convexHull_mono ?_ (he heq)
  rintro p ⟨hp, hp'⟩
  rcases (F.second.vertices_movedTriangle h).subset hp with rfl | hpair
  · exact ((hf F).1.ne hp'.2).elim
  · exact hpair

theorem StrictAngleDirection.eventually_strictFolding_parabolaMotion
    (hw : StrictAngleDirection D w) (e : S ≃ Fin m) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∃ h : PreservesOrientations Subtype.val (parabolaMotion e Subtype.val w τ),
        StrictFolding D h := by
  filter_upwards [hw.eventually_oppositeAngleSum_lt_pi_parabolaMotion e,
    (eventually_preservesOrientations_parabolaMotion e Subtype.val w).filter_mono
      nhdsWithin_le_nhds] with τ hθ h
  exact ⟨h, fun a _ c _ _ _ F => F.moved_strict_slacks h (hθ a c F.optional)⟩

end DelaunayDirect.GPMotion
