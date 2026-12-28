module

public import DelaunayStretch.LowerBound.HexWalks
public import DelaunayStretch.LowerBound.SideDistances

@[expose] public noncomputable section

namespace DelaunayStretch.ParabolicLift
open Set

variable {S : Finset Pt} {a b c d : S} {s t : ℝ}

theorem dist_walkPoint_le_sub (w : (sideGraph S).Walk a b) (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (walkPoint w s) (walkPoint w t) ≤ t - s := by
  induction w generalizing s t with
  | nil => simpa using sub_nonneg.mpr hst
  | @cons a b c hab w ih =>
    rcases le_total t (dist a b) with ht | ht
    · exact (dist_walkPoint_cons_of_le hab w hs hst ht).le
    rcases le_total (dist a b) s with hle | hle
    · rw [walkPoint_cons_of_ge hab w hle, walkPoint_cons_of_ge hab w ht]
      simpa only [sub_sub_sub_cancel_right] using
        ih (sub_nonneg.mpr hle) (sub_le_sub_right hst (dist a b))
    refine (dist_triangle _ (walkPoint (.cons hab w) (dist a b)) _).trans ?_
    rw [dist_walkPoint_cons_of_le hab w hs hle le_rfl, walkPoint_cons_of_ge hab w le_rfl,
      sub_self, walkPoint_cons_of_ge hab w ht]
    have h := ih le_rfl (sub_nonneg.mpr ht)
    rw [sub_zero] at h
    exact (add_le_add le_rfl h).trans_eq (sub_add_sub_cancel' ..)

theorem walkPoint_of_nonpos (w : (sideGraph S).Walk a b) (ht : t ≤ 0) :
    walkPoint w t = a.val := by
  cases w with
  | nil => rfl
  | cons hab w =>
    rw [walkPoint, ite_eq_left (ht.trans_lt (dist_pos.mpr hab.ne)), max_eq_right ht,
      zero_div, AffineMap.lineMap_apply_zero]

theorem walkPoint_max_zero (w : (sideGraph S).Walk a b) (t : ℝ) :
    walkPoint w (max t 0) = walkPoint w t := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht]
  rw [max_eq_right ht, walkPoint_zero, walkPoint_of_nonpos w ht]

theorem walkPoint_min_cost (w : (sideGraph S).Walk a b) (t : ℝ) :
    walkPoint w (min t (walkCost dist w)) = walkPoint w t := by
  rcases le_total t (walkCost dist w) with ht | ht
  · rw [min_eq_left ht]
  rw [min_eq_right ht, walkPoint_of_cost_le w le_rfl, walkPoint_of_cost_le w ht]

theorem lipschitzWith_walkPoint (w : (sideGraph S).Walk a b) : LipschitzWith 1 (walkPoint w) := by
  refine .mk_one fun s t => ?_
  rw [← walkPoint_max_zero w s, ← walkPoint_max_zero w t, Real.dist_eq]
  refine le_trans ?_ (abs_max_sub_max_le_abs s t 0)
  rcases le_total (max s 0) (max t 0) with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact dist_walkPoint_le_sub w (le_max_right ..) h
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact dist_walkPoint_le_sub w (le_max_right ..) h

theorem dist_walkPoint_start_le_cost (w : (sideGraph S).Walk a b) (t : ℝ) :
    dist (walkPoint w t) a.val ≤ walkCost dist w := by
  have h := dist_walkPoint_le_sub w le_rfl
    (le_min (le_max_right t 0) (walkCost_dist_nonneg w))
  rw [walkPoint_zero, walkPoint_min_cost, walkPoint_max_zero, sub_zero, dist_comm] at h
  exact h.trans (min_le_right ..)

variable (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
include hspan

theorem walkPoint_mem_sideGraphSet (w : (sideGraph S).Walk a b) (t : ℝ) :
    walkPoint w t ∈ sideGraphSet S := by
  induction w generalizing t with
  | @nil a => exact sites_subset_sideGraphSet hspan a.property
  | @cons a b c hab w ih =>
    rcases le_total t (dist a b) with ht | ht
    · rw [← walkPoint_max_zero]
      exact segment_subset_sideGraphSet hab
        (walkPoint_cons_mem_segment hab w (le_max_right ..) (max_le ht dist_nonneg))
    rw [walkPoint_cons_of_ge hab w ht]
    exact ih _

theorem sideDist_le_of_walkPoint_eq (w : (sideGraph S).Walk a b) (ht : 0 ≤ t)
    (hz : walkPoint w t = c.val) : sideDist a c ≤ t := by
  induction w generalizing t with
  | @nil a =>
    rw [← (show a = c from Subtype.ext hz), sideDist_self hspan]
    exact ht
  | @cons a b d hab w ih =>
    rcases lt_or_ge t (dist a b) with hlt | hle
    · rcases ht.eq_or_lt with rfl | hpos
      · rw [walkPoint_zero] at hz
        rw [← (show a = c from Subtype.ext hz), sideDist_self hspan]
      obtain ⟨_, hO, he⟩ := sideGraph_adj.mp hab
      have hs : c.val ∈ openSegment ℝ a.val b.val := by
        rw [← hz, walkPoint_cons_of_le hab w ht hlt.le]
        exact lineMap_mem_openSegment ℝ _ _ ⟨div_pos hpos (dist_pos.mpr hab.ne),
          (div_lt_one (dist_pos.mpr hab.ne)).mpr hlt⟩
      exact (disjoint_left.mp (disjoint_openSegment_sites_of_faceEdge hO he) hs c.property).elim
    · rw [walkPoint_cons_of_ge hab w hle] at hz
      refine (sideDist_triangle hspan a b c).trans ?_
      rw [sideDist_of_adj hspan hab]
      exact le_sub_iff_add_le'.mp (ih (sub_nonneg.mpr hle) hz)

end DelaunayStretch.ParabolicLift

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Filter ParabolicLift Calibration

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}
  (hn : 0 < n) (hm : 2 ≤ m) {s t : ℝ}

def shortestSidePath :
    (sideGraph (hexSites C n m)).Path (tagSite C n (by omega) .source)
      (tagSite C n (by omega) .sink) :=
  (exists_shortest_d_m C hn hm).choose

theorem walkCost_shortestSidePath :
    walkCost dist (shortestSidePath C hn hm).val = d_m C n m :=
  (exists_shortest_d_m C hn hm).choose_spec

def shortestSideCurve : ℝ → Pt := walkPoint (shortestSidePath C hn hm).val

theorem lipschitzWith_shortestSideCurve : LipschitzWith 1 (shortestSideCurve C hn hm) :=
  lipschitzWith_walkPoint _

@[simp] theorem shortestSideCurve_zero : shortestSideCurve C hn hm 0 = leftTerminal R n :=
  walkPoint_zero (shortestSidePath C hn hm).val

theorem shortestSideCurve_eq_rightTerminal_iff :
    shortestSideCurve C hn hm t = rightTerminal R n ↔ d_m C n m ≤ t := by
  constructor
  · intro hv
    rcases le_total 0 t with ht | ht
    · rw [d_m_eq_sideDist C n (by omega)]
      exact sideDist_le_of_walkPoint_eq (affineSpan_lift_hexSites C hn hm)
        (shortestSidePath C hn hm).val ht hv
    have hu : shortestSideCurve C hn hm t = leftTerminal R n :=
      walkPoint_of_nonpos (shortestSidePath C hn hm).val ht
    exact ((leftTerminal_lt_rightTerminal C n).ne (congrArg x (hu.symm.trans hv))).elim
  · intro ht
    exact walkPoint_of_cost_le (shortestSidePath C hn hm).val
      ((walkCost_shortestSidePath C hn hm).trans_le ht)

@[simp] theorem shortestSideCurve_arrival :
    shortestSideCurve C hn hm (d_m C n m) = rightTerminal R n :=
  (shortestSideCurve_eq_rightTerminal_iff C hn hm).mpr le_rfl

theorem dist_shortestSideCurve_rightTerminal_le (t : ℝ) :
    dist (shortestSideCurve C hn hm t) (rightTerminal R n) ≤ |t - d_m C n m| := by
  simpa only [shortestSideCurve_arrival, NNReal.coe_one, one_mul, Real.dist_eq] using
    (lipschitzWith_shortestSideCurve C hn hm).dist_le_mul t (d_m C n m)

theorem shortestSideCurve_mem_sideGraphSet (t : ℝ) :
    shortestSideCurve C hn hm t ∈ sideGraphSet (hexSites C n m) :=
  walkPoint_mem_sideGraphSet (affineSpan_lift_hexSites C hn hm) (shortestSidePath C hn hm).val t

theorem shortestSideCurve_mem_pathBox (t : ℝ) : shortestSideCurve C hn hm t ∈ pathBox R := by
  have hu : leftTerminal R n ∈ (twoWingChain C n).diskUnion :=
    railCurve_subset_diskUnion C n (pos_tag_mem_railCurve C 0 .upper)
  obtain ⟨_, hle, hlt⟩ := d_m_bounds C hn hm
  apply closedBall_subset_pathBox C hn hu
  exact Metric.mem_closedBall.mpr ((dist_walkPoint_start_le_cost (shortestSidePath C hn hm).val t).trans
    ((walkCost_shortestSidePath C hn hm).trans_le (hle.trans hlt.le)))

theorem eventually_dist_shortestSideCurve_le {α : Type*} {l : Filter α} [l.NeBot]
    {M : α → ℕ} (hM : Tendsto M l atTop) (hm : ∀ i, 2 ≤ M i) {γ : ℝ → Pt}
    (hf : TendstoUniformlyOn (fun i => shortestSideCurve C hn (hm i)) γ l (Icc s t))
    (he : MapsTo γ (Icc s t) (hexExterior C n)) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᶠ i in l, dist (shortestSideCurve C hn (hm i) s) (shortestSideCurve C hn (hm i) t) ≤
      railK * (t - s) + 3 / (M i : ℝ) := by
  have hc := hf.continuousOn (Frequently.of_forall fun i =>
    (lipschitzWith_shortestSideCurve C hn (hm i)).continuous.continuousOn)
  filter_upwards [eventually_isHexSide_of_tendstoUniformlyOn C hM hf isCompact_Icc hc he]
    with i hi
  have hw : HasHexSidesOn R (M i) (shortestSidePath C hn (hm i)).val s t := .of_edges hi
  exact hw.dist_le (lt_of_lt_of_le (by decide : 0 < 2) (hm i)) hs hst

end DelaunayStretch.LowerBound.TwoWingChain
