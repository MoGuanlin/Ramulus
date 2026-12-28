module

public import DelaunayStretch.LowerBound.SideGraph

@[expose] public noncomputable section

namespace DelaunayStretch.ParabolicLift

variable {S : Finset Pt}

def sideDist (u v : S) : ℝ := pathDist (sideGraph S) dist u v

theorem sideDist_le_walkCost {u v : S} (w : (sideGraph S).Walk u v) :
    sideDist u v ≤ walkCost dist w :=
  pathDist_le_walkCost dist (fun _ _ => dist_nonneg) w

section Distance

variable (hspan : affineSpan ℝ (lift '' (S : Set Pt)) = ⊤)
include hspan

theorem exists_shortest_sideDist (u v : S) :
    ∃ p : (sideGraph S).Path u v, walkCost dist p.val = sideDist u v :=
  exists_shortest_path dist (fun _ _ => dist_nonneg) (sideGraph_connected hspan u v)

theorem label_le_sideDist (u v : S) (f : S → ℝ)
    (h : ∀ a b, (sideGraph S).Adj a b → f b - f a ≤ dist a b) :
    f v - f u ≤ sideDist u v := by
  obtain ⟨p, hp⟩ := exists_shortest_sideDist hspan u v
  exact (label_le_walkCost dist f h p.val).trans_eq hp

theorem dist_le_sideDist (u v : S) : dist u v ≤ sideDist u v := by
  have h (a b : S) (_ : (sideGraph S).Adj a b) : dist u b - dist u a ≤ dist a b :=
    sub_le_iff_le_add'.mpr (dist_triangle u a b)
  simpa only [dist_self, sub_zero] using label_le_sideDist hspan u v (dist u) h

theorem sideDist_nonneg (u v : S) : 0 ≤ sideDist u v :=
  dist_nonneg.trans (dist_le_sideDist hspan u v)

theorem sideDist_self (u : S) : sideDist u u = 0 :=
  le_antisymm (sideDist_le_walkCost (.nil : (sideGraph S).Walk u u))
    (sideDist_nonneg hspan u u)

theorem sideDist_comm (u v : S) : sideDist u v = sideDist v u :=
  pathDist_comm dist (fun _ _ => dist_nonneg) dist_comm (sideGraph_connected hspan u v)

theorem sideDist_triangle (u v z : S) : sideDist u z ≤ sideDist u v + sideDist v z :=
  pathDist_triangle dist (fun _ _ => dist_nonneg)
    (sideGraph_connected hspan u v) (sideGraph_connected hspan v z)

theorem sideDist_of_adj {a b : S} (hab : (sideGraph S).Adj a b) :
    sideDist a b = dist a b := by
  refine le_antisymm ?_ (dist_le_sideDist hspan a b)
  simpa only [walkCost_cons, walkCost_nil, add_zero] using
    sideDist_le_walkCost (.cons hab .nil)

theorem abs_sideDist_sub_le (u a b : S) :
    |sideDist u a - sideDist u b| ≤ sideDist a b := by
  refine abs_sub_le_iff.mpr ⟨?_, sub_le_iff_le_add'.mpr (sideDist_triangle hspan u a b)⟩
  rw [sideDist_comm hspan a b]
  exact sub_le_iff_le_add'.mpr (sideDist_triangle hspan u b a)

theorem abs_sideDist_sub_le_of_adj (u : S) {a b : S} (hab : (sideGraph S).Adj a b) :
    |sideDist u a - sideDist u b| ≤ dist a b :=
  (abs_sideDist_sub_le hspan u a b).trans_eq (sideDist_of_adj hspan hab)

theorem d_D_eq_sideDist_of_preserves (D : DelaunayTriangulation S) (u : S)
    (hsides : sideGraph S ≤ D.graph)
    (hlabels : ∀ a b, D.graph.Adj a b → |sideDist u a - sideDist u b| ≤ dist a b)
    (v : S) : d_D D u v = sideDist u v := by
  apply le_antisymm
  · have h (a b : S) (hab : (sideGraph S).Adj a b) :
        d_D D u b - d_D D u a ≤ dist a b := by
      rw [sub_le_iff_le_add', ← d_D_of_adj D a b (hsides hab)]
      exact d_D_triangle D u a b
    simpa only [d_D_self, sub_zero] using label_le_sideDist hspan u v (d_D D u) h
  · have h := label_le_d_D D u v (sideDist u) fun a b hab =>
      (abs_sub_le_iff.mp (hlabels a b hab)).2
    rwa [sideDist_self hspan, sub_zero] at h

end Distance

theorem mem_arc_of_sideGraph_walk {O : Disk} {a b : S} (s : Side)
    (w : (sideGraph S).Walk a b) (ha : a.val ∈ O.circle)
    (h : ∀ e ∈ w.darts, O.IsFaceEdge S e.fst.val e.snd.val ∧
      O.arcPos s e.fst.val < O.arcPos s e.snd.val) :
    ∀ p ∈ w.support, p.val ∈ O.circle ∧
      O.arcPos s p.val ∈ Set.Icc (O.arcPos s a.val) (O.arcPos s b.val) := by
  induction w with
  | nil =>
    intro p hp
    obtain rfl := SimpleGraph.Walk.mem_support_nil_iff.mp hp
    exact ⟨ha, le_rfl, le_rfl⟩
  | @cons a b c hab w ih =>
    rw [SimpleGraph.Walk.darts_cons, List.forall_mem_cons] at h
    have tail := ih h.1.1.right_mem.2 h.2
    have step : O.arcPos s a.val ≤ O.arcPos s b.val := h.1.2.le
    intro p hp
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨ha, le_rfl, step.trans (tail _ w.start_mem_support).2.2⟩
    · obtain ⟨hpO, hbp, hpc⟩ := tail p hp
      exact ⟨hpO, step.trans hbp, hpc⟩

end DelaunayStretch.ParabolicLift

namespace DelaunayStretch.LowerBound.TwoWingChain
open Ladder Side ParabolicLift

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}

def sideLabel (n : ℕ) (hm : 0 < m) : hexSites C n m → ℝ :=
  sideDist (tagSite C n hm .source)

def d_m (n m : ℕ) : ℝ :=
  if hm : 0 < m then sideLabel C n hm (tagSite C n hm .sink) else 0

theorem sideLabel_sink (n : ℕ) (hm : 0 < m) :
    sideLabel C n hm (tagSite C n hm .sink) = d_m C n m := by
  rw [d_m, dite_eq_left hm]

theorem d_m_eq_sideDist (n : ℕ) (hm : 0 < m) :
    d_m C n m = sideDist (tagSite C n hm .source) (tagSite C n hm .sink) :=
  (sideLabel_sink C n hm).symm

theorem exists_shortest_d_m (hn : 0 < n) (hm : 2 ≤ m) :
    ∃ p : (sideGraph (hexSites C n m)).Path (tagSite C n (by omega) .source)
      (tagSite C n (by omega) .sink), walkCost dist p.val = d_m C n m := by
  rw [d_m_eq_sideDist C n (by omega)]
  exact exists_shortest_sideDist (affineSpan_lift_hexSites C hn hm) _ _

theorem L_le_d_m (hn : 0 < n) (hm : 2 ≤ m) : (twoWingChain C n).L ≤ d_m C n m := by
  rw [d_m_eq_sideDist C n (by omega)]
  exact dist_le_sideDist (affineSpan_lift_hexSites C hn hm)
    (tagSite C n (by omega) .source) (tagSite C n (by omega) .sink)

theorem exists_sideGraph_rail_walk (hn : 0 < n) (hm : 2 ≤ m)
    (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    ∃ w : (sideGraph (hexSites C n m)).Walk (tagSite C n (by omega) (tag i.castSucc s))
      (tagSite C n (by omega) (tag i.succ s)),
      (∀ p ∈ w.support, p.val ∈ arc C n i s) ∧ walkCost dist w ≤ (twoWingChain C n).rail i s := by
  let Q := twoWingChain C n
  have hm' : 0 < m := by omega
  obtain ⟨w, hw, hc⟩ := exists_sideGraph_arc_walk s (occurrence_mem_facetDisks C hn hm i)
    (a := tagSite C n hm' (tag i.castSucc s)) (b := tagSite C n hm' (tag i.succ s))
    (Q.entrance_on i s) (Q.exit_on i s) (Q.ordered i s)
  have hmem := mem_arc_of_sideGraph_walk s w (Q.entrance_on i s) hw
  exact ⟨w, fun p hp => (mem_arc_iff C).mpr (hmem p hp), hc⟩

theorem exists_sideGraph_pure_prefix (hn : 0 < n) (hm : 2 ≤ m) (s : Side)
    (j : Fin (wingCount R n + wingCount R n + 2)) :
    ∃ w : (sideGraph (hexSites C n m)).Walk (tagSite C n (by omega) .source)
      (tagSite C n (by omega) (tag j s)),
      (∀ p ∈ w.support, p.val ∈ fullRail C n s) ∧
      walkCost dist w ≤ railSum (twoWingChain C n).weight s j := by
  induction j using Fin.induction with
  | zero =>
    refine ⟨.nil, ?_, by simp [railSum]⟩
    intro p hp
    obtain rfl := SimpleGraph.Walk.mem_support_nil_iff.mp hp
    exact arc_subset_fullRail C 0 s (entrance_mem_arc C 0 s)
  | succ i ih =>
    obtain ⟨w, hw, hc⟩ := ih
    obtain ⟨v, hv, hd⟩ := exists_sideGraph_rail_walk C hn hm i s
    refine ⟨w.append v, ?_, ?_⟩
    · intro p hp
      exact ((w.mem_support_append_iff v).mp hp).elim (hw p)
        (fun h => arc_subset_fullRail C i s (hv p h))
    · rw [walkCost_append, railSum_step]
      exact add_le_add hc hd

theorem exists_sideGraph_pure_walk (hn : 0 < n) (hm : 2 ≤ m) (s : Side) :
    ∃ w : (sideGraph (hexSites C n m)).Walk (tagSite C n (by omega) .source)
      (tagSite C n (by omega) .sink),
      (∀ p ∈ w.support, p.val ∈ fullRail C n s) ∧ walkCost dist w ≤ (twoWingChain C n).P := by
  have h := exists_sideGraph_pure_prefix C hn hm s (Fin.last _)
  rwa [tag_last, railSum_eq_P] at h

theorem d_m_le_P (hn : 0 < n) (hm : 2 ≤ m) : d_m C n m ≤ (twoWingChain C n).P := by
  obtain ⟨w, _, hw⟩ := exists_sideGraph_pure_walk C hn hm upper
  rw [d_m_eq_sideDist C n (by omega)]
  exact (sideDist_le_walkCost w).trans hw

theorem d_m_bounds (hn : 0 < n) (hm : 2 ≤ m) :
    (twoWingChain C n).L ≤ d_m C n m ∧ d_m C n m ≤ (twoWingChain C n).P ∧
      (twoWingChain C n).P < 6 := by
  obtain ⟨hle, hlt⟩ := twoWingChain_P_bounds C n
  exact ⟨L_le_d_m C hn hm, d_m_le_P C hn hm, hle.trans_lt hlt⟩

end DelaunayStretch.LowerBound.TwoWingChain
