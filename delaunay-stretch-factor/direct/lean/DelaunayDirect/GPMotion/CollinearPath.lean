module

public import DelaunayDirect.GPMotion.CutBound
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Order.WellFoundedSet

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open SimpleGraph

variable {ι : Type*} {p : ι → Pt} {a b : ι}

theorem ExactTie.not_sbtw {c : Pt} (h : ExactTie p a b c) (k : ι) :
    ¬Sbtw ℝ (p a) (p k) (p b) := by
  intro hk
  have hlt := hk.dist_lt_max_dist c
  rw [← h.eq, max_self] at hlt
  exact hlt.not_ge (h.mem_cells.1 k)

theorem exactTie_midpoint_of_collinear (hp : Function.Injective p)
    (hc : Collinear ℝ (Set.range p)) (hab : a ≠ b)
    (hnext : ∀ k, ¬Sbtw ℝ (p a) (p k) (p b)) :
    ExactTie p a b (midpoint ℝ (p a) (p b)) := by
  have he := dist_left_midpoint_eq_dist_right_midpoint (𝕜 := ℝ) (p a) (p b)
  refine ⟨hab, he, fun k hka hkb => lt_of_not_ge fun hk => ?_⟩
  have hcol : Collinear ℝ ({p a, p k, p b} : Set Pt) :=
    hc.subset (by simp [Set.insert_subset_iff])
  exact hnext k ⟨hcol.wbtw_of_dist_eq_of_dist_le rfl hk he.symm (hp.ne hab),
    hp.ne hka, hp.ne hkb⟩

variable [Finite ι]

theorem forcedGraph_adj_iff_of_collinear (hp : Function.Injective p)
    (hc : Collinear ℝ (Set.range p)) :
    (forcedGraph p).Adj a b ↔ a ≠ b ∧ ∀ k, ¬Sbtw ℝ (p a) (p k) (p b) := by
  constructor
  · intro h
    obtain ⟨_, ht⟩ := exactTie_of_adj hp h
    exact ⟨h.ne, ht.not_sbtw⟩
  · exact fun ⟨hne, hn⟩ => (exactTie_midpoint_of_collinear hp hc hne hn).adj hp

theorem exists_next_site (p : ι → Pt) (hab : a ≠ b) :
    ∃ i, a ≠ i ∧ Wbtw ℝ (p a) (p i) (p b) ∧ ∀ k, ¬Sbtw ℝ (p a) (p k) (p i) := by
  let A := {i | a ≠ i ∧ Wbtw ℝ (p a) (p i) (p b)}
  obtain ⟨i, ⟨hai, hi⟩, hmin⟩ := A.exists_min_image (fun k => dist (p a) (p k))
    A.toFinite ⟨b, hab, wbtw_self_right _ _ _⟩
  refine ⟨i, hai, hi, fun k hk => ?_⟩
  have hlt : dist (p a) (p k) < dist (p a) (p i) :=
    (lt_add_of_pos_right _ (dist_pos.mpr hk.ne_right)).trans_eq
      (dist_add_dist_eq_iff.mpr hk.wbtw)
  exact hlt.not_ge (hmin k ⟨fun h => hk.left_ne (congrArg p h), hi.trans_left hk.wbtw⟩)

theorem exists_path_of_consecutive_adj (hp : Function.Injective p) (a b : ι)
    {G : SimpleGraph ι} (hadj : ∀ i j, Wbtw ℝ (p a) (p i) (p b) →
      Wbtw ℝ (p a) (p j) (p b) → i ≠ j → (∀ k, ¬Sbtw ℝ (p i) (p k) (p j)) → G.Adj i j) :
    ∃ q : G.Path a b, (∀ k, k ∈ q.val.support ↔ Wbtw ℝ (p a) (p k) (p b)) ∧
      walkCost (fun i j => dist (p i) (p j)) q.val = dist (p a) (p b) := by
  have wf : WellFounded (fun i j => dist (p i) (p b) < dist (p j) (p b)) :=
    Set.wellFoundedOn_range.mp (Set.finite_range (fun i => dist (p i) (p b))).wellFoundedOn
  induction a using wf.induction with
  | h a ih =>
    by_cases hab : a = b
    · subst a
      exact ⟨⟨.nil, .nil⟩, by simp [hp.eq_iff], by simp⟩
    obtain ⟨i, hai, hi, hn⟩ := exists_next_site p hab
    have he := dist_add_dist_eq_iff.mpr hi
    have hlt := (lt_add_of_pos_left _ (dist_pos.mpr (hp.ne hai))).trans_eq he
    obtain ⟨q, hq, hcost⟩ := ih i hlt fun j k hj hk =>
      hadj j k (hi.trans_right hj) (hi.trans_right hk)
    have hnot : a ∉ q.val.support := fun h => hp.ne hai (hi.swap_left_iff.mp ((hq a).mp h))
    have hai' := hadj a i (wbtw_self_left _ _ _) hi hai hn
    refine ⟨⟨.cons hai' q.val, q.property.cons hnot⟩, ?_, ?_⟩
    · intro k
      change k ∈ (q.val.cons hai').support ↔ _
      rw [Walk.support_cons, List.mem_cons, hq]
      constructor
      · rintro (rfl | hk)
        · exact wbtw_self_left _ _ _
        · exact hi.trans_right hk
      · intro hk
        by_cases hka : k = a
        · exact .inl hka
        by_cases hki : k = i
        · exact .inr (hki ▸ wbtw_self_left _ _ _)
        have hray := hi.sameRay_vsub_left.trans hk.sameRay_vsub_left.symm
          (fun h => (vsub_ne_zero.mpr (hp.ne (Ne.symm hab)) h).elim)
        exact .inr (hk.trans_left_right ((wbtw_total_of_sameRay_vsub_left hray).resolve_right
          fun h => hn k ⟨h, hp.ne hka, hp.ne hki⟩))
    · exact (walkCost_cons _ hai' q.val).trans ((congrArg _ hcost).trans he)

theorem exists_collinear_forced_path (hp : Function.Injective p)
    (hc : Collinear ℝ (Set.range p)) (a b : ι) :
    ∃ q : (forcedGraph p).Path a b,
      (∀ k, k ∈ q.val.support ↔ Wbtw ℝ (p a) (p k) (p b)) ∧
      (∀ d ∈ q.val.darts, ExactTie p d.fst d.snd (midpoint ℝ (p d.fst) (p d.snd))) ∧
      walkCost (fun i j => dist (p i) (p j)) q.val = dist (p a) (p b) := by
  obtain ⟨q, hq, hcost⟩ := exists_path_of_consecutive_adj hp a b (G := forcedGraph p)
    fun _ _ _ _ hne hn => (forcedGraph_adj_iff_of_collinear hp hc).mpr ⟨hne, hn⟩
  refine ⟨q, hq, fun d _ => ?_, hcost⟩
  exact exactTie_midpoint_of_collinear hp hc d.adj.ne
    ((forcedGraph_adj_iff_of_collinear hp hc).mp d.adj).2

theorem forcedDist_eq_dist_of_collinear (hp : Function.Injective p)
    (hc : Collinear ℝ (Set.range p)) (a b : ι) :
    forcedDist p a b = dist (p a) (p b) := by
  obtain ⟨q, _, _, hcost⟩ := exists_collinear_forced_path hp hc a b
  exact le_antisymm ((forcedDist_le_walkCost q.val).trans_eq hcost) (dist_le_forcedDist hp a b)

end DelaunayDirect.GPMotion
