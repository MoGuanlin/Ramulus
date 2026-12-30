import DelaunayChains.IntegerCoordinates.ExactQuotient

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open SimpleGraph
open scoped Classical

section Support
variable {V P : Type*} {G : SimpleGraph V} (π : V → P) {x y z : V}

def projectedSupport (w : G.Walk x y) : List P :=
  (w.support.map π).destutter (· ≠ ·)

@[simp] theorem projectedSupport_nil :
    projectedSupport π (Walk.nil : G.Walk x x) = [π x] := rfl

theorem projectedSupport_cons (e : G.Adj x y) (w : G.Walk y z) :
    projectedSupport π (.cons e w) =
      if π x = π y then projectedSupport π w else π x :: projectedSupport π w := by
  unfold projectedSupport
  rw [Walk.support_cons, ← w.cons_tail_support]
  simp only [List.map_cons, List.destutter, List.destutter']
  by_cases he : π x = π y <;> simp [he]

theorem mem_projectedSupport {w : G.Walk x y} (hz : z ∈ w.support) :
    π z ∈ projectedSupport π w := by
  induction w generalizing z with
  | nil => simp_all
  | @cons a b c e w ih =>
    rw [projectedSupport_cons]
    rcases List.mem_cons.mp hz with rfl | hz
    · split
      · rename_i he
        rw [he]
        exact ih w.start_mem_support
      · exact List.mem_cons_self
    · split
      · exact ih hz
      · exact List.mem_cons_of_mem _ (ih hz)

end Support

variable {X S : Finset Pt} {G : SimpleGraph X} {x y : X}

theorem abs_walkCost_sub_projected_le (π : X → S) (w : G.Walk x y) :
    |walkCost dist w - walkCost (fun a b => dist (π a) (π b)) w| ≤
      2 * (w.length : ℝ) * maxDisplacement π := by
  induction w with
  | nil => simp
  | @cons a b c e w ih =>
    rw [walkCost_cons, walkCost_cons, add_sub_add_comm]
    refine (abs_add_le ..).trans ((add_le_add (abs_dist_sub_projected_dist_le π a b) ih).trans_eq ?_)
    rw [Walk.length_cons, Nat.cast_add_one]
    ring

theorem abs_pathCost_sub_projected_le (π : X → S) {w : G.Walk x y} (hw : w.IsPath) :
    |walkCost dist w - walkCost (fun a b => dist (π a) (π b)) w| ≤
      2 * ((X.card : ℝ) - 1) * maxDisplacement π := by
  have hlen := Nat.succ_le_of_lt hw.length_lt_natCard
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hlen
  have hl : (w.length : ℝ) ≤ X.card - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast hlen
  have hn := dist_nonneg.trans (dist_le_maxDisplacement π x)
  exact (abs_walkCost_sub_projected_le π w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl two_pos.le) hn)

namespace ScaleTests
variable {D : DelaunayTriangulation S} {α ρ : ℝ} {k : ℕ} (h : ScaleTests D α ρ k)
include h

theorem project_walk {x y : roundedSites D α k} (w : (roundedDelaunay D α k).graph.Walk x y) :
    ∃ q : D.graph.Walk (copyProjection D α k x) (copyProjection D α k y),
      q.support = projectedSupport (copyProjection D α k) w ∧
      walkCost dist q = walkCost (fun a b =>
        dist (copyProjection D α k a) (copyProjection D α k b)) w := by
  induction w with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons e w ih =>
    obtain ⟨q, hs, hc⟩ := ih
    rw [projectedSupport_cons, walkCost_cons]
    rcases h.project_adj e with he | ha
    · rw [ite_eq_left he, he, dist_self, zero_add]
      exact ⟨q, hs, hc⟩
    rw [ite_eq_right ha.ne]
    exact ⟨.cons ha q, by rw [Walk.support_cons, hs], by rw [walkCost_cons, hc]⟩

theorem project_distance_le (x y : roundedSites D α k) :
    d_D D (copyProjection D α k x) (copyProjection D α k y) ≤
      d_D (roundedDelaunay D α k) x y +
        2 * ((roundedSites D α k).card - (1 : ℝ)) * maxDisplacement (copyProjection D α k) := by
  obtain ⟨w, hw⟩ := exists_shortest_d_D (roundedDelaunay D α k) x y
  obtain ⟨q, _, hc⟩ := h.project_walk w.val
  have he := (abs_sub_le_iff.mp
    (abs_pathCost_sub_projected_le (copyProjection D α k) w.property)).2
  rw [hw, ← hc] at he
  exact (d_D_le_walkCost D _ _ q).trans (sub_le_iff_le_add'.mp he)

end ScaleTests
end DelaunayChains.IntegerCoordinates
