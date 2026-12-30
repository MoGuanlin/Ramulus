module

public import DelaunayDirect.GPMotion.ForcedGraph
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open SimpleGraph

theorem dist_lt_of_mem_diameter_disk {u v z : Pt} (hu : z ≠ u) (hv : z ≠ v)
    (hz : z ∈ Metric.closedBall (midpoint ℝ u v) (dist u v / 2)) :
    dist z u < dist u v ∧ dist z v < dist u v := by
  have hs : dist z u ^ 2 + dist z v ^ 2 ≤ dist u v ^ 2 := by
    rw [EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq]
    have h := pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.mp hz) 2
    calc
      _ ≤ 2 * ((dist u v / 2) ^ 2 + (dist u v / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h le_rfl) zero_le_two
      _ = _ := by ring
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, ← sq_lt_sq₀ dist_nonneg dist_nonneg]
  exact ⟨(lt_add_of_pos_right _ (sq_pos_of_pos (dist_pos.mpr hv))).trans_le hs,
    (lt_add_of_pos_left _ (sq_pos_of_pos (dist_pos.mpr hu))).trans_le hs⟩

variable {ι : Type*} {p : ι → Pt} {A : Set ι} {a b i j : ι}

theorem exists_min_cut_pair [Finite ι] (p : ι → Pt) (ha : a ∈ A) (hb : b ∉ A) :
    ∃ i ∈ A, ∃ j ∉ A, ∀ u ∈ A, ∀ v ∉ A, dist (p i) (p j) ≤ dist (p u) (p v) := by
  let C := A ×ˢ Aᶜ
  obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, hmin⟩ := C.exists_min_image
    (fun e => dist (p e.1) (p e.2)) C.toFinite ⟨(a, b), ha, hb⟩
  exact ⟨i, hi, j, hj, fun u hu v hv => hmin (u, v) ⟨hu, hv⟩⟩

theorem exactTie_of_min_cut_pair (hp : Function.Injective p) (hi : i ∈ A) (hj : j ∉ A)
    (hmin : ∀ u ∈ A, ∀ v ∉ A, dist (p i) (p j) ≤ dist (p u) (p v)) :
    ExactTie p i j (midpoint ℝ (p i) (p j)) := by
  refine ⟨fun e => hj (e ▸ hi), dist_left_midpoint_eq_dist_right_midpoint _ _, ?_⟩
  intro k hki hkj
  rw [dist_left_midpoint, Real.norm_two, ← div_eq_inv_mul]
  refine lt_of_not_ge fun hk => ?_
  obtain ⟨hi', hj'⟩ := dist_lt_of_mem_diameter_disk (hp.ne hki) (hp.ne hkj)
    (Metric.mem_closedBall.mpr hk)
  by_cases hA : k ∈ A
  · exact hj'.not_ge (hmin k hA j hj)
  · rw [dist_comm] at hi'
    exact hi'.not_ge (hmin i hi k hA)

def forcedGraphWithin (p : ι → Pt) (r : ℝ) : SimpleGraph ι where
  Adj i j := (forcedGraph p).Adj i j ∧ dist (p i) (p j) ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, (dist_comm _ _).trans_le h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem forcedGraphWithin_le (p : ι → Pt) (r : ℝ) :
    forcedGraphWithin p r ≤ forcedGraph p := fun _ _ h => h.1

section Paths

variable [Finite ι]

theorem forcedGraphWithin_reachable (hp : Function.Injective p) (a b : ι) :
    (forcedGraphWithin p (dist (p a) (p b))).Reachable a b := by
  let H := forcedGraphWithin p (dist (p a) (p b))
  let A := {i | H.Reachable a i}
  have ha : a ∈ A := Reachable.rfl
  by_contra hb
  obtain ⟨i, hi, j, hj, hmin⟩ := exists_min_cut_pair p ha (b := b) hb
  have htie := exactTie_of_min_cut_pair hp hi hj hmin
  have hij : H.Adj i j := ⟨htie.adj hp, hmin a ha b hb⟩
  exact hj ((show H.Reachable a i from hi).trans hij.reachable)

theorem forcedGraph_preconnected (hp : Function.Injective p) : (forcedGraph p).Preconnected :=
  fun a b => (forcedGraphWithin_reachable hp a b).mono (forcedGraphWithin_le p _)

theorem forcedGraph_connected [Nonempty ι] (hp : Function.Injective p) :
    (forcedGraph p).Connected :=
  ⟨forcedGraph_preconnected hp⟩

theorem exists_bounded_forced_path (hp : Function.Injective p) (a b : ι) :
    ∃ q : (forcedGraph p).Path a b,
      ∀ d ∈ q.val.darts, dist (p d.fst) (p d.snd) ≤ dist (p a) (p b) := by
  by_cases he : a = b
  · subst b
    exact ⟨⟨.nil, .nil⟩, by simp⟩
  obtain ⟨q, hq⟩ := (forcedGraphWithin_reachable hp a b).exists_isPath
  have hle := forcedGraphWithin_le p (dist (p a) (p b))
  refine ⟨⟨q.mapLe hle, hq.mapLe hle⟩, fun d hd => ?_⟩
  change d ∈ (q.mapLe hle).darts at hd
  rw [Walk.mapLe, Walk.darts_map] at hd
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
  exact e.adj.2

end Paths

def forcedDist (p : ι → Pt) : ι → ι → ℝ :=
  pathDist (forcedGraph p) (fun i j => dist (p i) (p j))

theorem forcedDist_le_walkCost (q : (forcedGraph p).Walk a b) :
    forcedDist p a b ≤ walkCost (fun i j => dist (p i) (p j)) q :=
  pathDist_le_walkCost _ (fun _ _ => dist_nonneg) q

theorem walkCost_le_length_mul {G : SimpleGraph ι} {w : ι → ι → ℝ} {r : ℝ}
    (q : G.Walk a b) (h : ∀ d ∈ q.darts, w d.fst d.snd ≤ r) :
    walkCost w q ≤ (q.length : ℝ) * r := by
  have hsum := List.sum_le_length_nsmul (q.darts.map fun d => w d.fst d.snd) r (by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact h d hd)
  simpa only [walkCost, List.length_map, Walk.length_darts, nsmul_eq_mul] using hsum

variable [Finite ι]

theorem forcedDist_le_card_sub_one_mul_dist (hp : Function.Injective p) (a b : ι) :
    forcedDist p a b ≤ (Nat.card ι - 1 : ℝ) * dist (p a) (p b) := by
  obtain ⟨q, hq⟩ := exists_bounded_forced_path hp a b
  have hlen : (q.val.length : ℝ) ≤ Nat.card ι - 1 := by
    rw [le_sub_iff_add_le, ← Nat.cast_add_one, Nat.cast_le]
    exact q.property.length_lt_natCard
  refine (forcedDist_le_walkCost q.val).trans ?_
  exact (walkCost_le_length_mul q.val hq).trans (mul_le_mul_of_nonneg_right hlen dist_nonneg)

theorem exists_shortest_forced_path (hp : Function.Injective p) (a b : ι) :
    ∃ q : (forcedGraph p).Path a b,
      walkCost (fun i j => dist (p i) (p j)) q.val = forcedDist p a b :=
  exists_shortest_path _ (fun _ _ => dist_nonneg) (forcedGraph_preconnected hp a b)

theorem label_le_forcedDist (hp : Function.Injective p) (a b : ι) (f : ι → ℝ)
    (h : ∀ i j, (forcedGraph p).Adj i j → f j - f i ≤ dist (p i) (p j)) :
    f b - f a ≤ forcedDist p a b := by
  obtain ⟨q, hq⟩ := exists_shortest_forced_path hp a b
  rw [← hq]
  exact label_le_walkCost _ f h q.val

theorem dist_le_forcedDist (hp : Function.Injective p) (a b : ι) :
    dist (p a) (p b) ≤ forcedDist p a b := by
  have h (i j : ι) (_ : (forcedGraph p).Adj i j) :
      dist (p a) (p j) - dist (p a) (p i) ≤ dist (p i) (p j) :=
    sub_le_iff_le_add'.mpr (dist_triangle _ _ _)
  simpa using label_le_forcedDist hp a b (fun i => dist (p a) (p i)) h

theorem forcedDist_self (hp : Function.Injective p) (a : ι) : forcedDist p a a = 0 := by
  refine le_antisymm ?_ ?_
  · simpa using forcedDist_le_walkCost (p := p) (a := a) .nil
  · simpa using dist_le_forcedDist hp a a

theorem forcedDist_of_adj (hp : Function.Injective p) (h : (forcedGraph p).Adj i j) :
    forcedDist p i j = dist (p i) (p j) := by
  refine le_antisymm ?_ (dist_le_forcedDist hp i j)
  simpa using forcedDist_le_walkCost (.cons h .nil)

theorem forcedDist_comm (hp : Function.Injective p) (i j : ι) :
    forcedDist p i j = forcedDist p j i :=
  pathDist_comm _ (fun _ _ => dist_nonneg) (fun _ _ => dist_comm _ _)
    (forcedGraph_preconnected hp i j)

theorem forcedDist_triangle (hp : Function.Injective p) (a b c : ι) :
    forcedDist p a c ≤ forcedDist p a b + forcedDist p b c :=
  pathDist_triangle _ (fun _ _ => dist_nonneg)
    (forcedGraph_preconnected hp a b) (forcedGraph_preconnected hp b c)

theorem abs_forcedDist_sub_le (hp : Function.Injective p) (s i j : ι) :
    |forcedDist p s i - forcedDist p s j| ≤ forcedDist p i j := by
  rw [abs_sub_le_iff]
  refine ⟨?_, sub_le_iff_le_add'.mpr (forcedDist_triangle hp s i j)⟩
  rw [forcedDist_comm hp i j]
  exact sub_le_iff_le_add'.mpr (forcedDist_triangle hp s j i)

theorem abs_forcedDist_sub_le_of_adj (hp : Function.Injective p) (s : ι)
    (h : (forcedGraph p).Adj i j) :
    |forcedDist p s i - forcedDist p s j| ≤ dist (p i) (p j) :=
  (abs_forcedDist_sub_le hp s i j).trans_eq (forcedDist_of_adj hp h)

theorem abs_forcedDist_sub_le_card_sub_one_mul_dist (hp : Function.Injective p) (s i j : ι) :
    |forcedDist p s i - forcedDist p s j| ≤ (Nat.card ι - 1 : ℝ) * dist (p i) (p j) :=
  (abs_forcedDist_sub_le hp s i j).trans (forcedDist_le_card_sub_one_mul_dist hp i j)

variable {S : Finset Pt}

theorem d_D_le_forcedDist (D : DelaunayTriangulation S) (a b : S) :
    d_D D a b ≤ forcedDist (Subtype.val : S → Pt) a b := by
  obtain ⟨q, hq⟩ := exists_shortest_forced_path Subtype.val_injective a b
  rw [← hq]
  have h := d_D_le_walkCost D a b (q.val.mapLe (forcedGraph_le D))
  rw [walkCost, Walk.mapLe, Walk.darts_map, List.map_map] at h
  exact h

theorem d_D_le_card_sub_one_mul_dist (D : DelaunayTriangulation S) (a b : S) :
    d_D D a b ≤ (S.card - 1 : ℝ) * dist a b := by
  have h := forcedDist_le_card_sub_one_mul_dist Subtype.val_injective a b
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact (d_D_le_forcedDist D a b).trans h

end DelaunayDirect.GPMotion
